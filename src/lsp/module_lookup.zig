//! Module lookup utilities for LSP operations.
//!
//! This module consolidates definition/pattern search patterns that are repeated
//! throughout the LSP codebase, particularly in syntax.zig and completion/builder.zig.
//! It provides common functions for:
//! - Extracting identifiers from patterns
//! - Extracting statement parts
//! - Finding a module by identity

const std = @import("std");
const can = @import("can");
const base = @import("base");
const compile = @import("compile");

const CIR = can.CIR;
const ModuleEnv = can.ModuleEnv;
const NodeStore = can.NodeStore;
const Ident = base.Ident;
const BuildEnv = compile.BuildEnv;
const CompletionItemKind = @import("handlers/completion.zig").CompletionItemKind;
const SymbolKind = @import("handlers/document_symbol.zig").SymbolKind;

/// Parts extracted from a statement for common processing.
/// Used to access pattern, expression(s), and annotation from any statement type.
pub const StatementParts = struct {
    /// The pattern bound by this statement (if any)
    pattern: ?CIR.Pattern.Idx,
    /// The primary expression (if any)
    expr: ?CIR.Expr.Idx,
    /// Secondary expression for statements that have multiple (e.g., while has cond + body)
    expr2: ?CIR.Expr.Idx,
};

/// The kind of type a type declaration declares, as editors are told it.
/// Completion and document symbols both report a declaration's kind from
/// this, so the two always agree.
pub const TypeDeclKind = enum {
    /// A type alias (`Foo : ...`), nominal type (`Foo := ...`) or opaque
    /// nominal type (`Foo :: ...`).
    @"struct",
    /// A where alias (`a.Foo : where [...]`), which names required methods.
    interface,

    pub fn completionKind(self: TypeDeclKind) CompletionItemKind {
        return switch (self) {
            .@"struct" => .@"struct",
            .interface => .interface,
        };
    }

    pub fn symbolKind(self: TypeDeclKind) SymbolKind {
        return switch (self) {
            .@"struct" => .@"struct",
            .interface => .interface,
        };
    }
};

/// A statement that declares a type: its header and the kind of type it declares.
pub const TypeDecl = struct {
    header: CIR.TypeHeader.Idx,
    kind: TypeDeclKind,
};

/// The type a statement declares, or null for a statement that declares no type.
pub fn getTypeDecl(statement: CIR.Statement) ?TypeDecl {
    return switch (statement) {
        .s_alias_decl => |decl| .{ .header = decl.header, .kind = .@"struct" },
        .s_nominal_decl => |decl| .{ .header = decl.header, .kind = .@"struct" },
        .s_where_alias_decl => |decl| .{ .header = decl.header, .kind = .interface },
        .s_decl,
        .s_var,
        .s_var_uninitialized,
        .s_reassign,
        .s_crash,
        .s_dbg,
        .s_expr,
        .s_expect,
        .s_for,
        .s_while,
        .s_infinite_loop,
        .s_breakable_loop,
        .s_break,
        .s_continue,
        .s_return,
        .s_import,
        .s_type_anno,
        .s_type_var_alias,
        .s_runtime_error,
        => null,
    };
}

// Pattern Extraction Functions

/// Extract the identifier from a binding pattern.
/// Returns null for patterns that don't directly bind an identifier
/// (e.g., record destructures, literals, underscore).
pub fn extractIdentFromPattern(store: *const NodeStore, pattern_idx: CIR.Pattern.Idx) ?Ident.Idx {
    const pattern = store.getSourcePattern(pattern_idx);
    if (std.meta.activeTag(pattern) == .assign) return pattern.assign.ident;
    if (std.meta.activeTag(pattern) == .var_assign) return pattern.var_assign.ident;
    if (std.meta.activeTag(pattern) == .as) return pattern.as.ident;
    return null;
}

/// Return the binding pattern for declaration-like statements.
pub fn getDeclarationPattern(statement: CIR.Statement) ?CIR.Pattern.Idx {
    return switch (statement) {
        .s_decl => |decl| decl.pattern,
        .s_var => |var_stmt| var_stmt.pattern_idx,
        .s_var_uninitialized => |var_stmt| var_stmt.pattern_idx,
        .s_reassign,
        .s_crash,
        .s_dbg,
        .s_expr,
        .s_expect,
        .s_for,
        .s_while,
        .s_infinite_loop,
        .s_breakable_loop,
        .s_break,
        .s_continue,
        .s_return,
        .s_import,
        .s_alias_decl,
        .s_nominal_decl,
        .s_where_alias_decl,
        .s_type_anno,
        .s_type_var_alias,
        .s_runtime_error,
        => null,
    };
}

/// The pattern a statement binds new names with: a declaration's or a `for`
/// loop's. A reassignment binds no new name.
pub fn boundPattern(statement: CIR.Statement) ?CIR.Pattern.Idx {
    if (statement == .s_for) return statement.s_for.patt;
    return getDeclarationPattern(statement);
}

/// The annotation written on a value declaration.
pub fn statementAnnotation(statement: CIR.Statement) ?CIR.Annotation.Idx {
    return switch (statement) {
        inline .s_decl, .s_var, .s_var_uninitialized => |decl| decl.anno,
        .s_reassign,
        .s_crash,
        .s_dbg,
        .s_expr,
        .s_expect,
        .s_for,
        .s_while,
        .s_infinite_loop,
        .s_breakable_loop,
        .s_break,
        .s_continue,
        .s_return,
        .s_import,
        .s_alias_decl,
        .s_nominal_decl,
        .s_where_alias_decl,
        .s_type_anno,
        .s_type_var_alias,
        .s_runtime_error,
        => null,
    };
}

/// The type annotation a statement writes: a value declaration's annotation,
/// a standalone annotation, or the body of an alias or nominal declaration.
pub fn statementTypeAnno(store: *const NodeStore, statement: CIR.Statement) ?CIR.TypeAnno.Idx {
    if (statementAnnotation(statement)) |anno_idx| return store.getAnnotation(anno_idx).anno;
    return switch (statement) {
        inline .s_type_anno, .s_alias_decl, .s_nominal_decl => |type_anno| type_anno.anno,
        .s_decl,
        .s_var,
        .s_var_uninitialized,
        .s_reassign,
        .s_crash,
        .s_dbg,
        .s_expr,
        .s_expect,
        .s_for,
        .s_while,
        .s_infinite_loop,
        .s_breakable_loop,
        .s_break,
        .s_continue,
        .s_return,
        .s_import,
        .s_where_alias_decl,
        .s_type_var_alias,
        .s_runtime_error,
        => null,
    };
}

/// The where clauses written on a statement's annotation or declaration.
pub fn statementWhere(store: *const NodeStore, statement: CIR.Statement) ?CIR.WhereClause.Span {
    if (statementAnnotation(statement)) |anno_idx| return store.getAnnotation(anno_idx).where;
    return switch (statement) {
        .s_type_anno => |type_anno| type_anno.where,
        .s_where_alias_decl => |where_alias| where_alias.where,
        .s_decl,
        .s_var,
        .s_var_uninitialized,
        .s_alias_decl,
        .s_nominal_decl,
        .s_reassign,
        .s_crash,
        .s_dbg,
        .s_expr,
        .s_expect,
        .s_for,
        .s_while,
        .s_infinite_loop,
        .s_breakable_loop,
        .s_break,
        .s_continue,
        .s_return,
        .s_import,
        .s_type_var_alias,
        .s_runtime_error,
        => null,
    };
}

/// The header and body of an alias or nominal declaration.
pub const TypeDeclParts = struct {
    header: CIR.TypeHeader.Idx,
    anno: CIR.TypeAnno.Idx,
};

/// The parts of a statement that is an alias or nominal declaration.
pub fn typeDeclParts(statement: CIR.Statement) ?TypeDeclParts {
    return switch (statement) {
        inline .s_alias_decl, .s_nominal_decl => |decl| .{ .header = decl.header, .anno = decl.anno },
        .s_decl,
        .s_var,
        .s_var_uninitialized,
        .s_reassign,
        .s_crash,
        .s_dbg,
        .s_expr,
        .s_expect,
        .s_for,
        .s_while,
        .s_infinite_loop,
        .s_breakable_loop,
        .s_break,
        .s_continue,
        .s_return,
        .s_import,
        .s_where_alias_decl,
        .s_type_anno,
        .s_type_var_alias,
        .s_runtime_error,
        => null,
    };
}

/// The method table key of the associated item bound as `ident`: its owner
/// type and its member name. Null for a binding that is not an associated item.
pub fn associatedItemKey(module_env: *const ModuleEnv, ident: Ident.Idx) ?ModuleEnv.MethodKey {
    for (module_env.method_idents.entries.items()) |entry| {
        if (entry.value.eql(ident)) return entry.key;
    }
    return null;
}

/// The name a binding is written with at its declaration: the member name of
/// an associated item, otherwise the bound name.
pub fn declaredName(module_env: *const ModuleEnv, ident: Ident.Idx) []const u8 {
    const key = associatedItemKey(module_env, ident) orelse return module_env.getIdentText(ident);
    return module_env.getIdentText(key.methodIdent());
}

// Module Lookup Functions

// Type Variable Functions

// Statement Parts Extraction

/// Extract the common parts from a statement (pattern, expression(s)).
/// This consolidates the repeated switch logic found throughout the LSP codebase.
/// Note: For type annotations, use getStatementAnnotation() separately.
pub fn getStatementParts(stmt: CIR.Statement) StatementParts {
    return switch (stmt) {
        .s_decl => |d| .{
            .pattern = d.pattern,
            .expr = d.expr,
            .expr2 = null,
        },

        .s_var => |d| .{
            .pattern = d.pattern_idx,
            .expr = d.expr,
            .expr2 = null,
        },
        .s_var_uninitialized => |d| .{
            .pattern = d.pattern_idx,
            .expr = null,
            .expr2 = null,
        },
        .s_reassign => |d| .{
            .pattern = d.pattern_idx,
            .expr = d.expr,
            .expr2 = null,
        },
        .s_expr => |e| .{
            .pattern = null,
            .expr = e.expr,
            .expr2 = null,
        },
        .s_for => |f| .{
            .pattern = f.patt,
            .expr = f.expr,
            .expr2 = f.body,
        },
        inline .s_while, .s_infinite_loop, .s_breakable_loop => |w| .{
            .pattern = null,
            .expr = w.cond,
            .expr2 = w.body,
        },
        .s_dbg => |d| .{
            .pattern = null,
            .expr = d.expr,
            .expr2 = null,
        },
        .s_expect => |e| .{
            .pattern = null,
            .expr = e.body,
            .expr2 = null,
        },
        .s_crash, .s_break, .s_continue, .s_import, .s_alias_decl, .s_nominal_decl, .s_where_alias_decl, .s_type_anno, .s_type_var_alias, .s_runtime_error => .{
            .pattern = null,
            .expr = null,
            .expr2 = null,
        },
        .s_return => |r| .{
            .pattern = null,
            .expr = r.expr,
            .expr2 = null,
        },
    };
}

// Binding Search Functions

// Tests

test "getStatementParts returns correct parts for s_break" {
    // This is a compile-time test to verify the switch handles all cases
    const stmt = CIR.Statement{ .s_break = .{} };
    const parts = getStatementParts(stmt);
    try std.testing.expect(parts.pattern == null);
    try std.testing.expect(parts.expr == null);
    try std.testing.expect(parts.expr2 == null);
}

/// The checked environment of the module `module_env` names by `identity`.
pub fn moduleEnvForIdentity(env: *BuildEnv, module_env: *ModuleEnv, identity: base.ModuleIdentity.Idx) ?*ModuleEnv {
    if (identity == module_env.selfModuleIdentity()) return module_env;
    const target_hash = module_env.moduleIdentityHash(identity);
    const builtin_env = env.builtin_modules.builtin_module.env;
    if (builtin_env.contentIdentityHash()) |builtin_hash| {
        if (std.mem.eql(u8, builtin_hash, target_hash)) return builtin_env;
    }
    const mod_state = findModuleByContentIdentity(env, target_hash) orelse return null;
    return mod_state.moduleEnv();
}

/// The module of the build whose checked environment has the given content
/// identity hash.
pub fn findModuleByContentIdentity(env: *BuildEnv, target_hash: *const [32]u8) ?*compile.coordinator.ModuleState {
    const coord = env.coordinator orelse return null;
    var pkg_it = coord.packages.iterator();
    while (pkg_it.next()) |entry| {
        const pkg = entry.value_ptr.*;
        for (pkg.modules.items) |*mod| {
            if (mod.moduleEnv()) |mod_env| {
                if (mod_env.contentIdentityHash()) |hash| {
                    if (std.mem.eql(u8, hash, target_hash)) {
                        return mod;
                    }
                }
            }
        }
    }
    return null;
}
