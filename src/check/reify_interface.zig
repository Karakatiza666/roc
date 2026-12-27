//! What an importer reads about the reify-only facts of a published
//! definition of a completely checked import (design.md "Reify-Only
//! Definitions"). The producer writes them in `ModuleEnv.reify_exports` and
//! `ModuleEnv.reify_only_defs` when it is completely checked, and
//! `checking_interface.complete` hashes them into its checking dependency
//! digest. Importers read them only here, and only in the last part of
//! checking.

const std = @import("std");
const base = @import("base");
const can = @import("can");
const dependencies = @import("checking_dependencies.zig");

const Allocator = std.mem.Allocator;
const ModuleEnv = can.ModuleEnv;
const CIR = can.CIR;

/// The reify-only facts of one published definition.
pub const Exported = struct {
    env: *const ModuleEnv,
    /// Null for a definition of the builtin module, which publishes no
    /// interface: importers read it whole (`checking_interface.publish`).
    record: ?ModuleEnv.ReifyExport,
    /// The definition's exported chain when it is reify-only, else null.
    reify_only: ?ModuleEnv.ReifyOnlyDef,

    /// The relative name of the type that owns the method, or null.
    pub fn owner(self: Exported) ?[]const u8 {
        const record = self.record orelse base.invariant("an importer read the exported name of a builtin definition", .{});
        if (record.has_owner == 0) return null;
        return self.env.reifyOnlyText(record.owner);
    }

    /// The method's own name, or the definition's identifier.
    pub fn item(self: Exported) []const u8 {
        const record = self.record orelse base.invariant("an importer read the exported name of a builtin definition", .{});
        return self.env.reifyOnlyText(record.item);
    }

    /// The frame "<name> is an intrinsic" at the declaration, when the
    /// definition is an intrinsic.
    pub fn intrinsicFrame(self: Exported) ?ModuleEnv.ReifyOnlyFrame {
        const record = self.record orelse return null;
        if (record.is_intrinsic == 0) return null;
        return record.intrinsic_frame;
    }
};

/// The reify-only facts of published definition `def` of `env`, which is
/// completely checked. The builtin module declares no intrinsic of kind
/// `.intrinsic` and no reify-only definition (`assertBuiltinHasNoReifyFacts`),
/// and it publishes no interface, so it has no exports.
pub fn exported(env: *const ModuleEnv, def: CIR.Def.Idx) Exported {
    if (!env.checking_dependency.published) base.invariant("an importer read the reify-only facts of an import that is not completely checked", .{});
    if (env.module_role == .builtin) return .{ .env = env, .record = null, .reify_only = null };
    if (env.checking_dependency.interface) |interface| _ = interface.definition(def);
    const record = env.reifyExport(def) orelse
        base.invariant("an importer read definition {d} of {s}, which has no reify export ({d} exports)", .{ @backingInt(def), env.module_name, env.reify_exports.len() });
    return .{ .env = env, .record = record, .reify_only = env.reifyOnlyDef(def) };
}

/// Hash what an importer reads about published definition `def` of `env`
/// (`exported`), and nothing else. The witness of a reify-only definition is
/// private to its module, so it is not hashed.
pub fn hashDefinition(hasher: *base.Sha256, env: *const ModuleEnv, def: CIR.Def.Idx) Allocator.Error!void {
    const record = env.reifyExport(def) orelse
        base.invariant("a published definition {d} has no reify export", .{@backingInt(def)});
    dependencies.hashU32(hasher, record.has_owner);
    try dependencies.hashBytes(hasher, env.reifyOnlyText(record.owner));
    try dependencies.hashBytes(hasher, env.reifyOnlyText(record.item));
    dependencies.hashU32(hasher, record.is_intrinsic);
    if (record.is_intrinsic != 0) try hashFrame(hasher, env, record.intrinsic_frame);
    const entry = env.reifyOnlyDef(def) orelse {
        dependencies.hashU32(hasher, 0);
        return;
    };
    dependencies.hashU32(hasher, 1);
    const frames = env.reifyOnlyFrames(entry);
    dependencies.hashU32(hasher, entry.frames_len);
    for (frames) |frame| try hashFrame(hasher, env, frame);
    try dependencies.hashBytes(hasher, env.reifyOnlyText(entry.intrinsic));
}

fn hashFrame(hasher: *base.Sha256, env: *const ModuleEnv, frame: ModuleEnv.ReifyOnlyFrame) Allocator.Error!void {
    try dependencies.hashBytes(hasher, env.reifyOnlyText(frame.text));
    try dependencies.hashBytes(hasher, env.reifyOnlyText(frame.path));
    dependencies.hashU32(hasher, frame.line);
    dependencies.hashU32(hasher, frame.column);
    dependencies.hashU32(hasher, frame.end_line);
    dependencies.hashU32(hasher, frame.end_column);
}

/// The builtin module's complete content identity is its checking contract,
/// so `complete` hashes no reify facts for it. It declares no intrinsic of
/// kind `.intrinsic`, no reify-only definition, and publishes no definition,
/// so it has no reify export.
pub fn assertBuiltinHasNoReifyFacts(env: *const ModuleEnv) void {
    if (env.reify_only_defs.len() != 0) base.invariant("the builtin module has {d} reify-only definitions", .{env.reify_only_defs.len()});
    if (env.reify_exports.len() != 0) base.invariant("the builtin module has {d} reify exports", .{env.reify_exports.len()});
}
