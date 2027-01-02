//! The parts of Monotype lowering (lower.zig) that only `Code` values need:
//! the instance tables of uses and the captured run-time inputs of bound
//! calls. They are methods of the lowering structs, which name them as
//! declarations of their own.

const std = @import("std");
const TypeDigestHasher = @import("base").TypeDigestHasher;
const check = @import("check");
const can = @import("can");
const collections = @import("collections");
const Common = @import("../common.zig");
const Ast = @import("ast.zig");
const Type = @import("type.zig");
const solve = @import("solve.zig");
const NodeId = solve.NodeId;
const Allocator = std.mem.Allocator;
const checked = check.CheckedModule;
const names = check.CheckedNames;
const static_dispatch = check.StaticDispatchRegistry;
const code_output = check.CodeOutput;
const code_analyses = check.CodeAnalyses;
const GuardedList = collections.GuardedList;
const checked_bodies = check.CheckedBodies;
const CIR = can.CIR;
const CheckedTypeMemo = solve.CheckedTypeMemo;

const Lower = @import("lower.zig");
const BodyContext = Lower.BodyContext;
const Builder = Lower.Builder;
const BodyExprData = Lower.BodyExprData;
const BodyTypedLocal = Lower.BodyTypedLocal;
const CheckedCodecContractAnchor = Lower.CheckedCodecContractAnchor;
const CheckedExpr = Lower.CheckedExpr;
const DraftBranch = Lower.DraftBranch;
const DraftDefId = Lower.DraftDefId;
const DraftExprId = Lower.DraftExprId;
const DraftFieldExpr = Lower.DraftFieldExpr;
const DraftLocalId = Lower.DraftLocalId;
const DraftPatId = Lower.DraftPatId;
const DraftStructuralDerivationMode = Lower.DraftStructuralDerivationMode;
const DraftTypeCell = Lower.DraftTypeCell;
const ExprData = Lower.ExprData;
const ExprSite = Lower.ExprSite;
const GeneratedHelperDefAddress = Lower.GeneratedHelperDefAddress;
const MethodLookup = Lower.MethodLookup;
const ModuleView = Lower.ModuleView;
const SchemeRequirements = Lower.SchemeRequirements;
const SpecEvidence = Lower.SpecEvidence;
const builtinOwner = Lower.builtinOwner;
const checkedBinderType = Lower.checkedBinderType;
const checkedExpr = Lower.checkedExpr;
const checkedPayload = Lower.checkedPayload;
const checkedTypeAddress = Lower.checkedTypeAddress;
const exprSourceNode = Lower.exprSourceNode;
const functionShape = Lower.shared_queries.functionShape;
const hashU32 = Lower.hashU32;
const moduleBytesEqual = Lower.moduleBytesEqual;
const nominalExprBackingType = Lower.shared_queries.nominalExprBackingType;
const recordFields = Lower.shared_queries.recordFields;
const relateRequestComponent = Lower.relateRequestComponent;
const specEvidenceSelfContained = Lower.specEvidenceSelfContained;
const tagName = Lower.shared_queries.tagName;
const templateSchemaIn = Lower.templateSchemaIn;
const tupleItemTypes = Lower.shared_queries.tupleItemTypes;
const LowerFrame = BodyContext.LowerFrame;
const LowerResult = BodyContext.LowerResult;
const LowerStep = BodyContext.LowerStep;
const callableBindingOwnerTemplate = BodyContext.callableBindingOwnerTemplate;
const loweredExprStep = BodyContext.loweredExprStep;
const requestLowerTask = BodyContext.requestLowerTask;

/// Whether a body node is a closing use of this module that the description
/// step refused, or a call of one. Every reader of the node, the type
/// evidence included, reads it as a runtime error, so no specialization
/// serves the use.
pub fn isRefusedClosingUse(view: ModuleView, node: CIR.Expr.Idx, data: checked_bodies.ExprData) bool {
    return isRefusedUse(view, if (data == .call) data.call.func else node);
}

/// Whether the description step refused the closing use `use`.
pub fn isRefusedUse(view: ModuleView, use: CIR.Expr.Idx) bool {
    if (!view.code_output.refusesAnyEdge()) return false;
    const closing = view.code_output.edgeTable(codeUseEdge(view, use)) orelse return false;
    return closing == .refused;
}

/// The generalized local scope a use of `view` instantiates: the scope of
/// the local function it names, or the scope of the expression itself.
pub fn localScopeOfUse(view: ModuleView, expr: CIR.Expr.Idx) ?*const checked.DispatchRefScope {
    const templates = view.templates;
    if (view.resolved_refs.lookupIdByExpr(expr)) |id| switch (view.resolved_refs.ref(id)) {
        .local_proc => |local| if (local.dispatch_scope) |scope| return &templates.dispatch_scopes.items()[@backingInt(scope)],
        .local_param, .local_value, .local_mutable_version, .pattern_binder, .selected_hoisted_const, .top_level_const, .imported_const, .top_level_proc, .imported_proc, .hosted_proc, .platform_required_declaration, .platform_required_const, .platform_required_proc, .platform_required_checked_error, .promoted_top_level_proc => {},
    };
    for (templates.dispatch_scopes.items()) |*scope| {
        if (scope.checked_expr == expr) return scope;
    }
    return null;
}

/// The code edge of the use `use`.
pub fn codeUseEdge(view: ModuleView, use: CIR.Expr.Idx) code_output.CodeEdge {
    return if (view.bodies.directDispatchNode(use)) |node| .{ .node = node } else .{ .use = use };
}

/// The call a bound capture plan makes, at the return type of the plan's
/// callable: `fmt.default()` gives the format, `T.encoder_for(..)` the
/// encoder.
pub fn boundCaptureCall(view: ModuleView, ref: ExprSite, node: CIR.Expr.Idx, plan: static_dispatch.StaticDispatchPlanId) CheckedExpr {
    const callable_ty = view.static_dispatch_plans.plans.items()[@backingInt(plan)].callable_ty;
    const payload = checkedPayload(view, callable_ty);
    if (payload != .function) Common.invariant("a bound capture plan's callable was not a function");
    const ret = payload.function.ret;
    return .{
        .id = ref,
        .ty = ret,
        .source_region = view.module_env.store.getNodeRegion(can.ModuleEnv.nodeIdxFrom(node)),
        .data = .{ .type_dispatch_call = plan },
    };
}

/// Whether `plan_id` is a bound capture plan: a site's `fmt.default()` or a
/// capture read's `T.encoder_for(..)`. Its node is the site or the read,
/// which evaluates neither call.
pub fn isBoundCapturePlan(view: ModuleView, plan_id: static_dispatch.StaticDispatchPlanId) bool {
    const node: CIR.Expr.Idx = @fromBackingInt(view.static_dispatch_plans.plans.items()[@backingInt(plan_id)].node);
    return view.static_dispatch_plans.boundCaptureDefaultPlan(node) == plan_id or
        view.static_dispatch_plans.boundCaptureEncoderPlan(node) == plan_id;
}

/// The Code instance table a use of a binding gives (see
/// `BodyContext.binding_instances`): the table, and the exact alias lookup
/// it goes on to, if the binding is one.
pub const BindingInstances = struct {
    table: InstanceTableId,
    forwarded_lookup: ?CIR.Expr.Idx,
};

/// Where a direct call finds the Code instance table of its callee (D1):
/// from the use it reads, or, through a procedure alias, from the use of the
/// alias.
pub const InstancesFrom = union(enum) {
    lookup,
    forwarded: ?InstanceTableId,
};

/// Where a method target's specialization finds its Code instance table
/// (D1). The caller states it.
pub const MethodInstances = union(enum) {
    /// The target has no inventory, or the written use gives none.
    none,
    /// The table of the written use that dispatches to the target.
    table: InstanceTableId,
    /// A call the compiler makes by the type of a value (Q17): the table the
    /// description step recorded for this descriptor method at the owner
    /// type, which the request's first parameter is.
    implicit: code_analyses.DescriptorMethod,

    pub fn of(table: ?InstanceTableId) MethodInstances {
        return if (table) |found| .{ .table = found } else .none;
    }
};

/// A descriptor method's table at one owner type (Q17), keyed by the owner's
/// equality digest. A table the description step refused is
/// `code_output.refused_table` (`InstanceTableId.refused`).
pub const ImplicitInstanceKey = struct {
    owner: names.TypeDigest,
    method: code_analyses.DescriptorMethod,
};

/// The instance table of each implicit instance.
pub const ImplicitInstances = std.AutoHashMapUnmanaged(ImplicitInstanceKey, InstanceTableId);

/// One instance table (D1): the module whose closing use built it, and the
/// table in that module's code output.
pub const InstanceTableId = struct {
    view: ModuleView,
    table: code_output.TableId,

    /// The table as a stored function keeps it (Q16).
    pub fn stored(id: ?InstanceTableId) check.ConstStore.OptionalConstFnInstances {
        const table = id orelse return .none;
        return .some(.{ .module = table.view.key, .table = @backingInt(table.table) });
    }

    /// Whether the description step refused this table: a descriptor
    /// method's table at an owner type (Q17). The body it reaches lowers as
    /// a crash.
    pub fn refused(id: InstanceTableId) bool {
        return id.table == code_output.refused_table;
    }
};

/// An optional `InstanceTableId` in the size of one: an absent table has no
/// view.
pub const OptionalInstanceTableId = struct {
    view: ?ModuleView = null,
    table: code_output.TableId = undefined, // read only through `get`, which reads it only where `view` is set

    pub const none: OptionalInstanceTableId = .{};

    pub fn of(id: ?InstanceTableId) OptionalInstanceTableId {
        const present = id orelse return .none;
        return .{ .view = present.view, .table = present.table };
    }

    pub fn get(self: OptionalInstanceTableId) ?InstanceTableId {
        const view = self.view orelse return null;
        return .{ .view = view, .table = self.table };
    }
};

/// The instance inventories of `view`'s module (`code_analyses.CodeInventories`).
/// The literal requirements of the template or default a Code instance
/// table serves, in `view`, the holder's module.
pub fn servedLiteralRequirements(view: ModuleView, served: code_output.TableTemplate) []const checked.LiteralRequirement {
    const templates = view.templates;
    return switch (served.kind) {
        .template => templates.templateLiteralRequirements(&templates.get(@fromBackingInt(served.template))),
        .default => templates.defaultLiteralRequirements(&templates.default_schemes.items()[served.template]),
    };
}

/// The bound call inventories of `view`.
pub fn codeInventories(view: ModuleView) *const code_analyses.CodeInventories {
    return view.bodies.computedCodeInventories();
}

/// Whether two optional instance tables are the same.
pub fn instanceTablesEql(left: ?InstanceTableId, right: ?InstanceTableId) bool {
    const a = left orelse return right == null;
    const b = right orelse return false;
    return Ast.valueEql(a.view.key, b.view.key) and a.table == b.table;
}

/// `specEvidenceSelfContained` for every entry of `vector`.
pub fn evidenceVectorSelfContained(vector: []const SpecEvidence) bool {
    for (vector) |entry| if (!specEvidenceSelfContained(entry)) return false;
    return true;
}

/// The identity of the root of a generic bound call at the closing use
/// whose instance table is `table`: the call and the table.
pub fn boundRootIdentity(module: checked.ModuleId, call: ExprSite, table: InstanceTableId) [32]u8 {
    var hasher = TypeDigestHasher.init();
    hasher.update("roc.monotype.bound-root.v1");
    hasher.update(&module.bytes);
    hashU32(&hasher, call.rawNode() orelse Common.invariant("a generic bound call had no CIR node"));
    hasher.update(&table.view.key.bytes);
    hashU32(&hasher, @backingInt(table.table));
    return hasher.finalResult();
}

/// Whether two optional Code instance tables are the same table: the same
/// module and the same table in its code output.
pub fn sameOptionalInstanceTable(left: ?InstanceTableId, right: ?InstanceTableId) bool {
    const l = left orelse return right == null;
    const r = right orelse return false;
    return moduleBytesEqual(l.view.key.bytes, r.view.key.bytes) and l.table == r.table;
}

/// The static-dispatch owner of checked type `ty` of `view`, in `view`'s
/// names. Aliases are transparent, as in `BodyContext.methodOwnerFromNode`.
pub fn checkedMethodOwner(view: ModuleView, ty: checked.CheckedTypeId) ?static_dispatch.MethodOwner {
    var current = ty;
    while (true) switch (view.types.payload(current)) {
        .alias => |alias| current = alias.backing,
        .nominal => |nominal| {
            if (builtinOwner(nominal.builtin)) |owner| return .{ .builtin = owner };
            return .{ .nominal = .{ .module = nominal.origin_module, .source_decl = nominal.source_decl } };
        },
        .pending, .err, .flex, .rigid, .record, .tuple, .function, .empty_record, .tag_union, .empty_tag_union, .field_kind => return null,
    };
}

/// Index the table of each descriptor method at each owner type that
/// each module's description step recorded (Q17, design.md "Code
/// Instance Tables"), by the owner's Monotype type. Two modules that
/// record one owner type record tables of one template at one instance.
pub fn indexImplicitInstances(self: *Builder) Allocator.Error!void {
    for (self.moduleViews()) |*view| {
        const output = view.code_output;
        for (output.implicit_instances.items()) |record| {
            const owner = try self.lowerOwnerTerm(output, record.owner);
            const key: ImplicitInstanceKey = .{
                .owner = self.program.types.equalityDigest(&self.program.names, owner),
                .method = record.method,
            };
            // A refused record's table is `code_output.refused_table`.
            const found: InstanceTableId = .{ .view = view, .table = record.table };
            std.debug.assert((record.outcome == .refused) == found.refused()); // code_descriptions writes refused_table for exactly the refused records
            const entry = try self.implicit_instances.getOrPut(self.allocator, key);
            if (!entry.found_existing) {
                entry.value_ptr.* = found;
                continue;
            }
            const kept = entry.value_ptr.*;
            // Two modules that record one owner type describe one
            // template at one instance, so they agree.
            std.debug.assert(kept.refused() == found.refused()); // one template at one instance is refused in every module or in none
            std.debug.assert(found.refused() or std.meta.eql(kept.view.code_output.tableTemplate(kept.table), found.view.code_output.tableTemplate(found.table))); // one owner type selects one target template
        }
    }
}

/// The Monotype type of owner term `term` of `output` (Q17): its checked
/// type, lowered with each bound variable read as its binding's type.
pub fn lowerOwnerTerm(self: *Builder, output: *const code_output.CodeOutput, term_index: u32) Allocator.Error!Type.TypeId {
    const term = output.owner_terms.items()[term_index];
    const view = self.moduleForKeyBytes(output.owner_modules.items()[term.module].bytes) orelse
        Common.invariant("an owner term names a module that is not in the lowering input");
    switch (term.kind) {
        .type => {},
        .record_rest => {
            var fields: std.ArrayList(Type.Field) = .empty;
            defer fields.deinit(self.allocator);
            for (output.ownerMembers(term)) |member| {
                const value_ty = try self.lowerOwnerTerm(output, output.ownerMemberTerms(member)[0]);
                try fields.append(self.allocator, try self.loweredRecordField(try self.ownerMemberView(output, member), @fromBackingInt(member.label), member.kind, value_ty));
            }
            return try self.activeTypeStore().add(.{ .record = try self.activeTypeStore().addRecordFields(self.activeNameStore(), fields.items) });
        },
        .tag_rest => {
            var tags: std.ArrayList(Type.Tag) = .empty;
            defer tags.deinit(self.allocator);
            var payloads: std.ArrayList(Type.TypeId) = .empty;
            defer payloads.deinit(self.allocator);
            for (output.ownerMembers(term)) |member| {
                payloads.clearRetainingCapacity();
                for (output.ownerMemberTerms(member)) |payload| try payloads.append(self.allocator, try self.lowerOwnerTerm(output, payload));
                const tag_name = try tagName(self.activeNameStore(), try self.ownerMemberView(output, member), @fromBackingInt(member.label));
                try tags.append(self.allocator, .{ .name = tag_name, .checked_name = tag_name, .payloads = try self.activeTypeStore().addSpan(payloads.items) });
            }
            return try self.activeTypeStore().add(.{ .tag_union = try self.activeTypeStore().addTagVariants(self.activeNameStore(), tags.items) });
        },
    }
    const bindings = output.ownerBindings(term);
    if (bindings.len == 0) return try self.lowerType(view, term.ty);
    var seeded: CheckedTypeMemo(Type.TypeId) = .empty;
    defer seeded.deinit(self.allocator);
    for (bindings) |binding| {
        try seeded.put(self.allocator, checkedTypeAddress(view, binding.variable), try self.lowerOwnerTerm(output, binding.term));
    }
    var bound = try seeded.clone(self.allocator);
    defer bound.deinit(self.allocator);
    // The memo of closed checked types reads each bound variable as its
    // binding while this term lowers, and is kept apart from it. A row
    // variable is read where its row's extension stands.
    std.mem.swap(CheckedTypeMemo(Type.TypeId), &self.type_cache, &seeded);
    defer std.mem.swap(CheckedTypeMemo(Type.TypeId), &self.type_cache, &seeded);
    const saved_rows = self.owner_row_bindings;
    self.owner_row_bindings = &bound;
    defer self.owner_row_bindings = saved_rows;
    return try self.lowerType(view, term.ty);
}

/// The module whose store holds a row term member's label.
pub fn ownerMemberView(self: *Builder, output: *const code_output.CodeOutput, member: code_output.OwnerMemberRecord) Allocator.Error!ModuleView {
    return self.moduleForKeyBytes(output.owner_modules.items()[member.module].bytes) orelse
        Common.invariant("an owner term member names a module that is not in the lowering input");
}

/// The index `indexImplicitInstances` built, which a worker builder
/// borrows from its coordinator.
pub fn implicitInstances(self: *const Builder) *const ImplicitInstances {
    return self.borrowed_implicit_instances orelse &self.implicit_instances;
}

/// The table of `method` at the owner type `owner` (Q17). A refused
/// table makes the method's body a crash (`InstanceTableId.refused`).
pub fn builderImplicitInstanceTable(self: *Builder, method: code_analyses.DescriptorMethod, owner: names.TypeDigest) InstanceTableId {
    return self.implicitInstances().get(.{ .owner = owner, .method = method }) orelse
        Common.invariant("the compiler calls a descriptor method with an inventory at an owner type no description step recorded");
}

/// Whether the description step refused `owner.method_name` (Q17), as
/// the declaring module's `refused_methods` records it.
pub fn declaredMethodRefused(
    self: *Builder,
    owner_names: *const names.NameStore,
    owner: static_dispatch.MethodOwner,
    method_name: []const u8,
) bool {
    const declared = self.declaredMethodKey(owner_names, owner, method_name) orelse return false;
    return codeInventories(declared.view).refusesMethod(declared.key);
}

/// The evidence a producer-authored root edge supplies to a template: the
/// template's own quantified variables, unpinned by any caller, with the
/// root's recorded entries as contract provenance.
/// The table of a platform requirement's closing use in the app
/// (design.md "Code Instance Tables"), or null.
/// The instance table of a platform requirement's closing use, which
/// the app's code output holds by requires index (design.md "Code
/// Instance Tables"), or null where the app binding has no inventory. A
/// refused use is lowered as a crash (`requirementUseRefused`), so it
/// never reaches here.
pub fn requirementInstances(self: *Builder, ref: ?checked.CheckedInstanceTableRef) ?InstanceTableId {
    const table = ref orelse return null;
    const app = self.moduleForId(table.checked_module);
    return switch (app.code_output.edgeTable(.{ .requirement = table.requires_idx }) orelse return null) {
        .table => |id| .{ .view = app, .table = id },
        .refused => Common.invariant("a refused platform requirement use reached its template"),
    };
}

/// Whether the description step of the app refused the closing use of
/// a platform requirement.
pub fn requirementUseRefused(self: *Builder, ref: ?checked.CheckedInstanceTableRef) bool {
    const table = ref orelse return false;
    const use = self.moduleForId(table.checked_module).code_output.edgeTable(.{ .requirement = table.requires_idx }) orelse return false;
    return use == .refused;
}

// Captured run-time inputs.
//
// A call whose result is a `Code.Bound` is a compile-time root. The
// program reads the root's value with `inputs` set to one `Code.Value`
// per input slot, in slot order. Each slot is a run-time name read
// through its field, item and unwrap steps, as the description step recorded it, and its
// value is built by one generated helper per type, so a recursive type
// reaches its own helper again.

/// The Monotype type a call that binds input slots is read at.
pub fn boundCodeType(self: *BodyContext, entry: checked.HoistedConstEntry) Allocator.Error!Type.TypeId {
    return switch (self.view.const_templates.get(entry.const_ref).state) {
        .stored_const => |stored| try self.storedConstRootMonoType(self.view, stored, entry.checked_type),
        // The checker refused a call whose type holds a type variable.
        // An undetermined field kind takes its relation-freeze default
        // (`required`) in this view, and a row tail nothing widened its
        // row default, as for a selected hoisted const use
        // (`selectedHoistedConstMonoType`), and the caller relates that
        // type to the live request.
        .eval_template => try self.graph.specializationChoiceTypeViewForNode(try self.instNode(entry.checked_type)),
        .reserved => Common.invariant("reserved hoisted const template reached Monotype"),
        .unimplemented => Common.invariant("declaration with no implementation reached hoisted const restoration"),
    };
}

/// The types a `Code.Value` is built from, read off the `Code.Bound` the
/// call returns.
pub const CodeValueTypes = struct {
    bound: Type.TypeId,
    /// `Code.Value`.
    value: Type.TypeId,
    /// The tags of `Code.Value`'s backing.
    tags: Type.Span,
    /// `List(Code.Value)`.
    list: Type.TypeId,
    str: Type.TypeId,
    i128: Type.TypeId,
    f64: Type.TypeId,
    u64: Type.TypeId,
    bool: Type.TypeId,
};

/// A generated helper whose body is still to be built.
pub const PendingCodeValueDef = struct {
    def_id: DraftDefId,
    value_ty: Type.TypeId,
    arg_local: DraftLocalId,
};

/// The input binding the description step recorded for the call at
/// `expr_id` (`CodeOutput.binding`), or null for a node that binds no
/// inputs.
pub fn codeBindingOf(self: *BodyContext, expr_id: ExprSite) ?code_output.Binding {
    return self.view.code_output.binding(exprSourceNode(self.view, expr_id) orelse return null);
}

/// `restored`, the value of the call `call` at `bound_ty`, with the
/// values of the input slots the call binds, or `restored` itself when
/// the call binds none.
pub fn boundCodeValue(
    self: *BodyContext,
    call: ExprSite,
    restored: DraftExprId,
    bound_ty: Type.TypeId,
) Allocator.Error!DraftExprId {
    const binding = self.codeBindingOf(call) orelse return restored;
    return switch (binding) {
        .slots => |slots| try self.boundCodeValueWith(restored, bound_ty, .{ .slots = slots, .output = self.view.code_output, .generic = false }),
        .refused => Common.invariant("a refused input binding was read as a value"),
    };
}

/// The index of the generic bound call at `expr` among its module's
/// bound calls (`CodeInventories.boundCallIndex`), or null.
pub fn genericBoundCallIndex(self: *BodyContext, expr: ExprSite) ?u32 {
    return codeInventories(self.view).boundCallIndex(expr.useNode() orelse return null);
}

/// Lower a generic bound call through `stepBoundInstance` when `expr` is
/// one: the call itself, then its value read with the inputs of the
/// instance table in force. `resume_cursor` is where `frame` takes the
/// result.
pub fn boundInstanceStep(self: *BodyContext, frame: *LowerFrame, expr: ExprSite, resume_cursor: u8) Allocator.Error!?LowerStep {
    if (self.bound_call_lowering) |lowering| if (lowering == expr) {
        self.bound_call_lowering = null;
        return null;
    };
    if (self.genericBoundCallIndex(expr) == null) return null;
    frame.cursor = resume_cursor;
    return requestLowerTask(self, .{ .bound_instance = .{ .expr = expr } });
}

/// The two steps of a bound instance task.
pub fn stepBoundInstance(self: *BodyContext, frame: *LowerFrame, task: anytype, input: ?LowerResult) Allocator.Error!LowerStep {
    if (frame.cursor == 0) {
        frame.cursor = 1;
        self.bound_call_lowering = task.expr;
        // The call and its chain run while the compiler runs.
        self.draft.evaluation_depth += 1;
        return requestLowerTask(self, .{ .expr_inner = .{ .expr = task.expr } });
    }
    self.draft.evaluation_depth -= 1;
    return loweredExprStep(try self.boundInstanceValue(task.expr, input.?.exprValue()));
}

/// The value of the generic bound call `call`, lowered as `value` in
/// this specialization: a compile-time root of this program where the
/// program evaluates its roots, read with the input slots the table in
/// force recorded for the call (design.md "Bound Instance Roots").
pub fn boundInstanceValue(self: *BodyContext, call: ExprSite, value: DraftExprId) Allocator.Error!DraftExprId {
    const index = self.genericBoundCallIndex(call) orelse
        Common.invariant("a bound instance task names no generic bound call");
    const table = self.evidence.instanceTable() orelse
        Common.invariant("a generic bound call was lowered with no instance table in force");
    const output = table.view.code_output;
    const record = for (output.tableBoundEntries(table.table)) |record| {
        if (record.call == index) break record;
    } else Common.invariant("an instance table has no entry for a generic bound call of its template");
    // The call's type in this specialization: an undetermined field kind
    // takes its relation-freeze default and a row tail nothing widened
    // its row default, as for a selected hoisted const use
    // (`selectedHoistedConstMonoType`); the relation below applies that
    // choice to the live graph.
    const bound_ty = try self.graph.specializationChoiceTypeViewForNode(try self.instNode(checkedExpr(self.view, call).ty));
    const bound_node = try self.graph.importMono(bound_ty);
    try relateRequestComponent(self.graph, try self.exprTypeCell(value).toGraphNode(self.graph), bound_node);
    // The table of the closing use joins the root's identity: two
    // closing uses can give the call one result type and different site
    // types (design.md "Bound Instance Roots").
    const read = if (self.builder.literal_roots) try self.literalRootReadWith(.{
        .owner = self.builder.loweringModuleId(self.view.key),
        .node = @backingInt(call.node()),
        .kind = .bound_call,
    }, value, bound_node, boundRootIdentity(self.view.key, call, table)) else value;
    return try self.boundCodeValueWith(read, bound_ty, .{ .slots = output.boundEntry(record).slots, .output = output, .generic = true });
}

/// The input slots a bound call's value is read with: those the
/// description step recorded for the call, or those the table of a
/// closing use recorded for a generic bound call (design.md "Bound
/// Instance Roots").
pub const BoundSlots = struct {
    slots: []const checked.CheckedCodeSlot,
    /// The code output whose pools hold `slots`.
    output: *const code_output.CodeOutput,
    /// Whether the call is a generic bound call, whose types this
    /// specialization fixes.
    generic: bool,
};

/// The field, item and unwrap steps that `slot` reads through.
pub fn boundSlotSteps(_: *BodyContext, slots: BoundSlots, slot: checked.CheckedCodeSlot) []const checked.CheckedCodeSlotStep {
    return slots.output.slotSteps(slot);
}

/// The recorded shape words of `slot`.
pub fn boundSlotShape(_: *BodyContext, slots: BoundSlots, slot: checked.CheckedCodeSlot) []const u32 {
    return slots.output.slotShape(slot);
}

/// The Monotype type of a checked type a bound call's inputs read: a
/// closed type, or, in a generic bound call, the type this
/// specialization gives it.
pub fn boundSlotType(self: *BodyContext, slots: BoundSlots, checked_ty: checked.CheckedTypeId) Allocator.Error!Type.TypeId {
    if (!slots.generic) {
        if (std.debug.runtime_safety) std.debug.assert(try self.checkedTypeIsClosed(checked_ty));
        return try self.lowerType(checked_ty);
    }
    return try self.graph.specializationTypeViewForNode(try self.instNode(checked_ty));
}

/// `restored`, a value of `bound_ty`, with the values of the slots `bound_slots`.
pub fn boundCodeValueWith(
    self: *BodyContext,
    restored: DraftExprId,
    bound_ty: Type.TypeId,
    bound_slots: BoundSlots,
) Allocator.Error!DraftExprId {
    const slots = bound_slots.slots;
    const bound_backing = nominalExprBackingType(self.typeStore(), bound_ty) orelse
        Common.invariant("a call that binds input slots did not return a type built on Code.Bound");
    const inputs_field = self.boundCodeField(bound_backing, "inputs");
    const value_field = self.boundCodeField(bound_backing, "value");
    const value_ty = switch (self.typeStore().get(inputs_field.ty)) {
        .list => |elem| elem,
        .primitive, .named, .record, .tuple, .tag_union, .box, .func, .erased, .zst, .hole => Common.invariant("Code.Bound inputs was not a list"),
    };
    const value_backing = nominalExprBackingType(self.typeStore(), value_ty) orelse
        Common.invariant("Code.Value was not a nominal type");
    const tags = switch (self.typeStore().get(value_backing)) {
        .tag_union => |span| span,
        .primitive, .named, .record, .tuple, .list, .box, .func, .erased, .zst, .hole => Common.invariant("Code.Value was not a tag union"),
    };
    const v = CodeValueTypes{
        .bound = bound_ty,
        .value = value_ty,
        .tags = tags,
        .list = inputs_field.ty,
        .str = try self.primitiveType(.str),
        .i128 = try self.primitiveType(.i128),
        .f64 = try self.primitiveType(.f64),
        .u64 = try self.primitiveType(.u64),
        .bool = try self.primitiveType(.bool),
    };
    var pending = std.ArrayList(PendingCodeValueDef).empty;
    defer pending.deinit(self.allocator);

    const values = try self.allocator.alloc(DraftExprId, slots.len);
    defer self.allocator.free(values);
    for (slots, values) |slot, *out| out.* = try self.boundSlotValue(bound_slots, slot, v, &pending);
    while (pending.pop()) |def| try self.buildCodeValueDef(def, v, &pending);

    const inputs = try self.addExpr(.{ .ty = v.list, .data = .{ .list = try self.addExprSpan(values) } });
    const value = try self.addFieldAccessExpr(restored, value_field.name, value_field.ty);
    const fields = recordFields(self.typeStore(), bound_backing);
    const field_count = GuardedList.borrowLen(fields);
    const field_exprs = try self.allocator.alloc(DraftFieldExpr, field_count);
    defer self.allocator.free(field_exprs);
    for (field_exprs, 0..) |*field_expr, index| {
        const field = GuardedList.at(recordFields(self.typeStore(), bound_backing), index);
        field_expr.* = .{
            .name = field.name,
            .value = if (field.name == inputs_field.name) inputs else if (field.name == value_field.name) value else Common.invariant("Code.Bound had a field other than value and inputs"),
        };
    }
    return try self.addConstructorExpr(bound_ty, .{ .record = try self.addFieldExprSpan(field_exprs) });
}

/// The field `text` of the backing of `Code.Bound`.
pub fn boundCodeField(self: *BodyContext, record_ty: Type.TypeId, comptime text: []const u8) Type.Field {
    const fields = recordFields(self.typeStore(), record_ty);
    for (0..GuardedList.borrowLen(fields)) |index| {
        const field = GuardedList.at(fields, index);
        if (std.mem.eql(u8, self.nameStore().recordFieldLabelText(field.name), text)) return field;
    }
    Common.invariant("Code.Bound has no field " ++ text);
}

/// The `Code.Value` of one input slot: its run-time name read through
/// its steps, an unwrap binding the backing of a nominal value.
pub fn boundSlotValue(
    self: *BodyContext,
    bound_slots: BoundSlots,
    slot: checked.CheckedCodeSlot,
    v: CodeValueTypes,
    pending: *std.ArrayList(PendingCodeValueDef),
) Allocator.Error!DraftExprId {
    if (slot.valueSite()) |site| {
        // The program evaluates the value where the call binds it.
        const value_site = ExprSite.valueSite(site);
        const site_ty = try self.boundSlotType(bound_slots, checkedExpr(self.view, value_site).ty);
        const site_value = try self.lowerExprAtTypeCell(value_site, DraftTypeCell.fromSealed(site_ty));
        return try self.slotCodeValue(bound_slots, slot, site_value, site_ty, v, pending);
    }
    const leaf = slot.binder().?;
    var ty = try self.boundSlotType(bound_slots, checkedBinderType(self.view, leaf));
    const local = self.binders.get(leaf) orelse
        Common.invariant("an input slot read a name the body has not bound");
    var value = try self.lowerLocalAtRequestedNode(local, self.localTypeCell(local), try self.graph.importMono(ty));
    const Unwrap = struct { pat: DraftPatId, value: DraftExprId };
    var unwraps = std.ArrayList(Unwrap).empty;
    defer unwraps.deinit(self.allocator);
    for (self.boundSlotSteps(bound_slots, slot)) |step| {
        const shape_ty = self.codeValueShapeType(ty);
        switch (step.kind) {
            .field => {
                const text = self.view.names.recordFieldLabelText(@fromBackingInt(step.value));
                const fields = recordFields(self.typeStore(), shape_ty);
                const field = for (0..GuardedList.borrowLen(fields)) |index| {
                    const field = GuardedList.at(fields, index);
                    if (std.mem.eql(u8, self.nameStore().recordFieldLabelText(field.name), text)) break field;
                } else Common.invariant("an input slot read a field its record type does not have");
                value = try self.addFieldAccessExpr(value, field.name, field.ty);
                ty = field.ty;
            },
            .index => {
                const item_ty = GuardedList.at(tupleItemTypes(self.typeStore(), shape_ty), step.value);
                value = try self.addExpr(.{ .ty = item_ty, .data = .{ .tuple_access = .{ .tuple = value, .elem_index = step.value } } });
                ty = item_ty;
            },
            .unwrap => {
                const backing = nominalExprBackingType(self.typeStore(), shape_ty) orelse
                    Common.invariant("an input slot unwrapped a value that is not nominal");
                const inner = try self.addLocal(self.builder.symbols.fresh(), backing);
                try unwraps.append(self.allocator, .{
                    .pat = try self.addPat(.{ .ty = shape_ty, .data = .{ .nominal = try self.bindPat(inner, backing) } }),
                    .value = value,
                });
                value = try self.localExpr(inner, backing);
                ty = backing;
            },
        }
    }
    var out = try self.slotCodeValue(bound_slots, slot, value, ty, v, pending);
    while (unwraps.pop()) |unwrap| {
        out = try self.addExpr(.{ .ty = v.value, .data = .{ .let_ = .{ .bind = unwrap.pat, .value = unwrap.value, .rest = out } } });
    }
    return out;
}

/// The `Code.Value` of a slot's value `value` of type `ty`: built by the
/// helper of its type, or, for a slot whose type holds an opaque type,
/// the bytes its recorded encoder writes.
pub fn slotCodeValue(
    self: *BodyContext,
    bound_slots: BoundSlots,
    slot: checked.CheckedCodeSlot,
    value: DraftExprId,
    ty: Type.TypeId,
    v: CodeValueTypes,
    pending: *std.ArrayList(PendingCodeValueDef),
) Allocator.Error!DraftExprId {
    if (slot.encoder.get()) |encoder| {
        if (std.debug.runtime_safety) {
            const shape = self.boundSlotShape(bound_slots, slot);
            if (shape.len != 1 or shape[0] != @backingInt(checked.CodeValueShape.encoded)) {
                Common.invariant("an input slot with an encoder was not recorded as encoded");
            }
        }
        return try self.encodedSlotValue(bound_slots, encoder, value, ty, v);
    }
    if (std.debug.runtime_safety) {
        if (!try self.codeValueShapeMatches(ty, self.boundSlotShape(bound_slots, slot))) {
            Common.invariant("an input slot's Monotype type differs from the shape of its slot type");
        }
    }
    return try self.codeValueCall(value, ty, v, pending);
}

/// The `Code.Value` `Encoded(bytes)` of a slot whose type holds an opaque
/// type: the call `T.encoder_for(fmt.default())` that lowering builds
/// from the plans the checker made for `encoder`, the capture read the
/// slot is (`ExprSite.boundEncoder`), applied to the slot's value and
/// `[]`. Its error type is `[]`, so the `Ok` bytes are the only result.
pub fn encodedSlotValue(
    self: *BodyContext,
    bound_slots: BoundSlots,
    encoder: CIR.Expr.Idx,
    value: DraftExprId,
    ty: Type.TypeId,
    v: CodeValueTypes,
) Allocator.Error!DraftExprId {
    const encoder_expr = ExprSite.boundEncoder(encoder);
    const encoder_ty = try self.boundSlotType(bound_slots, checkedExpr(self.view, encoder_expr).ty);
    const function = functionShape(self.typeStore(), encoder_ty, "a bound capture's encoder was not a function");
    if (function.args.len != 2) Common.invariant("a bound capture's encoder did not take a value and its bytes");
    if (std.debug.runtime_safety) self.assertSameType(self.spanTypeAt(function.args, 0), ty, "a bound capture's encoder took a type other than its slot's");
    const bytes_ty = self.spanTypeAt(function.args, 1);
    const encode = try self.lowerExprAtTypeCell(encoder_expr, DraftTypeCell.fromSealed(encoder_ty));
    const no_bytes = try self.addExpr(.{ .ty = bytes_ty, .data = .{ .list = try self.addExprSpan(&.{}) } });
    const result = try self.addExpr(.{ .ty = function.ret, .data = .{ .call_value = .{
        .callee = encode,
        .args = try self.addExprSpan(&.{ value, no_bytes }),
    } } });
    const backing = nominalExprBackingType(self.typeStore(), function.ret) orelse
        Common.invariant("a bound capture's encoder did not return a nominal Try");
    const tags = switch (self.typeStore().get(backing)) {
        .tag_union => |span| span,
        .primitive, .named, .record, .tuple, .list, .box, .func, .erased, .zst, .hole => Common.invariant("a bound capture's encoder result was not a tag union"),
    };
    const inner = try self.addLocal(self.builder.symbols.fresh(), backing);
    const inner_pat = try self.addPat(.{ .ty = function.ret, .data = .{ .nominal = try self.bindPat(inner, backing) } });
    var branches = std.ArrayList(DraftBranch).empty;
    defer branches.deinit(self.allocator);
    for (0..tags.len) |index| {
        const tag = GuardedList.at(self.typeStore().tagSpan(tags), index);
        // `Err` carries `[]`, which no value has.
        if (try self.tagHasProvenUninhabitedPayload(tag)) continue;
        if (tag.payloads.len != 1) Common.invariant("a bound capture's encoder result had a tag other than Ok(bytes)");
        const bytes_local = try self.addLocal(self.builder.symbols.fresh(), bytes_ty);
        const tag_pat = try self.addPat(.{ .ty = backing, .data = .{ .tag = .{
            .name = tag.name,
            .payloads = try self.addPatSpan(&.{try self.bindPat(bytes_local, bytes_ty)}),
        } } });
        const encoded = try self.codeValueVariant(v, "Encoded", &.{try self.localExpr(bytes_local, bytes_ty)});
        try branches.append(self.allocator, .{ .pat = tag_pat, .body = encoded });
    }
    if (branches.items.len != 1) Common.invariant("a bound capture's encoder result had more than its Ok case");
    const matched = try self.addExpr(.{ .ty = v.value, .data = .{ .match_ = .{
        .scrutinee = try self.localExpr(inner, backing),
        .branches = try self.addBranchSpan(branches.items),
    } } });
    return try self.addExpr(.{ .ty = v.value, .data = .{ .let_ = .{ .bind = inner_pat, .value = result, .rest = matched } } });
}

/// `ty` with its transparent aliases read through: the type a
/// `Code.Value` follows.
pub fn codeValueShapeType(self: *BodyContext, ty: Type.TypeId) Type.TypeId {
    var current = ty;
    while (true) switch (self.typeStore().get(current)) {
        .named => |named| switch (named.kind) {
            .alias => current = (named.backing.get() orelse Common.invariant("an alias in a slot type had no backing")).ty,
            .nominal, .@"opaque" => return current,
        },
        .primitive, .record, .tuple, .tag_union, .list, .box, .func, .erased, .zst, .hole => return current,
    };
}

/// A call of the helper that builds the `Code.Value` of a value of `ty`,
/// reserving the helper when the body has none yet.
pub fn codeValueCall(
    self: *BodyContext,
    value: DraftExprId,
    ty: Type.TypeId,
    v: CodeValueTypes,
    pending: *std.ArrayList(PendingCodeValueDef),
) Allocator.Error!DraftExprId {
    const address = GeneratedHelperDefAddress{ .value_ty = @backingInt(ty), .result_ty = @backingInt(v.value) };
    const helpers = try self.ensureGeneratedHelpers();
    const def_id = if (helpers.code_value_defs.get(address)) |entry| entry.id() else blk: {
        const def_id = try self.draft.reserveDef(self.draft.current_owner);
        try helpers.code_value_defs.put(address, .{ .reserved = def_id });
        try pending.append(self.allocator, .{
            .def_id = def_id,
            .value_ty = ty,
            .arg_local = try self.addLocal(self.builder.symbols.fresh(), ty),
        });
        break :blk def_id;
    };
    const callee = try self.addExprWithTypeCell(
        .{ .sealed = try self.functionType(&.{ty}, v.value) },
        .{ .def_ref = .{ .draft = def_id } },
    );
    return try self.addExpr(.{ .ty = v.value, .data = .{ .call_value = .{
        .callee = callee,
        .args = try self.addExprSpan(&.{value}),
    } } });
}

/// Build the body of the reserved helper `def`.
pub fn buildCodeValueDef(
    self: *BodyContext,
    def: PendingCodeValueDef,
    v: CodeValueTypes,
    pending: *std.ArrayList(PendingCodeValueDef),
) Allocator.Error!void {
    const arg = try self.localExpr(def.arg_local, def.value_ty);
    const body = try self.codeValueBody(arg, def.value_ty, v, pending);
    self.draft.setDef(def.def_id, .{
        .symbol = self.builder.symbols.fresh(),
        .decl_loc = self.exprLoc(body),
        .identity_seed = .{ .kind = "code-value-helper", .cells = .{ DraftTypeCell.fromSealed(def.value_ty), DraftTypeCell.fromSealed(v.value), null, null } },
        .args = try self.addTypedLocalSpan(&.{.{ .local = def.arg_local, .ty = def.value_ty }}),
        .body = .{ .roc = body },
        .ret = try self.draftTypeCell(v.value),
    });
    try (try self.ensureGeneratedHelpers()).code_value_defs.put(.{ .value_ty = @backingInt(def.value_ty), .result_ty = @backingInt(v.value) }, .{ .ready = def.def_id });
}

/// The `Code.Value` variant `text` holding `payloads`.
pub fn codeValueVariant(self: *BodyContext, v: CodeValueTypes, comptime text: []const u8, payloads: []const DraftExprId) Allocator.Error!DraftExprId {
    const tags = self.typeStore().tagSpan(v.tags);
    const name = for (0..GuardedList.borrowLen(tags)) |index| {
        const tag = GuardedList.at(self.typeStore().tagSpan(v.tags), index);
        if (std.mem.eql(u8, self.nameStore().tagLabelText(tag.name), text)) break tag.name;
    } else Common.invariant("Code.Value has no variant " ++ text);
    return try self.addConstructorExpr(v.value, .{ .tag = .{ .name = name, .payloads = try self.addExprSpan(payloads) } });
}

/// One layer of the `Code.Value` of `value`, a value of `ty`: each
/// component's value is a call of its type's helper.
pub fn codeValueBody(
    self: *BodyContext,
    value: DraftExprId,
    ty: Type.TypeId,
    v: CodeValueTypes,
    pending: *std.ArrayList(PendingCodeValueDef),
) Allocator.Error!DraftExprId {
    const shape_ty = self.codeValueShapeType(ty);
    // `Bool` lowers as a nominal tag union, and its `Code.Value` is `Bool`, not `Wrap`.
    if (self.typeHasBuiltinOwner(shape_ty, .bool)) return try self.codeValueVariant(v, "Bool", &.{value});
    switch (self.typeStore().get(shape_ty)) {
        .primitive => |primitive| return switch (primitive) {
            .bool => try self.codeValueVariant(v, "Bool", &.{value}),
            .str => try self.codeValueVariant(v, "Str", &.{value}),
            .u128 => try self.codeValueVariant(v, "U128", &.{value}),
            .i128 => try self.codeValueVariant(v, "Int", &.{value}),
            inline .u8, .i8, .u16, .i16, .u32, .i32, .u64, .i64 => |int| try self.codeValueVariant(v, "Int", &.{
                try self.lowLevelExpr(@field(can.CIR.Expr.LowLevel, @tagName(int) ++ "_to_i128"), &.{value}, v.i128),
            }),
            .f32 => try self.codeValueVariant(v, "Frac", &.{try self.lowLevelExpr(.f32_to_f64, &.{value}, v.f64)}),
            .f64 => try self.codeValueVariant(v, "Frac", &.{value}),
            .dec => try self.codeValueVariant(v, "Dec", &.{value}),
            .u8x16, .i8x16, .u16x8, .i16x8, .u32x4, .i32x4, .u64x2, .i64x2 => Common.invariant("a slot type held a vector, which the walk refuses"),
        },
        .named => {
            const backing = nominalExprBackingType(self.typeStore(), shape_ty) orelse
                Common.invariant("a nominal type in a slot type had no backing");
            const inner = try self.addLocal(self.builder.symbols.fresh(), backing);
            const pat = try self.addPat(.{ .ty = shape_ty, .data = .{ .nominal = try self.bindPat(inner, backing) } });
            const wrapped = try self.codeValueVariant(v, "Wrap", &.{try self.codeValueCall(try self.localExpr(inner, backing), backing, v, pending)});
            return try self.addExpr(.{ .ty = v.value, .data = .{ .let_ = .{ .bind = pat, .value = value, .rest = wrapped } } });
        },
        .record => |span| {
            const items = try self.allocator.alloc(DraftExprId, span.len);
            defer self.allocator.free(items);
            for (items, 0..) |*item, index| {
                const field = self.spanFieldAt(span, index);
                const read = try self.addFieldAccessExpr(value, field.name, field.ty);
                item.* = if (field.value_ty.get()) |payload_ty|
                    try self.optionalFieldCodeValue(read, field.ty, payload_ty, v, pending)
                else
                    try self.codeValueCall(read, field.ty, v, pending);
            }
            return try self.codeValueVariant(v, "Record", &.{try self.addExpr(.{ .ty = v.list, .data = .{ .list = try self.addExprSpan(items) } })});
        },
        .zst => return try self.codeValueVariant(v, "Record", &.{try self.addExpr(.{ .ty = v.list, .data = .{ .list = try self.addExprSpan(&.{}) } })}),
        .tuple => |span| {
            const items = try self.allocator.alloc(DraftExprId, span.len);
            defer self.allocator.free(items);
            for (items, 0..) |*item, index| {
                const item_ty = self.spanTypeAt(span, index);
                const read = try self.addExpr(.{ .ty = item_ty, .data = .{ .tuple_access = .{ .tuple = value, .elem_index = @intCast(index) } } });
                item.* = try self.codeValueCall(read, item_ty, v, pending);
            }
            return try self.codeValueVariant(v, "Tuple", &.{try self.addExpr(.{ .ty = v.list, .data = .{ .list = try self.addExprSpan(items) } })});
        },
        .tag_union => |span| {
            var branches = std.ArrayList(DraftBranch).empty;
            defer branches.deinit(self.allocator);
            for (0..span.len) |index| {
                const tag = GuardedList.at(self.typeStore().tagSpan(span), index);
                if (try self.tagHasProvenUninhabitedPayload(tag)) continue;
                const pats = try self.allocator.alloc(DraftPatId, tag.payloads.len);
                defer self.allocator.free(pats);
                const payloads = try self.allocator.alloc(DraftExprId, tag.payloads.len);
                defer self.allocator.free(payloads);
                for (pats, payloads, 0..) |*pat, *payload, payload_index| {
                    const payload_ty = self.spanTypeAt(tag.payloads, payload_index);
                    const local = try self.addLocal(self.builder.symbols.fresh(), payload_ty);
                    pat.* = try self.bindPat(local, payload_ty);
                    payload.* = try self.codeValueCall(try self.localExpr(local, payload_ty), payload_ty, v, pending);
                }
                const tag_pat = try self.addPat(.{ .ty = shape_ty, .data = .{ .tag = .{
                    .name = tag.name,
                    .payloads = try self.addPatSpan(pats),
                } } });
                const name = try self.stringExpr(self.nameStore().tagLabelText(tag.name), v.str);
                const list = try self.addExpr(.{ .ty = v.list, .data = .{ .list = try self.addExprSpan(payloads) } });
                try branches.append(self.allocator, .{ .pat = tag_pat, .body = try self.codeValueVariant(v, "Tag", &.{ name, list }) });
            }
            return try self.addExpr(.{ .ty = v.value, .data = .{ .match_ = .{
                .scrutinee = value,
                .branches = try self.addBranchSpan(branches.items),
            } } });
        },
        .list => |elem_ty| {
            // let len = list_len(value)
            // loop (i = 0, out = with_capacity(len))
            //   if i == len then break out
            //   else continue (i + 1, append_unsafe(out, value_of(get_unsafe(value, i))))
            const len_local = try self.addLocal(self.builder.symbols.fresh(), v.u64);
            const len_value = try self.lowLevelExpr(.list_len, &.{value}, v.u64);
            const index_local = try self.addLocal(self.builder.symbols.fresh(), v.u64);
            const out_local = try self.addLocal(self.builder.symbols.fresh(), v.list);
            const index = try self.localExpr(index_local, v.u64);
            const done = try self.lowLevelExpr(.num_is_eq, &.{ index, try self.localExpr(len_local, v.u64) }, v.bool);
            const finish = try self.addExpr(.{ .ty = v.list, .data = .{ .break_ = try self.localExpr(out_local, v.list) } });
            const item = try self.lowLevelExpr(.list_get_unsafe, &.{ value, try self.localExpr(index_local, v.u64) }, elem_ty);
            const appended = try self.lowLevelExpr(.list_append_unsafe, &.{ try self.localExpr(out_local, v.list), try self.codeValueCall(item, elem_ty, v, pending) }, v.list);
            const next_index = try self.lowLevelExpr(.num_plus, &.{ try self.localExpr(index_local, v.u64), try self.intLiteralExpr(1, v.u64) }, v.u64);
            const step = try self.addExpr(.{ .ty = v.list, .data = .{ .continue_ = .{ .values = try self.addExprSpan(&.{ next_index, appended }) } } });
            const params = [_]BodyTypedLocal{
                .{ .local = index_local, .ty = v.u64 },
                .{ .local = out_local, .ty = v.list },
            };
            const initial_values = [_]DraftExprId{
                try self.intLiteralExpr(0, v.u64),
                try self.lowLevelExpr(.list_with_capacity, &.{try self.localExpr(len_local, v.u64)}, v.list),
            };
            const loop = try self.addExpr(.{ .ty = v.list, .data = .{ .loop_ = .{
                .params = try self.addTypedLocalSpan(&params),
                .initial_values = try self.addExprSpan(&initial_values),
                .body = try self.ifExpr(done, finish, step, v.list),
            } } });
            const items = try self.addExpr(.{ .ty = v.list, .data = .{ .let_ = .{
                .bind = try self.bindPat(len_local, v.u64),
                .value = len_value,
                .rest = loop,
            } } });
            return try self.codeValueVariant(v, "List", &.{items});
        },
        .box, .func, .erased, .hole => Common.invariant("a slot type held a shape no Code.Value expresses, which the checker refuses"),
    }
}

/// The `Code.Value` of an optional field, read as `slot`, its presence
/// slot of type `slot_ty`: `Absent` when the record does not hold the
/// field, and a call of the helper of `payload_ty`, the field's value
/// type, when it does.
pub fn optionalFieldCodeValue(
    self: *BodyContext,
    slot: DraftExprId,
    slot_ty: Type.TypeId,
    payload_ty: Type.TypeId,
    v: CodeValueTypes,
    pending: *std.ArrayList(PendingCodeValueDef),
) Allocator.Error!DraftExprId {
    const info = try self.optionalSlotInfo(slot_ty);
    self.assertSameType(info.payload_ty, payload_ty, "an optional field's presence slot held a type other than the field's value type");
    const missing_pat = try self.addPat(.{ .ty = slot_ty, .data = .{ .tag = .{
        .name = info.missing_tag.name,
        .payloads = try self.addPatSpan(&.{}),
    } } });
    const payload = try self.addLocal(self.builder.symbols.fresh(), payload_ty);
    const present_pat = try self.addPat(.{ .ty = slot_ty, .data = .{ .tag = .{
        .name = info.present_tag.name,
        .payloads = try self.addPatSpan(&.{try self.bindPat(payload, payload_ty)}),
    } } });
    const branches = [_]DraftBranch{
        .{ .pat = missing_pat, .body = try self.codeValueVariant(v, "Absent", &.{}) },
        .{ .pat = present_pat, .body = try self.codeValueCall(try self.localExpr(payload, payload_ty), payload_ty, v, pending) },
    };
    return try self.addExpr(.{ .ty = v.value, .data = .{ .match_ = .{
        .scrutinee = slot,
        .branches = try self.addBranchSpan(&branches),
    } } });
}

/// Whether `ty` has the shape `words` (`checked.CodeValueShape`) say,
/// which the reifier wrote from the slot's type. Debug builds only.
pub fn codeValueShapeMatches(self: *BodyContext, ty: Type.TypeId, words: []const u32) Allocator.Error!bool {
    const S = checked.CodeValueShape;
    // `opt_field` holds the value type of an optional field.
    const Item = union(enum) { ty: Type.TypeId, opt_field: Type.TypeId, field: names.RecordFieldNameId, tag: Type.Tag };
    var pending = std.ArrayList(Item).empty;
    defer pending.deinit(self.allocator);
    try pending.append(self.allocator, .{ .ty = ty });
    var at: usize = 0;
    while (pending.pop()) |item| {
        if (at >= words.len) return false;
        const word = words[at];
        at += 1;
        const current = switch (item) {
            .field => |name| {
                if (!std.mem.eql(u8, self.view.names.recordFieldLabelText(@fromBackingInt(word)), self.nameStore().recordFieldLabelText(name))) return false;
                continue;
            },
            .tag => |tag| {
                if (!std.mem.eql(u8, self.view.names.tagLabelText(@fromBackingInt(word)), self.nameStore().tagLabelText(tag.name))) return false;
                if (at >= words.len or words[at] != tag.payloads.len) return false;
                at += 1;
                continue;
            },
            .opt_field => |payload_ty| {
                if (word != @backingInt(S.opt_field)) return false;
                try pending.append(self.allocator, .{ .ty = payload_ty });
                continue;
            },
            .ty => |current| self.codeValueShapeType(current),
        };
        const shape = std.enums.fromInt(S, word) orelse return false;
        const content = self.typeStore().get(current);
        switch (shape) {
            .int => {
                if (at >= words.len) return false;
                const want = words[at];
                at += 1;
                const got: u32 = switch (content) {
                    .primitive => |primitive| switch (primitive) {
                        .u8, .i8, .u16, .i16, .u32, .i32, .u64, .i64, .u128, .i128 => @backingInt(primitive) - @backingInt(Type.Primitive.u8),
                        .bool,
                        .str,
                        .f32,
                        .f64,
                        .dec,
                        .u8x16,
                        .i8x16,
                        .u16x8,
                        .i16x8,
                        .u32x4,
                        .i32x4,
                        .u64x2,
                        .i64x2,
                        => return false,
                    },
                    .named,
                    .record,
                    .tuple,
                    .tag_union,
                    .list,
                    .box,
                    .func,
                    .erased,
                    .zst,
                    .hole,
                    => return false,
                };
                if (got != want) return false;
            },
            .frac => {
                if (at >= words.len) return false;
                const want: Type.Primitive = if (words[at] == 1) .f64 else .f32;
                at += 1;
                if (content != .primitive or content.primitive != want) return false;
            },
            .dec => if (content != .primitive or content.primitive != .dec) return false,
            .bool_ => if (!self.typeHasBuiltinOwner(current, .bool) and (content != .primitive or content.primitive != .bool)) return false,
            .str => if (content != .primitive or content.primitive != .str) return false,
            .list => switch (content) {
                .list => |elem| try pending.append(self.allocator, .{ .ty = elem }),
                .primitive,
                .named,
                .record,
                .tuple,
                .tag_union,
                .box,
                .func,
                .erased,
                .zst,
                .hole,
                => return false,
            },
            .wrap => try pending.append(self.allocator, .{ .ty = nominalExprBackingType(self.typeStore(), current) orelse return false }),
            .recursive => if (content != .named) return false,
            // An encoded slot's whole shape; its value comes from its encoder.
            .encoded => return false,
            // Only the field of a record that is optional has this shape.
            .opt_field => return false,
            .tuple => {
                if (at >= words.len or content != .tuple or content.tuple.len != words[at]) return false;
                at += 1;
                var index = content.tuple.len;
                while (index > 0) {
                    index -= 1;
                    try pending.append(self.allocator, .{ .ty = self.spanTypeAt(content.tuple, index) });
                }
            },
            .record => {
                if (at >= words.len) return false;
                const span: Type.Span = switch (content) {
                    .record => |span| span,
                    .zst => .empty(),
                    .primitive,
                    .named,
                    .tuple,
                    .tag_union,
                    .list,
                    .box,
                    .func,
                    .erased,
                    .hole,
                    => return false,
                };
                if (span.len != words[at]) return false;
                at += 1;
                var index = span.len;
                while (index > 0) {
                    index -= 1;
                    const field = self.spanFieldAt(span, index);
                    try pending.append(self.allocator, if (field.value_ty.get()) |payload_ty| .{ .opt_field = payload_ty } else .{ .ty = field.ty });
                    try pending.append(self.allocator, .{ .field = field.name });
                }
            },
            .tag_union => {
                if (at >= words.len or content != .tag_union or content.tag_union.len != words[at]) return false;
                at += 1;
                var index = content.tag_union.len;
                while (index > 0) {
                    index -= 1;
                    const tag = GuardedList.at(self.typeStore().tagSpan(content.tag_union), index);
                    var payload = tag.payloads.len;
                    while (payload > 0) {
                        payload -= 1;
                        try pending.append(self.allocator, .{ .ty = self.spanTypeAt(tag.payloads, payload) });
                    }
                    try pending.append(self.allocator, .{ .tag = tag });
                }
            },
        }
    }
    return at == words.len;
}

/// The Code instance table that instance root `argument` of this body's
/// module evaluates its constant with (design.md "Code Instance
/// Tables"): the table of the root's edge, then, for each literal
/// requirement the edge's scheme forwards, the forward entry its edge
/// names, until the requirement is the constant's own value. This is
/// the chain of the root's literal argument, as Boxy enters it
/// (`lowerLiteralChain`) and as the description step reads it
/// (`TableBuilder.requirementEntry`). A root at a forward edge reads
/// its own table, its constant's at the root's type
/// (`CodeOutput.rootTable`). Null where the constant's entry wrapper
/// has no inventory; `code_output.refused_table` where the description
/// step refused a table of the chain.
pub fn constantInstanceRootTable(self: *BodyContext, root_id: checked.ComptimeRootId, argument: checked.LiteralArgumentRoot) ?InstanceTableId {
    const output = self.view.code_output;
    if (output.rootTable(root_id)) |root_table| return switch (root_table) {
        .table => |table| .{ .view = self.view, .table = table },
        .refused => .{ .view = self.view, .table = code_output.refused_table },
    };
    var table: code_output.TableId = switch (output.edgeTable(code_output.CodeEdge.ofLiteralEdge(argument.edge)) orelse return null) {
        .table => |table| table,
        .refused => return .{ .view = self.view, .table = code_output.refused_table },
    };
    var template_view = self.builder.moduleForKeyBytes(output.tableTemplate(table).module.bytes) orelse
        Common.invariant("an instance table serves a template of a module that is not in the lowering input");
    var requirements = servedLiteralRequirements(template_view, output.tableTemplate(table));
    var index = argument.callee_requirement;
    while (true) {
        if (index >= requirements.len) Common.invariant("an instance root's chain names a literal requirement its scheme does not have");
        const requirement = requirements[index];
        index = requirement.callee_requirement;
        const edge: code_output.CodeEdge = switch (requirement.edge) {
            .literal => {
                std.debug.assert(requirement.site.kind == .constant_instance); // a constant instance root's chain ends at the constant's own value
                return .{ .view = self.view, .table = table };
            },
            .use, .node, .pattern_base => code_output.CodeEdge.ofLiteralEdge(requirement.edge),
            // An implicit edge that a scheme holds forwards as a use
            // does: through its entry of the holder's table where its
            // entry wrapper has an inventory (design.md "Code Instance
            // Tables").
            .implicit => |edge_index| blk: {
                std.debug.assert(template_view.templates.literalImplicitEdge(edge_index).holder != .none); // a requirement forwards only through a held edge
                std.debug.assert(template_view.code_output.edgeTable(.{ .implicit = edge_index }) == null); // a held edge has no table of its own (`closeImplicitEdges`)
                break :blk code_output.CodeEdge.ofLiteralEdge(requirement.edge);
            },
            // A platform requirement, a contract call and an instantiation
            // at a root's own type are held by no template, so no requirement
            // forwards through them.
            .requirement, .derivation_call, .canonical => Common.invariant("an instance root's chain forwards through an edge no template holds"),
            // An omission forwards as a use does, to its default's
            // table (design.md "Code Instance Tables").
            .omission => code_output.CodeEdge.ofLiteralEdge(requirement.edge),
        };
        if (codeInventories(template_view).forwardIndex(edge)) |forward| {
            table = switch (output.entry(table, forward)) {
                .forward => |nested| nested,
                .refused => return .{ .view = self.view, .table = code_output.refused_table },
                .node => Common.invariant("a forward entry of an instance table holds no table"),
            };
            const template = output.tableTemplate(table);
            template_view = self.builder.moduleForKeyBytes(template.module.bytes) orelse
                Common.invariant("an instance table serves a template of a module that is not in the lowering input");
            requirements = servedLiteralRequirements(template_view, template);
            continue;
        }
        // An edge to a generalized local function stays in the table of
        // the template whose body holds the function.
        const local_scope = switch (edge) {
            .use => |use| localScopeOfUse(template_view, use),
            .pattern_base => |root| localScopeOfUse(template_view, template_view.compile_time_roots.root(root).rootExpr()),
            // A held implicit edge with no entry reaches an entry
            // wrapper with no inventory, and an omission with no entry
            // a default with none.
            .node, .implicit, .omission => null,
            .requirement, .derivation_call, .canonical, .literal => Common.invariant("an instance root's chain forwards through an edge no template holds"),
        };
        if (local_scope) |scope| {
            requirements = template_view.templates.scopeLiteralRequirements(scope);
            continue;
        }
        // Any other edge that is no forward entry reaches a template with
        // no inventory. A template that uses one with an inventory at its
        // own variables has an inventory too, so the constant at the end
        // of the chain has none.
        if (@import("builtin").mode == .debug) self.assertConstantHasNoInventory(argument);
        return null;
    }
}

/// Debug check: the constant of instance root `argument` has no
/// inventory.
pub fn assertConstantHasNoInventory(self: *BodyContext, argument: checked.LiteralArgumentRoot) void {
    const view = self.builder.moduleForDigest(argument.site.module);
    const wrapper = view.entry_wrappers.lookupByRoot(argument.site.constantRoot()) orelse
        Common.invariant("a polymorphic constant's root has no entry wrapper");
    std.debug.assert(codeInventories(view).inventoryOf(wrapper.template.template) == null); // a chain with no table ends at a constant with no inventory
}

/// The instance table a use hands the template it names (D1): the table
/// the description step recorded for a closing use of this module, or,
/// for a forward use, the entry of the table in force that the use's
/// index in its holder's inventory names. Null for any other use. A
/// refused closing use is lowered as a crash (`closingUseRefused`), so
/// it never reaches here.
pub fn instancesForUse(self: *BodyContext, use: CIR.Expr.Idx) ?InstanceTableId {
    if (self.view.code_output.edgeTable(.{ .use = use })) |closing| return switch (closing) {
        .table => |table| .{ .view = self.view, .table = table },
        .refused => Common.invariant("a refused closing use reached its template"),
    };
    // A platform's use of a function it requires reads the table of the
    // requirement's closing use in the app (design.md "Code Instance
    // Tables").
    if (self.view.resolved_refs.lookupIdByExpr(use)) |id| switch (self.view.resolved_refs.ref(id)) {
        .platform_required_proc => |required| if (required.instances.get()) |table| return self.builder.requirementInstances(table),
        .local_param, .local_value, .local_mutable_version, .pattern_binder, .local_proc, .selected_hoisted_const, .top_level_const, .imported_const, .top_level_proc, .imported_proc, .hosted_proc, .platform_required_declaration, .platform_required_checked_error, .platform_required_const, .promoted_top_level_proc => {},
    };
    if (self.binding_instances) |binding| if (binding.forwarded_lookup) |lookup| if (lookup == use) return binding.table;
    const index = codeInventories(self.view).forwardIndex(.{ .use = use }) orelse return null;
    const in_force = self.evidence.instanceTable() orelse
        Common.invariant("a forward use was lowered with no instance table in force");
    return switch (in_force.view.code_output.entry(in_force.table, index)) {
        .forward => |table| .{ .view = in_force.view, .table = table },
        .node, .refused => Common.invariant("a forward use's table entry is not a table"),
    };
}

/// The instance table the use `ref` hands its template, for a body node
/// read in place.
pub fn instancesForExpr(self: *BodyContext, ref: ExprSite) ?InstanceTableId {
    return self.instancesForUse(ref.useNode() orelse return null);
}

/// Whether the description step refused the closing use that lowering
/// `ref` makes, and reported it (design.md "Code Instance Tables"). The
/// expression is then a crash in place of the use, and its operands are
/// not evaluated: a call whose callee is the use, the use itself, or a
/// platform's use of a requirement whose closing use the app refused.
pub fn closingUseRefused(self: *BodyContext, ref: ExprSite, data: ExprData) bool {
    const node = ref.useNode() orelse return false;
    return switch (data) {
        .call => |call| self.useRefusedAt(call.func),
        .lookup_local, .lookup_external, .lookup_required, .dispatch_call, .method_eq, .type_dispatch_call => self.useRefusedAt(node),
        .numeral, .str_from_quote, .str_segment, .str, .code_site, .bytes_literal, .list, .empty_list, .tuple, .match_, .if_, .record, .empty_record, .block, .tag, .nominal, .zero_argument_tag, .closure, .lambda, .binop, .unary_minus, .field_access, .interpolation, .structural_eq, .structural_hash, .tuple_access, .runtime_error, .crash, .dbg, .expect_err, .expect, .ellipsis, .anno_only, .break_, .continue_, .return_, .row_coerce, .for_, .hosted_lambda, .run_low_level => false,
    };
}

/// Whether the description step refused the use `use`.
pub fn useRefusedAt(self: *BodyContext, use: CIR.Expr.Idx) bool {
    if (self.view.code_output.edgeTable(codeUseEdge(self.view, use))) |closing| return closing == .refused;
    const id = self.view.resolved_refs.lookupIdByExpr(use) orelse return false;
    return switch (self.view.resolved_refs.ref(id)) {
        .platform_required_proc => |required| self.builder.requirementUseRefused(required.instances.get()),
        .local_param, .local_value, .local_mutable_version, .pattern_binder, .local_proc, .selected_hoisted_const, .top_level_const, .imported_const, .top_level_proc, .imported_proc, .hosted_proc, .platform_required_declaration, .platform_required_checked_error, .platform_required_const, .promoted_top_level_proc => false,
    };
}

/// The crash a refused `Code` site, identity call, input binding or
/// closing use lowers as. The description step reported the refusal, so
/// it is a checked error: evaluation that reaches it reports nothing
/// more.
pub fn refusedCodeData(self: *BodyContext) Allocator.Error!BodyExprData {
    return .{ .checked_error = try self.addStringLiteral("runtime error") };
}

/// A `Code` site's or identity call's value, restored as a constant at
/// `request_node`, or a crash where the description step refused it. A
/// site also reads the conversion roots of the literals its walk met, so
/// a rejected literal is evaluated and reported though nothing runs the
/// function it is in.
pub fn restoreCodeSiteAtNode(
    self: *BodyContext,
    expr: ExprSite,
    request_node: NodeId,
) Allocator.Error!DraftExprId {
    const node = expr.node();
    const output = self.view.code_output;
    // An instance site (D1): the table of the closing use that reached
    // this specialization holds its description, in the module of that
    // use.
    if (codeInventories(self.view).siteIndex(node)) |index| {
        const table = self.evidence.instanceTable() orelse
            Common.invariant("an instance site was lowered with no instance table in force");
        return switch (table.view.code_output.entry(table.table, index)) {
            .node => |described| try self.restoreConstNodeAtNode(table.view, self.view, described.value, request_node),
            .refused => try self.addExprWithTypeCell(DraftTypeCell.fromGraphNode(request_node), try self.refusedCodeData()),
            .forward => Common.invariant("an instance site's table entry is not a description"),
        };
    }
    if (self.view.module_env.store.codeReificationSiteForNode(can.ModuleEnv.nodeIdxFrom(node))) |site| {
        // The lambda a template returns stands for every call of the
        // template, and each call is a site described on its own. No
        // body that lowers runs it (`template_call` sites are leaves),
        // so it has no description of its own.
        if (site.kind == .template) Common.invariant("a template's returned lambda was lowered");
        return switch (output.site(node)) {
            .described => |described| try self.restoreConstNodeAtNode(self.view, self.view, described.value, request_node),
            .refused => try self.addExprWithTypeCell(DraftTypeCell.fromGraphNode(request_node), try self.refusedCodeData()),
        };
    }
    return switch (output.identity(node)) {
        .value => |value| try self.restoreConstNodeAtNode(self.view, self.view, value, request_node),
        .refused => try self.addExprWithTypeCell(DraftTypeCell.fromGraphNode(request_node), try self.refusedCodeData()),
    };
}

/// The Code instance table omission `index` of this body's module
/// passes its default, which has an inventory (design.md "Code Instance
/// Tables"): the omission's closing table, or its forward entry in the
/// table in force.
pub fn omissionInstances(self: *BodyContext, index: u32) InstanceTableId {
    if (self.view.code_output.edgeTable(.{ .omission = index })) |closing| return switch (closing) {
        .table => |table| .{ .view = self.view, .table = table },
        .refused => .{ .view = self.view, .table = code_output.refused_table },
    };
    const forward = codeInventories(self.view).forwardIndex(.{ .omission = index }) orelse
        Common.invariant("an omission of a default with a Code inventory has no instance table");
    const in_force = self.evidence.instanceTable() orelse
        Common.invariant("a forward omission was lowered with no instance table in force");
    return switch (in_force.view.code_output.entry(in_force.table, forward)) {
        .forward => |table| .{ .view = in_force.view, .table = table },
        .refused => .{ .view = in_force.view, .table = code_output.refused_table },
        .node => Common.invariant("a forward omission's table entry is not a table"),
    };
}

/// The Code instance table of evidence edge `node_id` of `site_view`
/// (design.md "Code Instance Tables"): a closed edge's own table, or,
/// for an edge at the variables of the template whose body holds it, the
/// entry of the table in force that its index in the template's
/// inventory names. Null where the node's target has no inventory.
pub fn evidenceEdgeInstances(self: *BodyContext, site_view: ModuleView, node_id: static_dispatch.EvidenceNodeId) ?InstanceTableId {
    if (site_view.code_output.edgeTable(.{ .node = node_id })) |closing| return switch (closing) {
        .table => |table| .{ .view = site_view, .table = table },
        // The edge's target lowers as a crash where it is reached.
        .refused => .{ .view = site_view, .table = code_output.refused_table },
    };
    const index = codeInventories(site_view).forwardIndex(.{ .node = node_id }) orelse return null;
    const in_force = self.evidence.instanceTable() orelse
        Common.invariant("a forward evidence edge was materialized with no instance table in force");
    return switch (in_force.view.code_output.entry(in_force.table, index)) {
        .forward => |table| .{ .view = in_force.view, .table = table },
        .node, .refused => Common.invariant("a forward evidence edge's table entry is not a table"),
    };
}

/// Whether the method a `direct` checked evidence reference selects was
/// refused (Q17): the key is the method of requirement `param`, whose
/// names are `params_view`'s, at the owner of the reference's
/// dispatcher. Evidence derived from a type reads the same refusal
/// (`findMethodTargetByNameFromStore`), so both give `checked_error`.
pub fn checkedEvidenceRefused(
    self: *BodyContext,
    site_view: ModuleView,
    ref: static_dispatch.CheckedEvidence,
    params_view: ModuleView,
    param: static_dispatch.EvidenceParamRecord,
) bool {
    // A dispatcher with no nominal head has no owner whose registry a
    // refusal names, as for evidence derived from a type
    // (`methodOwnerFromNode`).
    const owner = checkedMethodOwner(site_view, ref.dispatcher_ty) orelse return false;
    return self.builder.declaredMethodRefused(site_view.names, owner, params_view.names.methodNameText(param.method));
}

/// The scheme of a method bound to a computed callable: its entry
/// wrapper's, as a use of the binding by name reads it. The binding is a
/// value, so a use in its own module instantiates nothing. A use in
/// another module instantiates each variable that the value's type leaves
/// open, and its edge records a substitution of this scheme.
pub fn callableBindingSchema(view: ModuleView, binding: static_dispatch.CallableBindingTarget) SchemeRequirements {
    return templateSchemaIn(view, &view.templates.get(callableBindingOwnerTemplate(view, binding.template).template));
}

/// The table of a call the compiler makes of `lookup`'s target by the
/// type of a value (Q17): the description step's table of `method` at
/// the request's first parameter, or null where the target has no
/// inventory.
pub fn implicitInstanceTable(
    self: *BodyContext,
    lookup: MethodLookup,
    method: code_analyses.DescriptorMethod,
    request_fn_node: NodeId,
) Allocator.Error!?InstanceTableId {
    const template: names.ProcTemplate = switch (lookup.target.kind) {
        .procedure => |procedure| procedure.template,
        .callable_binding => |binding| callableBindingOwnerTemplate(lookup.view, binding.template),
        .local_proc, .structural => return null,
    };
    const template_view = self.builder.moduleForDigest(names.procTemplateModuleDigest(template));
    if (codeInventories(template_view).inventoryOf(template.template) == null) return null;
    const request_fn = try self.graph.functionNodes(request_fn_node);
    if (request_fn.args.len == 0) Common.invariant("a descriptor method's request takes no owner");
    const owner = (try self.specializationLookupTypeForNode(request_fn.args[0])) orelse
        Common.invariant("the owner type of a call the compiler makes of a descriptor method is open at the call");
    return self.builder.implicitInstanceTable(method, self.typeStore().equalityDigest(self.nameStore(), owner));
}

/// The Code instance table of the contract call `anchor` names
/// (design.md "Code Instance Tables"): the table of its edge, keyed by
/// the call's own contract and node. A contract call is closed, so the
/// table is the edge's own.
pub fn contractCallInstances(anchor: CheckedCodecContractAnchor) MethodInstances {
    const plans = anchor.view.static_dispatch_plans;
    const call = plans.generated_codec_derivations.items()[@backingInt(anchor.derivation)].callsSlice(plans)[anchor.call_index];
    const node = switch (call.resolution) {
        .callable => |node| node,
        .structural, .pending, .checked_error, .forwarded => Common.invariant("a codec call's target is no evidence node"),
    };
    const closing = anchor.view.code_output.edgeTable(.{ .derivation_call = .{ .derivation = anchor.derivation, .node = node } }) orelse return .none;
    return .{
        .table = switch (closing) {
            .table => |table| .{ .view = anchor.view, .table = table },
            // The target lowers as a crash where it is reached.
            .refused => .{ .view = anchor.view, .table = code_output.refused_table },
        },
    };
}

/// The Code instance table a direct dispatch passes its target: the
/// table of its node's edge (design.md "Code Instance Tables").
pub fn directDispatchInstances(self: *BodyContext, plan: static_dispatch.StaticDispatchCallPlan) ?InstanceTableId {
    return switch (plan.resolution) {
        .direct_closed, .direct_parametric => |direct| self.evidenceEdgeInstances(self.view, direct.evidence),
        .direct_pending, .evidence_dependent, .structural, .checked_error, .@"unreachable" => Common.invariant("a direct dispatch's plan names no direct target"),
    };
}

/// Where a component method a derived comparison or hash calls finds
/// its Code instance table: the call the compiler makes of `is_eq` or
/// `to_hash` by the component's type (Q17).
pub fn comparisonInstances(mode: DraftStructuralDerivationMode) MethodInstances {
    return .{ .implicit = switch (mode) {
        .equality => .is_eq,
        .hash => .to_hash,
        .tag_discriminant => Common.invariant("tag-discriminant equality requested a structural method call"),
    } };
}
