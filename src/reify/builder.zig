//! The builder: smart constructors over the rule table (I4).
//!
//! Every node is built here. A constructor first tries the rules of the table
//! whose root is the node's op; a rule that matches builds its result through
//! the same constructors, so a result that is itself a redex is rewritten at
//! once. A node no rule rewrites is hash-consed: an identical node in a region
//! that encloses the current one is returned instead of a new node.
//!
//! Test builds and `zig build reify-rules` also get the knockout switch, which
//! disables one rule, and the rules-off mode, which disables all of them, so
//! the derivation tool can build a redex without it being rewritten.

const std = @import("std");
const collections = @import("collections");
const builtin = @import("builtin");
const ir = @import("ir.zig");
const types_mod = @import("types.zig");
const prims = @import("prims.zig");
const table = @import("rules/table.zig");
const equal = @import("equal.zig");
const polarity = @import("polarity.zig");
const match = @import("match.zig");
const provenance = @import("provenance.zig");
const scalar = @import("scalar.zig");
const laws_mod = @import("laws.zig");
const ranges = @import("ranges.zig");
const lists_mod = @import("lists.zig");
const measure = @import("measure.zig");
const parity = @import("parity.zig");

const Allocator = std.mem.Allocator;
const Ref = ir.Ref;
const NodeId = ir.NodeId;
const RegionId = ir.RegionId;
const RowId = ir.RowId;
const TyId = ir.TyId;
const NameId = types_mod.NameId;
const LitId = ir.LitId;
const Op = ir.Op;

/// Whether the knockout switch and the rules-off mode are compiled in.
pub const hooks_enabled = builtin.is_test or @hasDecl(@import("root"), "reify_rule_hooks");

/// What a node's constructor receives, before any rule runs.
pub const NodeSpec = struct {
    op: Op,
    payload: u32 = 0,
    args: []const Ref = &.{},
    tys: []const TyId,
    regions: []const RegionId = &.{},
    aux: []const u32 = &.{},
};

/// A fact a dominating test established: the node `ref` has arm `key`. The
/// key of a `Bool` arm is 0 or 1. The key of a tag arm is the index of the
/// tag's name (`types.NameId`), so it holds whatever union the tag is read at.
/// An arm of a literal switch also states the literal: `lit` for a keyed arm,
/// and for the default arm the keys it excludes, in `excluded`.
pub const Fact = struct {
    ref: Ref,
    key: u32,
    /// The region the fact holds in: the arm, operand or loop body whose
    /// test or index established it. N13u reads it as the region an interval
    /// computed from the fact holds in.
    region: RegionId,
    lit: ?LitId = null,
    excluded: ir.Span = .empty,
    /// Set when `ref` is the index parameter of the body of a `ForList` over
    /// a list: the fact then names no arm, and only N13m reads it.
    loop: ?ListLoop = null,
    /// Set when `ref` is the index parameter of the body of a `ForRange`: its
    /// interval (N13u). The fact names no arm, and only N13u reads it.
    index: ?ir.Interval = null,

    /// Whether the fact is a test's arm, which names an arm key.
    fn isTest(f: Fact) bool {
        return f.loop == null and f.index == null;
    }
};

/// The list a `ForList` body runs over, and the body's element parameter.
pub const ListLoop = struct { list: Ref, element: Ref };

const OpenRegion = struct {
    /// The region nodes are built in: the region the caller opened, or the
    /// join the last exiting switch in it continues in.
    region: RegionId,
    fact_mark: u32,
    /// Where this region's exiting switches start in `Builder.links`.
    link_mark: u32,
};

/// An exiting switch of a region still open: the region it ends, and the
/// join the code after it continues in, or `none` where every path exits.
const Link = struct {
    owner: RegionId,
    sw: NodeId,
    join: RegionId,
};

/// The context rules that are algorithms, not rows (plan 3.3): N7b over
/// positions, N13r over a switch's arms, N13w over the arms that reach a
/// rejected literal, N13m over the facts of a bound, N13d over `Bool.not`,
/// N14a over a call, N13u over the intervals of the fact stack, and N15c's
/// parameter half over the root's parameter positions, which the rule
/// table's terms do not name. A test turns one off to see its rule stop.
pub const Algorithm = enum {
    interchange,
    /// N15c's parameter half: two root parameters in parameter order.
    param_order,
    /// N13u: a comparison with a literal that an interval decides.
    range_compare,
    /// N13u: a checked `plus`, `minus` or `times` that an interval proves
    /// fits is speculatable in the regions of its facts.
    range_fit,
    /// N13u with N15a: a checked `plus` chain whose operands' intervals
    /// prove no grouping overflows is one `Prim`.
    range_chain,
    case_of_case,
    rejected_arm,
    /// N13v: an op over a switch that folds in every arm but at most one
    /// moves into the arms, and its mirror over a literal switch with one key.
    sink_op,
    /// N13v's N7d mirror: an op over a switch on an `And`, an `Or` or a
    /// `Bool` switch goes into the outer arms of the nested switches that an
    /// N7d merge row reads it back as (`Builder.sinkMerged`).
    sink_merged,
    /// N13v's N13x mirror: an op over `f(w, S)`, where `f` is an op N13x
    /// hoists, goes with `f` into the arms of the switch `S`
    /// (`Builder.sinkHoisted`).
    sink_hoisted,
    /// N13v's fold test reads the other operands in the arm's view
    /// (`Builder.armOp`).
    sink_view,
    /// N13x: a switch whose every arm ends in the same op, with the same
    /// operands in every position but one, is that op over a switch.
    hoist_op,
    /// N13g over one output of a switch that has several: an output that
    /// every arm gives as one value from outside the switch is that value
    /// (`rebuild.zig`). The table row is the switch with one output.
    invariant_output,
    /// N15d: a `Bool.is_eq` is one canonical parity chain (`parity.zig`).
    parity_chain,
    /// N13y: a `Bool` switch whose arms are a value and its negation is
    /// the parity chain of its scrutinee and that value.
    parity_switch,
    bounded_get,
    decided_not,
    /// N13d through a negation: an earlier `And` or `Or` operand
    /// `Bool.not(x)` decides `x` the other way.
    negated_operand,
    /// N13d through N13t: a test fact on `t` decides N13t's negation of `t`
    /// the other way (`Builder.dualOf`).
    fact_polarity,
    /// N13c over `Try.ok_or`: `ok_or` of a known tag.
    known_ok_or,
    scalar_call,
    /// The laws of layer L (`laws.zig`), N16a to N16f.
    law_map,
    law_keep_if,
    law_fold,
    law_fusion,
    law_iter_map,
    law_is_empty,
    /// N11n: a general loop's leading test that every edge decides.
    decided_test,
    /// N11o: a derived counter of a bounded loop.
    derived_counter,
    /// N17 over known lists (`lists.zig`), one switch per step: N17a to N17h.
    list_len,
    list_get,
    list_lookup,
    list_build,
    list_map,
    list_fold,
    list_unroll,
    list_iterate,
};

/// The rules on exits and joins (normal-form 3.11), which run when an
/// exiting switch's region closes. T1 is how the walk builds them.
pub const ExitRule = enum { t2, t3, t4, t5, t6 };

/// The structural key of a node for hash-consing: a slice of `key_words`.
const NodeKey = struct { start: u32, len: u32 };

const NodeKeyContext = struct {
    words: *const std.ArrayList(u32),

    pub fn hash(ctx: NodeKeyContext, key: NodeKey) u64 {
        return std.hash.Wyhash.hash(0, std.mem.sliceAsBytes(ctx.words.items[key.start..][0..key.len]));
    }

    pub fn eql(ctx: NodeKeyContext, a: NodeKey, b: NodeKey) bool {
        return std.mem.eql(u32, ctx.words.items[a.start..][0..a.len], ctx.words.items[b.start..][0..b.len]);
    }
};

const LitKey = struct {
    ty: TyId,
    tag: u8,
    bits: u128,
    str: ir.Span,
};

const LitKeyContext = struct {
    store: *const ir.Store,

    /// Whether a key of this tag carries bytes in `str`: a `Str`, an
    /// embedded file, or the digits of a numeral.
    fn hasBytes(tag: u8) bool {
        return tag == 3 or tag == 5 or tag == 6;
    }

    pub fn hash(ctx: LitKeyContext, key: LitKey) u64 {
        var h = std.hash.Wyhash.init(0);
        h.update(std.mem.asBytes(&key.ty));
        h.update(&.{key.tag});
        h.update(std.mem.asBytes(&key.bits));
        if (hasBytes(key.tag)) h.update(ctx.store.byteSlice(key.str));
        return h.final();
    }

    pub fn eql(ctx: LitKeyContext, a: LitKey, b: LitKey) bool {
        if (a.ty != b.ty or a.tag != b.tag or a.bits != b.bits) return false;
        if (!hasBytes(a.tag)) return true;
        return std.mem.eql(u8, ctx.store.byteSlice(a.str), ctx.store.byteSlice(b.str));
    }
};

/// What decides whether a node of an op is speculatable (normal-form 1.1).
/// The list is covered by the normal-form version (`mod.zig`).
pub const OpSpeculatable = enum {
    always,
    never,
    /// The builtin's entry in `prims.zig`.
    by_prim,
    /// The called row's flag.
    by_row,
    /// Every region: speculatable, and ending in a value or a `Continue`.
    by_regions,
};

/// The rule for nodes of `op`.
pub fn opSpeculatable(op: Op) OpSpeculatable {
    return switch (op) {
        .lit, .record, .tuple, .list, .tag, .wrap, .unwrap, .closure, .field, .index, .opt_field, .lambda => .always,
        // `Payload` and `Elem` are defined only under the test that dominates them.
        .payload, .elem, .crash, .derived, .loop, .apply => .never,
        .prim => .by_prim,
        .call => .by_row,
        .and_, .or_, .switch_, .for_range, .for_list => .by_regions,
    };
}

/// What makes the row a call specializes to (N8i): `row` with parameter
/// `param` bound to a closure of `closure`, whose captures become that
/// many parameters in its place. Returns the finalized row, or null where
/// the closure's row is not finalized yet, as in the component being
/// simplified.
pub const Specializer = struct {
    ctx: *anyopaque,
    run: *const fn (ctx: *anyopaque, b: *Builder, row: RowId, param: u32, closure: RowId, captures: []const TyId) SpecializeError!?Specialized,
};

/// A row a call specializes to, and, where finalizing it renumbered its
/// parameters (N8f), their new order by the index they were built with.
pub const Specialized = struct {
    row: RowId,
    order: ?[]const u32,
};

/// What a call of a row N14a splits calls instead: the row with the split
/// parameters, in its order when finalizing it renumbered them, and the
/// shape of each parameter of the row the call named.
pub const Scalarized = struct {
    row: RowId,
    order: ?[]const u32,
    shapes: []const scalar.Shape,
};

/// The row a call of a finalized row (N14a) is made to: `row` with each
/// parameter its shape splits replaced by the components. Returns null where
/// no parameter of the row splits.
pub const Scalarizer = struct {
    ctx: *anyopaque,
    run: *const fn (ctx: *anyopaque, b: *Builder, row: RowId) SpecializeError!?Scalarized,
};

/// The row a closure of a row that a law of layer L built names (`laws.zig`):
/// the row itself, or a row that keeps the closure's convention, and the
/// captures that row still reads, by their index among the built row's.
pub const LawClosure = struct { row: RowId, kept: []const u32 };

/// Simplifies and finalizes `row`, a row a law just built whose first
/// `captures` parameters are the values a closure of it captures, and gives
/// the row a closure of it names. Returns null where it stopped with an
/// error, which the driver keeps.
///
/// `inline_row` builds the body of `row` in the current region over `args`
/// for its parameters: the known function a law calls, inlined (N16c, N16d).
/// It returns null for a row that cannot be inlined, a recursive one or one
/// whose body can end in `Return` in a nested region (V1).
pub const Laws = struct {
    ctx: *anyopaque,
    close: *const fn (ctx: *anyopaque, b: *Builder, row: RowId, captures: u32) SpecializeError!?LawClosure,
    inline_row: *const fn (ctx: *anyopaque, b: *Builder, row: RowId, args: []const Ref, ty: TyId) Allocator.Error!?Ref,
};

/// Builds the body of `row` in the current region over `args` for its
/// parameters, at the type `ty`: a known function inlined where its value is
/// read (N17e reads a predicate's value so). Returns null for a row that
/// cannot be inlined, a recursive one or one whose body can end in `Return`
/// in a nested region (V1).
pub const Inliner = struct {
    ctx: *anyopaque,
    run: *const fn (ctx: *anyopaque, b: *Builder, row: RowId, args: []const Ref, ty: TyId) Allocator.Error!?Ref,
};

/// Why a specialization stopped: the driver's errors, which the builder
/// hands back through the call it was building.
pub const SpecializeError = error{ MeasureDidNotFall, RoundBoundExceeded, InvariantBroken } || Allocator.Error;

/// The smart-constructor builder over one store.
pub const Builder = struct {
    gpa: Allocator,
    store: *ir.Store,
    types: *types_mod.Types,
    row: RowId = RowId.of(0),
    open: std.ArrayList(OpenRegion) = .empty,
    facts: std.ArrayList(Fact) = .empty,
    cons: std.HashMapUnmanaged(NodeKey, NodeId, NodeKeyContext, std.hash_map.default_max_load_percentage) = .empty,
    key_words: std.ArrayList(u32) = .empty,
    /// Per node: the previous node with the same key, for keys built in several regions.
    same_key: std.ArrayList(NodeId) = .empty,
    lits: std.HashMapUnmanaged(LitKey, LitId, LitKeyContext, std.hash_map.default_max_load_percentage) = .empty,
    /// The exiting switches of the open regions, innermost last.
    links: std.ArrayList(Link) = .empty,
    /// Per region: how many nodes sit in it, nested regions not counted.
    region_nodes: std.ArrayList(u32) = .empty,
    /// Per region: the values its parameters stand for while a join is
    /// inlined at a jump.
    param_subst: collections.DenseMapUnmanaged(RegionId, []const Ref) = .empty,
    /// Per node: its latest copy, reused while the copy is visible.
    copy_of: std.ArrayList(?Ref) = .empty,
    /// Per region: its latest copy.
    region_copy: std.ArrayList(RegionId) = .empty,
    /// The builtins this store names, by `owner ++ "\x00" ++ method ++
    /// "\x00" ++ role`.
    named_prims: std.StringHashMapUnmanaged(ir.PrimId) = .empty,
    /// The functions of packages this store names, by their definitions.
    declared_prims: std.AutoHashMapUnmanaged(ir.Definition, ir.PrimId) = .empty,
    hooks: if (hooks_enabled) Hooks else void = if (hooks_enabled) .{} else {},
    /// Where set, a call that passes a known closure for a function
    /// parameter of a finalized row calls a row specialized to it (N8i,
    /// N8d). The driver sets it; the row is simplified and finalized before
    /// the call is built.
    specializer: ?Specializer = null,
    /// Where set, a call of a finalized row with an aggregate parameter that
    /// the row only reads by field or index calls the row with the parameter
    /// split (N14a). The driver sets it.
    scalarizer: ?Scalarizer = null,
    /// Where set, the site opts into layer L (`laws.zig`, normal-form 3.16),
    /// and a row a law builds is simplified and finalized through it. The
    /// driver sets it for a `Code.Lawful(f)` site only.
    laws: ?Laws = null,
    /// Where set, a known function's body can be built where its value is
    /// read (`Inliner`). The driver sets it for every site.
    inliner: ?Inliner = null,
    /// Whether this is the settle round of the component being simplified:
    /// the round after one that changed nothing. The driver sets it. N15a
    /// over a checked `plus` flattens only in it, so a chain reads its
    /// operands as they are once the row has settled, and an operand that
    /// a later round would fold or decide cannot be spliced in before.
    settle_round: bool = false,
    /// The operands of the node being built that it is the only reader of,
    /// which the rebuild knows from the placement's uses. N13r and N13w move
    /// a switch into the arms of the value switch it tests only when the
    /// switch is the only reader of that output, and N13v moves an op into
    /// the arms of a switch only then, so the value switch dies and nothing is
    /// computed twice. N16d reads it for the list an outer map reads.
    sole_reads: []const Ref = &.{},
    /// While N15d builds the chain it made (`parityChain`): its operands, so
    /// that the constructor does not read its own result again.
    parity_emit: ?[]const Ref = null,
    /// While case-of-case copies an outer arm (N13r): the switch output that
    /// the arm reads, and the known value it stands for in the arm.
    case_subst: ?struct { from: Ref, to: Ref } = null,
    /// The origins of what is being built (N10): every node built, or found
    /// again by hash-consing, takes them. The walk sets one per expression,
    /// and a rebuild the copied node's.
    origins: []const provenance.OriginId = &.{},

    /// The test hooks: which rules are disabled, and how often each rule fired.
    pub const Hooks = struct {
        rules_off: bool = false,
        knocked_out: [table.count]bool = @splat(false),
        fired: [table.count]u32 = @splat(0),
        /// The rewrites an algorithm made rather than a row: N7 over a
        /// literal switch, N13d over switches and operands, and the exit rules.
        algorithm_steps: u32 = 0,
        exits_off: std.EnumSet(ExitRule) = .empty,
        exits_fired: std.EnumArray(ExitRule, u32) = .initFill(0),
        algorithms_off: std.EnumSet(Algorithm) = .empty,
        algorithms_fired: std.EnumArray(Algorithm, u32) = .initFill(0),
        /// Where set, the driver's placements break ties at random from it
        /// (L6, `place.Ties`).
        shuffle: ?std.Random = null,
    };

    fn exitRuleOn(self: *Builder, rule: ExitRule) bool {
        if (!hooks_enabled) return true;
        if (self.hooks.rules_off or self.hooks.exits_off.contains(rule)) return false;
        return true;
    }

    fn exitRuleFired(self: *Builder, rule: ExitRule) void {
        if (!hooks_enabled) return;
        self.hooks.exits_fired.getPtr(rule).* += 1;
        self.hooks.algorithm_steps += 1;
    }

    /// Whether the node being built is the only reader of `ref` (`sole_reads`).
    pub fn readsAlone(self: *const Builder, ref: Ref) bool {
        return std.mem.findScalar(Ref, self.sole_reads, ref) != null;
    }

    /// Whether every row of the rule table is on: no test hook turned the
    /// rules off or knocked a row out.
    pub fn rowsOn(self: *const Builder) bool {
        if (!hooks_enabled) return true;
        return !self.hooks.rules_off and std.mem.findScalar(bool, &self.hooks.knocked_out, true) == null;
    }

    pub fn algorithmOn(self: *const Builder, a: Algorithm) bool {
        if (!hooks_enabled) return true;
        return !self.hooks.rules_off and !self.hooks.algorithms_off.contains(a);
    }

    pub fn algorithmFired(self: *Builder, a: Algorithm) void {
        if (!hooks_enabled) return;
        self.hooks.algorithms_fired.getPtr(a).* += 1;
        self.hooks.algorithm_steps += 1;
    }

    fn algorithmStep(self: *Builder) void {
        if (hooks_enabled) self.hooks.algorithm_steps += 1;
    }

    pub fn init(gpa: Allocator, store: *ir.Store, types: *types_mod.Types) Builder {
        return .{ .gpa = gpa, .store = store, .types = types };
    }

    pub fn deinit(self: *Builder) void {
        self.open.deinit(self.gpa);
        self.facts.deinit(self.gpa);
        self.cons.deinit(self.gpa);
        self.key_words.deinit(self.gpa);
        self.same_key.deinit(self.gpa);
        self.lits.deinit(self.gpa);
        self.links.deinit(self.gpa);
        self.region_nodes.deinit(self.gpa);
        self.param_subst.deinit(self.gpa);
        self.copy_of.deinit(self.gpa);
        self.region_copy.deinit(self.gpa);
        var keys = self.named_prims.keyIterator();
        while (keys.next()) |k| self.gpa.free(k.*);
        self.named_prims.deinit(self.gpa);
        self.declared_prims.deinit(self.gpa);
    }

    fn trackRegion(self: *Builder, r: RegionId) Allocator.Error!void {
        std.debug.assert(r.index() == self.region_nodes.items.len);
        try self.region_nodes.append(self.gpa, 0);
        try self.region_copy.append(self.gpa, RegionId.none);
    }

    fn pushOpen(self: *Builder, r: RegionId, fact_mark: usize) Allocator.Error!void {
        try self.open.append(self.gpa, .{ .region = r, .fact_mark = @intCast(fact_mark), .link_mark = @intCast(self.links.items.len) });
    }

    /// The region nodes are built in.
    pub fn current(self: *const Builder) RegionId {
        return self.open.items[self.open.items.len - 1].region;
    }

    /// Whether a row is being built: `beginRow` ran and `endRow` has not.
    pub fn building(self: *const Builder) bool {
        return self.open.items.len > 0;
    }

    /// Whether the region nodes are built in is the row body, or a join the
    /// row body continued in, so a terminator ends the row (`endRow`).
    pub fn atRowBody(self: *const Builder) bool {
        return self.open.items.len == 1;
    }

    /// Start a row with these parameter types; its body becomes the current region.
    pub fn beginRow(self: *Builder, params: []const TyId, result: TyId) Allocator.Error!RowId {
        std.debug.assert(self.open.items.len == 0);
        const row = RowId.of(@intCast(self.store.rows.items.len));
        self.row = row;
        self.cons.clearRetainingCapacity();
        self.key_words.clearRetainingCapacity();
        const param_span = try self.store.addTys(params);
        const body = try self.store.appendRegion(.{
            .kind = .row_body,
            .row = row,
            .parent = .none,
            .owner = .none,
            .params = .empty,
            .end = .{ .kind = .open, .target = 0, .refs = .empty },
            .depth = 0,
            .speculatable = true,
        });
        try self.store.rows.append(self.gpa, .{ .params = param_span, .result = result, .body = body, .recursive = false, .speculatable = false });
        try self.trackRegion(body);
        try self.pushOpen(body, self.facts.items.len);
        return row;
    }

    /// Start a new body for the existing row `row`, which becomes the
    /// current region, as `beginRow` starts one for a new row. The rebuild
    /// (`rebuild.zig`) copies the old body into it; the old body's regions
    /// and nodes stay in the store, and nothing reaches them once the row
    /// ends. The row keeps its `speculatable` flag until `endRow`.
    pub fn rebuildRow(self: *Builder, row: RowId) Allocator.Error!void {
        std.debug.assert(self.open.items.len == 0);
        self.row = row;
        self.cons.clearRetainingCapacity();
        self.key_words.clearRetainingCapacity();
        const body = try self.store.appendRegion(.{
            .kind = .row_body,
            .row = row,
            .parent = .none,
            .owner = .none,
            .params = .empty,
            .end = .{ .kind = .open, .target = 0, .refs = .empty },
            .depth = 0,
            .speculatable = true,
        });
        self.store.rows.items[row.index()].body = body;
        try self.trackRegion(body);
        try self.pushOpen(body, self.facts.items.len);
    }

    /// Close the row body with `end`. A `Return` the body ends in is its
    /// value (T6).
    pub fn endRow(self: *Builder, end: EndSpec) Allocator.Error!void {
        std.debug.assert(self.open.items.len == 1);
        const body = self.store.row(self.row).body;
        // The row's value, where the body continued in the join of an
        // exiting switch, leaves the row from that join: it is a `Return`,
        // which the exit rules read as the terminator it is, and T6 makes
        // the body's own end a value again.
        const continued = self.links.items.len > self.open.items[0].link_mark;
        if (continued and end == .value) {
            std.debug.assert(end.value.len == 1);
            try self.close(.{ .return_ = end.value[0] });
        } else try self.close(end);
        const e = self.store.region(body).end;
        if (e.kind == .return_ and self.exitRuleOn(.t6)) {
            self.store.setEnd(body, .{ .kind = .value, .target = 0, .refs = e.refs });
            self.exitRuleFired(.t6);
        }
        const r = self.store.region(body);
        self.store.rows.items[self.row.index()].speculatable = r.speculatable and r.end.kind == .value;
    }

    /// Close the lambda body `body`, the current region or the region a
    /// join of it continues, with `end`, as `endRow` closes a row body: a
    /// value after a join leaves the lambda in `Return`, and a `Return` the
    /// body ends in is its value (T6).
    pub fn endLambda(self: *Builder, body: RegionId, end: EndSpec) Allocator.Error!void {
        std.debug.assert(self.store.region(body).kind == .lambda_body);
        const top = self.open.items[self.open.items.len - 1];
        const continued = self.links.items.len > top.link_mark;
        if (continued and end == .value) {
            std.debug.assert(end.value.len == 1);
            try self.close(.{ .return_ = end.value[0] });
        } else try self.close(end);
        const e = self.store.region(body).end;
        if (e.kind == .return_ and self.exitRuleOn(.t6)) {
            self.store.setEnd(body, .{ .kind = .value, .target = 0, .refs = e.refs });
            self.exitRuleFired(.t6);
        }
    }

    /// What one row's construction holds while another row is built inside
    /// it: a call names a callee that the walk describes on the spot.
    pub const Suspended = struct {
        row: RowId,
        open: std.ArrayList(OpenRegion),
        facts: std.ArrayList(Fact),
        links: std.ArrayList(Link),
        cons: std.HashMapUnmanaged(NodeKey, NodeId, NodeKeyContext, std.hash_map.default_max_load_percentage),
        key_words: std.ArrayList(u32),
    };

    /// Set the row being built aside, so another can begin; `resumeRow`
    /// takes it back once that one ends.
    pub fn suspendRow(self: *Builder) Suspended {
        const s: Suspended = .{ .row = self.row, .open = self.open, .facts = self.facts, .links = self.links, .cons = self.cons, .key_words = self.key_words };
        self.open = .empty;
        self.facts = .empty;
        self.links = .empty;
        self.cons = .empty;
        self.key_words = .empty;
        return s;
    }

    /// Free a row `suspendRow` set aside that is never taken back: the walk
    /// abandoned the site it belongs to.
    pub fn dropSuspended(self: *Builder, s: Suspended) void {
        var dropped = s;
        dropped.open.deinit(self.gpa);
        dropped.facts.deinit(self.gpa);
        dropped.links.deinit(self.gpa);
        dropped.cons.deinit(self.gpa);
        dropped.key_words.deinit(self.gpa);
    }

    /// Take back a row `suspendRow` set aside. The row built since has ended.
    pub fn resumeRow(self: *Builder, s: Suspended) void {
        std.debug.assert(self.open.items.len == 0 and self.links.items.len == 0);
        self.open.deinit(self.gpa);
        self.facts.deinit(self.gpa);
        self.links.deinit(self.gpa);
        self.cons.deinit(self.gpa);
        self.key_words.deinit(self.gpa);
        self.row = s.row;
        self.open = s.open;
        self.facts = s.facts;
        self.links = s.links;
        self.cons = s.cons;
        self.key_words = s.key_words;
    }

    /// Open a nested region; it becomes the current region.
    pub fn openRegion(self: *Builder, kind: ir.RegionKind, params: []const TyId) Allocator.Error!RegionId {
        std.debug.assert(kind != .row_body);
        const parent = self.current();
        const param_span = try self.store.addTys(params);
        const r = try self.store.appendRegion(.{
            .kind = kind,
            .row = self.row,
            .parent = parent,
            .owner = .none,
            .params = param_span,
            .end = .{ .kind = .open, .target = 0, .refs = .empty },
            .depth = self.store.region(parent).depth + 1,
            .speculatable = true,
        });
        try self.trackRegion(r);
        try self.pushOpen(r, self.facts.items.len);
        return r;
    }

    /// Open the arm of a `Bool` switch on `scrutinee` that `key` selects, under that fact.
    pub fn openArm(self: *Builder, scrutinee: Ref, key: u32) Allocator.Error!RegionId {
        if (std.debug.runtime_safety and self.types.get(self.store.refTy(self.row, scrutinee)) == .tag_union)
            @import("base").invariant("reify builder: a tag switch opens its arms by tag name", .{});
        const r = try self.openRegion(.arm, &.{});
        try self.facts.append(self.gpa, .{ .ref = scrutinee, .key = key, .region = r });
        return r;
    }

    /// Open the arm of a tag switch on `scrutinee` for the tag `name`, under
    /// the fact that the scrutinee is that tag.
    pub fn openTagArm(self: *Builder, scrutinee: Ref, name: NameId) Allocator.Error!RegionId {
        const r = try self.openRegion(.arm, &.{});
        try self.facts.append(self.gpa, .{ .ref = scrutinee, .key = name.index(), .region = r });
        return r;
    }

    /// Open arm `i` of a switch on `scrutinee` that keeps the arms of an
    /// existing switch over the same scrutinee type: a literal arm when `keys`
    /// is not empty, the tag of member `i` for a tag union, and else `Bool`
    /// arm `i`.
    pub fn openArmAt(self: *Builder, scrutinee: Ref, keys: []const u32, i: u32) Allocator.Error!RegionId {
        if (keys.len > 0) return self.openLitArm(scrutinee, keys, i);
        const ty = self.store.refTy(self.row, scrutinee);
        return switch (self.types.get(ty)) {
            .tag_union => |span| self.openTagArm(scrutinee, self.types.memberSlice(span)[i].name),
            .bool_, .str, .int, .float, .dec, .record, .tuple, .list, .nominal, .func, .opaque_, .recursive => self.openArm(scrutinee, i),
        };
    }

    /// Open arm `arm` of a literal switch on `scrutinee` whose keyed arms
    /// test `keys`, one `LitId` each in source order: under the fact that
    /// the scrutinee is `keys[arm]`, or, for the default arm at
    /// `keys.len`, that it is none of them.
    pub fn openLitArm(self: *Builder, scrutinee: Ref, keys: []const u32, arm: u32) Allocator.Error!RegionId {
        const r = try self.openRegion(.arm, &.{});
        try self.facts.append(self.gpa, if (arm < keys.len)
            .{ .ref = scrutinee, .key = arm, .region = r, .lit = LitId.of(keys[arm]) }
        else
            .{ .ref = scrutinee, .key = arm, .region = r, .excluded = try self.store.addWords(keys) });
        return r;
    }

    /// Open an `And` or `Or` operand after the first, under the fact that the
    /// operands before it decided nothing: `True` for `And`, `False` for `Or`.
    pub fn openOperand(self: *Builder, earlier: []const Ref, op: Op) Allocator.Error!RegionId {
        const r = try self.openRegion(.operand, &.{});
        const key: u32 = switch (op) {
            .and_ => 1,
            .or_ => 0,
            .lit, .crash, .derived, .record, .tuple, .list, .tag, .wrap, .closure, .field, .index, .payload, .elem, .opt_field, .unwrap, .prim, .call, .switch_, .for_range, .for_list, .loop, .lambda, .apply => unreachable, // openOperand is only called for the operands of an And or Or node
        };
        for (earlier) |e| try self.facts.append(self.gpa, .{ .ref = e, .key = key, .region = r });
        return r;
    }

    /// Note that the open region `body` is the body of a `ForList` over
    /// `list`: its index parameter is in range of `list`, and its element
    /// parameter is the element at that index (N13m). The fact holds until
    /// the body closes.
    pub fn noteListLoop(self: *Builder, body: RegionId, list: Ref) Allocator.Error!void {
        std.debug.assert(self.open.items[self.open.items.len - 1].region == body);
        try self.facts.append(self.gpa, .{
            .ref = Ref.regionParam(body, 0),
            .key = 0,
            .region = body,
            .loop = .{ .list = list, .element = Ref.regionParam(body, 1) },
        });
    }

    /// Note that the open region `body` is the body of a `ForRange` from
    /// `start` to `end`: its index parameter runs from the least value of
    /// `start`'s interval to the greatest of `end`'s, less one when the range
    /// excludes its end (N13u). The fact holds until the body closes.
    pub fn noteRangeLoop(self: *Builder, body: RegionId, start: Ref, end: Ref, inclusive: bool) Allocator.Error!void {
        std.debug.assert(self.open.items[self.open.items.len - 1].region == body);
        const a = self.rangeOf(start) orelse return;
        const b = self.rangeOf(end) orelse return;
        try self.facts.append(self.gpa, .{
            .ref = Ref.regionParam(body, 0),
            .key = 0,
            .region = body,
            .index = ranges.ofIndex(a.interval, b.interval, inclusive),
        });
    }

    /// How a region ends, as the caller states it.
    pub const EndSpec = union(ir.EndKind) {
        open: void,
        value: []const Ref,
        jump: struct { join: RegionId, args: []const Ref },
        return_: Ref,
        branch: NodeId,
        continue_: []const Ref,
        break_: []const Ref,
    };

    // N13d on a region's value: a `Bool` that a dominating arm or an earlier
    // `And` or `Or` operand decided is the literal it decided, so `if c a else c`
    // ends its `False` arm in `False` and meets `c and a`.
    fn decidedRefs(self: *Builder, refs: []const Ref) Allocator.Error!ir.Span {
        var out: ?[]Ref = null;
        defer if (out) |o| self.gpa.free(o);
        for (refs, 0..) |r, i| {
            if (self.types.get(self.store.refTy(self.row, r)) != .bool_) continue;
            const key = try self.knownKey(r) orelse continue;
            if (out == null) out = try self.gpa.dupe(Ref, refs);
            out.?[i] = try self.litBool(key == 1);
        }
        return self.store.addRefs(out orelse refs);
    }

    fn endOf(self: *Builder, end: EndSpec) Allocator.Error!ir.End {
        return switch (end) {
            .open => unreachable, // callers pass the end of a region being closed, never an open one
            .value => |refs| .{ .kind = .value, .target = 0, .refs = try self.decidedRefs(refs) },
            .jump => |j| .{ .kind = .jump, .target = j.join.index(), .refs = try self.store.addRefs(j.args) },
            .return_ => |r| .{ .kind = .return_, .target = 0, .refs = try self.store.addRefs(&.{r}) },
            .branch => |n| .{ .kind = .branch, .target = n.index(), .refs = .empty },
            .continue_ => |refs| .{ .kind = .continue_, .target = 0, .refs = try self.store.addRefs(refs) },
            .break_ => |refs| .{ .kind = .break_, .target = 0, .refs = try self.store.addRefs(refs) },
        };
    }

    /// Close the current region with `end`, restoring the facts outside it.
    ///
    /// A region an exiting switch continued out of closes its last join, and
    /// then each of its exiting switches, innermost first, takes the exit
    /// rules T2 to T5 in the region the switch ends. A region that ends in
    /// `Branch` of an exiting switch takes them for that switch too.
    pub fn close(self: *Builder, end: EndSpec) Allocator.Error!void {
        const top = &self.open.items[self.open.items.len - 1];
        self.store.setEnd(top.region, try self.endOf(end));
        if (end == .branch) try self.links.append(self.gpa, .{ .owner = top.region, .sw = end.branch, .join = RegionId.none });
        while (self.links.items.len > self.open.items[self.open.items.len - 1].link_mark) {
            const link = self.links.pop().?;
            self.open.items[self.open.items.len - 1].region = link.owner;
            try self.finishExit(link);
        }
        const popped = self.open.pop().?;
        self.facts.shrinkRetainingCapacity(popped.fact_mark);
    }

    /// A join for the code after an exiting switch, with parameters of
    /// `params`: the values the switch's continuing arms jump to it with.
    /// It is not open yet; arms name it in `Jump`, and `continueIn` opens it.
    pub fn reserveJoin(self: *Builder, params: []const TyId) Allocator.Error!RegionId {
        const parent = self.current();
        const param_span = try self.store.addTys(params);
        const r = try self.store.appendRegion(.{
            .kind = .join,
            .row = self.row,
            .parent = parent,
            .owner = .none,
            .params = param_span,
            .end = .{ .kind = .open, .target = 0, .refs = .empty },
            .depth = self.store.region(parent).depth + 1,
            .speculatable = true,
        });
        try self.trackRegion(r);
        return r;
    }

    /// An exiting switch on `scrutinee` over closed `arms`: a switch whose
    /// arms end in terminators or in jumps to `joins`, and which delivers no
    /// value. The region it stands in ends in it, through `continueIn` or
    /// through `close(.{ .branch = .. })`.
    pub fn exitingSwitch(self: *Builder, scrutinee: Ref, arms: []const RegionId, joins: []const RegionId, keys: []const u32) Allocator.Error!NodeId {
        const r = try self.switchOn(scrutinee, arms, joins, &.{}, keys);
        std.debug.assert(r.kind == .node and self.store.node(r.nodeId()).op == .switch_);
        return r.nodeId();
    }

    /// End the current region in the exiting switch `sw`, and go on building
    /// in `join`, a join of `sw`, which the region's own end closes (T1).
    pub fn continueIn(self: *Builder, sw: NodeId, join: RegionId) Allocator.Error!void {
        const top = &self.open.items[self.open.items.len - 1];
        self.store.setEnd(top.region, .{ .kind = .branch, .target = sw.index(), .refs = .empty });
        try self.links.append(self.gpa, .{ .owner = top.region, .sw = sw, .join = join });
        top.region = join;
    }

    // The exit rules for one exiting switch, built in the region it ends,
    // which is current. A join that no path jumps to is dropped; one with no
    // nodes of its own is substituted into its jumps (T4); one that one path
    // jumps to is inlined there (T2). A switch every path of which jumps to
    // the join it keeps is a value switch, and the join's code follows it
    // (T5). A switch every arm of which ends in one kind of terminator is a
    // value switch, and the region ends in that terminator over its
    // outputs (T3).
    fn finishExit(self: *Builder, link: Link) Allocator.Error!void {
        // What the rules build here stands for the exiting switch.
        const origins = try self.gpa.dupe(provenance.OriginId, self.store.provenance.of(link.sw));
        defer self.gpa.free(origins);
        const outer = self.origins;
        self.origins = origins;
        defer self.origins = outer;
        var join = link.join;
        if (join != RegionId.none) {
            var jumps: std.ArrayList(RegionId) = .empty;
            defer jumps.deinit(self.gpa);
            for (self.store.regionSlice(self.store.node(link.sw).regions)) |r| {
                if (r != join) try self.collectJumps(r, join, &jumps);
            }
            if (jumps.items.len == 0) {
                try self.dropRegion(link.sw, join);
                join = RegionId.none;
            } else if (self.region_nodes.items[join.index()] == 0 and self.exitRuleOn(.t4)) {
                for (jumps.items) |x| try self.substituteEnd(x, join);
                try self.dropRegion(link.sw, join);
                join = RegionId.none;
                self.exitRuleFired(.t4);
            } else if (jumps.items.len == 1 and self.exitRuleOn(.t2)) {
                try self.inlineJoin(jumps.items[0], join);
                try self.dropRegion(link.sw, join);
                join = RegionId.none;
                self.exitRuleFired(.t2);
            }
        }
        const sw = self.store.node(link.sw);
        const arms = try self.gpa.dupe(RegionId, self.store.regionSlice(sw.regions)[0..sw.payload]);
        defer self.gpa.free(arms);
        const keys = try self.gpa.dupe(u32, self.store.wordSlice(sw.aux));
        defer self.gpa.free(keys);
        const scrutinee = self.store.refSlice(sw.args)[0];
        if (join != RegionId.none) {
            if (self.store.regionSlice(sw.regions).len != arms.len + 1) return;
            for (arms) |a| {
                const e = self.store.region(a).end;
                if (e.kind != .jump or e.target != join.index()) return;
            }
            if (!self.exitRuleOn(.t5)) return;
            // T5: every arm jumps to the join, so the jumps are the values
            // of a value switch, and the join's code runs after it.
            for (arms) |a| self.store.regions.items(.end)[a.index()].kind = .value;
            const params = try self.gpa.dupe(TyId, self.store.tySlice(self.store.region(join).params));
            defer self.gpa.free(params);
            const v = try self.switchOn(scrutinee, arms, &.{}, params, keys);
            const outs = try self.gpa.alloc(Ref, params.len);
            defer self.gpa.free(outs);
            for (outs, 0..) |*o, k| o.* = if (v.kind == .node and params.len > 1) Ref.node(v.nodeId(), @intCast(k)) else v;
            // The exiting switch is dead now, and a join counts only live nodes.
            self.region_nodes.items[link.owner.index()] -= 1;
            try self.param_subst.put(self.gpa, join, outs);
            defer _ = self.param_subst.remove(join);
            const end = try self.copyEnd(join);
            self.store.setEnd(self.current(), end);
            self.exitRuleFired(.t5);
            return;
        }
        // T3: one kind of terminator on every arm.
        const kind = self.store.region(arms[0]).end.kind;
        switch (kind) {
            .return_, .continue_, .break_ => {},
            .open, .value, .jump, .branch => return,
        }
        const width = self.store.region(arms[0]).end.refs.len;
        for (arms) |a| {
            const e = self.store.region(a).end;
            if (e.kind != kind or e.refs.len != width) return;
        }
        if (self.store.regionSlice(sw.regions).len != arms.len) return;
        if (!self.exitRuleOn(.t3)) return;
        const tys = try self.gpa.alloc(TyId, width);
        defer self.gpa.free(tys);
        for (self.store.refSlice(self.store.region(arms[0]).end.refs), tys) |r, *t| t.* = self.store.refTy(self.row, r);
        for (arms) |a| self.store.regions.items(.end)[a.index()].kind = .value;
        const v = try self.switchOn(scrutinee, arms, &.{}, tys, keys);
        const outs = try self.gpa.alloc(Ref, width);
        defer self.gpa.free(outs);
        for (outs, 0..) |*o, k| o.* = if (v.kind == .node and width > 1) Ref.node(v.nodeId(), @intCast(k)) else v;
        self.region_nodes.items[link.owner.index()] -= 1;
        self.store.setEnd(self.current(), .{ .kind = kind, .target = 0, .refs = try self.store.addRefs(outs) });
        self.exitRuleFired(.t3);
    }

    // The regions in `r`'s paths that end in a jump to `join`: `r` itself,
    // or the arms and joins of the exiting switches its paths pass.
    fn collectJumps(self: *Builder, r: RegionId, join: RegionId, out: *std.ArrayList(RegionId)) Allocator.Error!void {
        const e = self.store.region(r).end;
        switch (e.kind) {
            .jump => if (e.target == join.index()) try out.append(self.gpa, r),
            .branch => for (self.store.regionSlice(self.store.node(NodeId.of(e.target)).regions)) |sub| try self.collectJumps(sub, join, out),
            .open, .value, .return_, .continue_, .break_ => {},
        }
    }

    // Remove region `r` from the regions `sw` owns.
    fn dropRegion(self: *Builder, sw: NodeId, r: RegionId) Allocator.Error!void {
        const old = self.store.regionSlice(self.store.node(sw).regions);
        var kept: std.ArrayList(RegionId) = .empty;
        defer kept.deinit(self.gpa);
        for (old) |o| if (o != r) try kept.append(self.gpa, o);
        self.store.nodes.items(.regions)[sw.index()] = try self.store.addRegionIds(kept.items);
    }

    // T4: region `x` jumps to `join`, whose end reads only its parameters and
    // values outside it; `x` ends in that end instead, over the jump's values.
    fn substituteEnd(self: *Builder, x: RegionId, join: RegionId) Allocator.Error!void {
        const jump = self.store.region(x).end;
        const args = try self.gpa.dupe(Ref, self.store.refSlice(jump.refs));
        defer self.gpa.free(args);
        const end = self.store.region(join).end;
        const refs = try self.gpa.dupe(Ref, self.store.refSlice(end.refs));
        defer self.gpa.free(refs);
        for (refs) |*r| {
            if (r.kind == .region_param and r.target == join.index()) r.* = args[r.output];
        }
        self.store.setEnd(x, .{ .kind = end.kind, .target = end.target, .refs = try self.store.addRefs(refs) });
    }

    // T2: region `x` is the one path that jumps to `join`; `x` ends in a copy
    // of the join, built in `x` under `x`'s facts, with the join's
    // parameters standing for the jump's values.
    fn inlineJoin(self: *Builder, x: RegionId, join: RegionId) Allocator.Error!void {
        const args = try self.gpa.dupe(Ref, self.store.refSlice(self.store.region(x).end.refs));
        defer self.gpa.free(args);
        try self.enter(x);
        try self.param_subst.put(self.gpa, join, args);
        defer _ = self.param_subst.remove(join);
        const end = try self.copyEnd(join);
        self.leave(end);
    }

    // Build in the closed region `x`, nested in the current region along
    // arms and joins, under the facts of the arms on the way.
    fn enter(self: *Builder, x: RegionId) Allocator.Error!void {
        const here = self.current();
        const mark = self.facts.items.len;
        var path: std.ArrayList(RegionId) = .empty;
        defer path.deinit(self.gpa);
        var cur = x;
        while (cur != here) : (cur = self.store.region(cur).parent) try path.append(self.gpa, cur);
        var i = path.items.len;
        while (i > 0) {
            i -= 1;
            const r = self.store.region(path.items[i]);
            switch (r.kind) {
                .arm => try self.pushArmFact(r.owner, path.items[i]),
                .join => {},
                .row_body, .operand, .loop_body, .lambda_body => unreachable, // the path runs along arms and joins only, as enter's contract states
            }
        }
        try self.pushOpen(x, mark);
    }

    fn leave(self: *Builder, end: ir.End) void {
        const top = self.open.pop().?;
        std.debug.assert(self.links.items.len == top.link_mark);
        self.store.setEnd(top.region, end);
        self.facts.shrinkRetainingCapacity(top.fact_mark);
    }

    // The fact arm `arm` of switch `sw` stands under.
    fn pushArmFact(self: *Builder, sw: NodeId, arm: RegionId) Allocator.Error!void {
        const nd = self.store.node(sw);
        const scrutinee = self.store.refSlice(nd.args)[0];
        const k: u32 = @intCast(std.mem.findScalar(RegionId, self.store.regionSlice(nd.regions), arm).?);
        const keys = self.store.wordSlice(nd.aux);
        if (keys.len == 0) return self.facts.append(self.gpa, .{ .ref = scrutinee, .key = self.armKey(scrutinee, k), .region = arm });
        try self.facts.append(self.gpa, if (k < keys.len)
            .{ .ref = scrutinee, .key = k, .region = arm, .lit = LitId.of(keys[k]) }
        else
            .{ .ref = scrutinee, .key = k, .region = arm, .excluded = nd.aux });
    }

    // A copy of region `r`'s end built in the current region, copying what
    // it reads that is not visible here.
    fn copyEnd(self: *Builder, r: RegionId) Allocator.Error!ir.End {
        const end = self.store.region(r).end;
        const old_refs = try self.gpa.dupe(Ref, self.store.refSlice(end.refs));
        defer self.gpa.free(old_refs);
        const refs = try self.gpa.alloc(Ref, old_refs.len);
        defer self.gpa.free(refs);
        for (old_refs, refs) |a, *o| o.* = try self.available(a);
        return switch (end.kind) {
            .open => unreachable, // copyEnd copies closed regions, whose end is never open
            .branch => .{ .kind = .branch, .target = (try self.available(Ref.of(NodeId.of(end.target)))).nodeId().index(), .refs = .empty },
            .jump => .{ .kind = .jump, .target = self.joinCopy(RegionId.of(end.target)).index(), .refs = try self.store.addRefs(refs) },
            .value, .return_, .continue_, .break_ => .{ .kind = end.kind, .target = 0, .refs = try self.store.addRefs(refs) },
        };
    }

    // The fact key of arm `k` of a switch on `scrutinee` that has no literal
    // keys: the arm number for a `Bool`, and the index of the name of
    // member `k` for a tag union.
    fn armKey(self: *const Builder, scrutinee: Ref, k: u32) u32 {
        return switch (self.types.get(self.store.refTy(self.row, scrutinee))) {
            .tag_union => |span| self.types.memberSlice(span)[k].name.index(),
            .bool_, .str, .int, .float, .dec, .record, .tuple, .list, .nominal, .func, .opaque_, .recursive => k,
        };
    }

    // The arm of a switch on `scrutinee` that the fact key `key` selects, when
    // the scrutinee's type has such an arm.
    fn armOfKey(self: *const Builder, scrutinee: Ref, key: u32) ?u32 {
        const ty = self.store.refTy(self.row, scrutinee);
        return switch (self.types.get(ty)) {
            .tag_union => self.types.memberIndex(ty, NameId.of(key)),
            .bool_ => if (key < 2) key else null,
            .str, .int, .float, .dec, .record, .tuple, .list, .nominal, .func, .opaque_, .recursive => null,
        };
    }

    /// The arm key a dominating test established for `ref`, if any: 0 or 1
    /// for a `Bool`, the index of the tag's name for a tag union (`Fact`).
    /// An earlier `And` or `Or` operand `Bool.not(ref)` decided `ref` the
    /// other way (N13d), so `!c and c` is `False`, as `if c False else c`
    /// is. An arm of a switch on `Bool.not(ref)` gives no such fact: N13i
    /// makes that switch a switch on `ref`, and N11n reads the leading test
    /// of a loop through `Bool.not` itself. A test fact on `t` also decides
    /// the form N13t gives the negation of `t` the other way (`dualOf`), so a
    /// fact on `b < a` decides `a <= b`, and a fact on `p and q` decides
    /// `!p or !q`.
    pub fn knownKey(self: *const Builder, ref: Ref) Allocator.Error!?u32 {
        var i = self.facts.items.len;
        while (i > 0) {
            i -= 1;
            const f = self.facts.items[i];
            if (!f.isTest()) continue;
            if (f.ref == ref) return f.key;
            if (self.algorithmOn(.negated_operand) and
                self.store.region(f.region).kind == .operand and
                self.negated(f.ref) == ref) return 1 - f.key;
            if (try self.dualOf(f.ref, ref)) return 1 - f.key;
        }
        return null;
    }

    // Whether `ref` is the negation of the fact's ref `t` in the form N13t
    // gives it: the flipped integer comparison, the dual connective, or the
    // `Bool` switch with every arm negated (`isNegation`). The `Bool.not`
    // forms are not read here: `decidedNot` folds `Bool.not(t)`, and the
    // rule above reads a fact on `Bool.not(x)`.
    fn dualOf(self: *const Builder, t: Ref, ref: Ref) Allocator.Error!bool {
        if (!self.algorithmOn(.fact_polarity)) return false;
        if (t.output != 0 or ref.output != 0) return false;
        const tn = self.nodeOf(t) orelse return false;
        const rn = self.nodeOf(ref) orelse return false;
        const candidate = switch (tn.op) {
            .and_ => rn.op == .or_,
            .or_ => rn.op == .and_,
            .switch_ => rn.op == .switch_,
            .prim => rn.op == .prim and self.negated(t) == null and self.negated(ref) == null,
            .lit, .crash, .derived, .record, .tuple, .list, .tag, .wrap, .closure, .field, .index, .payload, .elem, .opt_field, .unwrap, .call, .for_range, .for_list, .loop, .lambda, .apply => false,
        };
        if (!candidate) return false;
        var cmp: equal.Comparison = .{ .gpa = self.gpa, .store = self.store };
        defer cmp.deinit();
        return self.isNegation(&cmp, ref, t);
    }

    // The operand of `ref` when `ref` is `Bool.not` of it.
    fn negated(self: *const Builder, ref: Ref) ?Ref {
        const n = self.nodeOf(ref) orelse return null;
        if (n.op != .prim) return null;
        const p = prims.lookup(ir.PrimId.of(n.payload)) orelse return null;
        if (p.owner != .bool_ or p.method != .not) return null;
        return self.store.refSlice(n.args)[0];
    }

    /// Whether a dominating arm decided that `ref` is the literal `lit`: true
    /// where an arm keyed `lit` holds, false where an arm keyed on another
    /// literal holds or a default arm excludes `lit`, and null where no arm
    /// decided it.
    pub fn litFact(self: *const Builder, ref: Ref, lit: LitId) ?bool {
        var i = self.facts.items.len;
        while (i > 0) {
            i -= 1;
            const f = self.facts.items[i];
            if (f.ref != ref or !f.isTest()) continue;
            if (f.lit) |l| return l == lit;
            if (std.mem.findScalar(u32, self.store.wordSlice(f.excluded), lit.index()) != null) return false;
        }
        return null;
    }

    /// An integer literal of the integer type `ty`.
    pub fn litInt(self: *Builder, ty: TyId, value: i128) Allocator.Error!Ref {
        return self.litRef(ty, .{ .int = @bitCast(value) });
    }

    /// A `Bool` literal.
    pub fn litBool(self: *Builder, value: bool) Allocator.Error!Ref {
        return self.litRef(try self.types.boolTy(), .{ .bool_ = value });
    }

    /// A float literal of the float type `ty`, given by its bits.
    pub fn litFloatBits(self: *Builder, ty: TyId, bits: u64) Allocator.Error!Ref {
        return self.litRef(ty, .{ .float = bits });
    }

    /// A `Str` literal.
    pub fn litStr(self: *Builder, text: []const u8) Allocator.Error!Ref {
        const span = try self.store.addBytes(text);
        return self.litRef(try self.types.strTy(), .{ .str = span });
    }

    fn litRef(self: *Builder, ty: TyId, value: ir.LitValue) Allocator.Error!Ref {
        const id = try self.internLit(ty, value);
        return self.make(.{ .op = .lit, .payload = id.index(), .tys = &.{ty} });
    }

    /// Intern a literal value of type `ty`.
    pub fn internLit(self: *Builder, ty: TyId, value: ir.LitValue) Allocator.Error!LitId {
        const key: LitKey = switch (value) {
            .int => |b| .{ .ty = ty, .tag = 0, .bits = b, .str = .empty },
            .float => |b| .{ .ty = ty, .tag = 1, .bits = b, .str = .empty },
            .bool_ => |b| .{ .ty = ty, .tag = 2, .bits = @intFromBool(b), .str = .empty },
            .str => |s| .{ .ty = ty, .tag = 3, .bits = 0, .str = s },
            .dec => |b| .{ .ty = ty, .tag = 4, .bits = b, .str = .empty },
            .bytes => |s| .{ .ty = ty, .tag = 5, .bits = 0, .str = s },
            // The bytes are the digits; the bits are the count after the
            // point, the length before it and the sign.
            .numeral => |n| .{
                .ty = ty,
                .tag = 6,
                .bits = @as(u128, n.after_count) | (@as(u128, n.before_len) << 64) | (@as(u128, @intFromBool(n.negative)) << 96),
                .str = n.digits,
            },
        };
        const gop = try self.lits.getOrPutContext(self.gpa, key, .{ .store = self.store });
        if (gop.found_existing) return gop.value_ptr.*;
        const id = LitId.of(@intCast(self.store.lits.items.len));
        try self.store.lits.append(self.gpa, .{ .ty = ty, .value = value });
        gop.value_ptr.* = id;
        return id;
    }

    /// `Prim(id, args)` with the result type the builtin gives.
    pub fn prim(self: *Builder, id: ir.PrimId, args: []const Ref) Allocator.Error!Ref {
        return self.make(.{ .op = .prim, .payload = id.index(), .args = args, .tys = &.{try self.primResultTy(id, args)} });
    }

    /// `owner.method(args)`, with the result type the builtin gives.
    pub fn call(self: *Builder, owner: prims.Owner, method: prims.Method, args: []const Ref) Allocator.Error!Ref {
        return self.prim(prims.find(owner, method).?, args);
    }

    /// `Record` of `ty` with its fields in the type's order.
    pub fn record(self: *Builder, ty: TyId, fields: []const Ref) Allocator.Error!Ref {
        return self.make(.{ .op = .record, .args = fields, .tys = &.{ty} });
    }

    /// `Record` of `ty` that sets only the members at `set`, which are
    /// optional or all of them, in the type's order; `fields` are their
    /// values in that order. A record that sets every member is the dense
    /// form `record` builds, so one value has one form (`ir.RecordForm`).
    pub fn recordSetting(self: *Builder, ty: TyId, set: []const u32, fields: []const Ref) Allocator.Error!Ref {
        std.debug.assert(set.len == fields.len);
        const members = self.types.memberSlice(self.types.get(ty).record);
        if (set.len == members.len) return self.record(ty, fields);
        return self.make(.{ .op = .record, .args = fields, .tys = &.{ty}, .aux = set });
    }

    /// Where the value of member `k` of the record type of the `record` node
    /// `nd` sits among the node's arguments, or null when the node leaves the
    /// member unset.
    pub fn recordArgAt(self: *const Builder, nd: ir.Node, k: u32) ?u32 {
        const members = self.types.memberSlice(self.types.get(self.store.tySlice(nd.tys)[0]).record);
        if (nd.args.len == members.len) return k;
        for (self.store.wordSlice(nd.aux), 0..) |set, at| {
            if (set == k) return @intCast(at);
        }
        return null;
    }

    /// `Tuple` of `ty`.
    pub fn tuple(self: *Builder, ty: TyId, elems: []const Ref) Allocator.Error!Ref {
        return self.make(.{ .op = .tuple, .args = elems, .tys = &.{ty} });
    }

    /// The tag `name` of the union `ty`, over `components`. The node holds the
    /// name, not a position, so it is the same node at every union that has the tag.
    pub fn tag(self: *Builder, ty: TyId, name: NameId, components: []const Ref) Allocator.Error!Ref {
        if (std.debug.runtime_safety and self.types.memberIndex(ty, name) == null)
            @import("base").invariant("reify builder: the union has no tag {s}", .{self.types.nameText(name)});
        return self.make(.{ .op = .tag, .payload = name.index(), .args = components, .tys = &.{ty} });
    }

    /// `Field(x, index)`, `index` in the record type's order.
    pub fn field(self: *Builder, x: Ref, field_index: u32) Allocator.Error!Ref {
        const rec = self.store.refTy(self.row, x);
        const members = self.types.memberSlice(self.types.get(rec).record);
        const fty = self.types.tySlice(members[field_index].tys)[0];
        return self.make(.{ .op = .field, .payload = field_index, .args = &.{x}, .tys = &.{fty} });
    }

    /// `Index(x, k)` of a tuple.
    pub fn index(self: *Builder, x: Ref, k: u32) Allocator.Error!Ref {
        const tup = self.store.refTy(self.row, x);
        const ety = self.types.tySlice(self.types.get(tup).tuple)[k];
        return self.make(.{ .op = .index, .payload = k, .args = &.{x}, .tys = &.{ety} });
    }

    /// `Payload(x, name, k)`: payload `k` of the tag `name` of a union value.
    pub fn payload(self: *Builder, x: Ref, name: NameId, k: u32) Allocator.Error!Ref {
        const un = self.store.refTy(self.row, x);
        const members = self.types.memberSlice(self.types.get(un).tag_union);
        const at = self.types.memberIndex(un, name).?;
        const pty = self.types.tySlice(members[at].tys)[k];
        return self.make(.{ .op = .payload, .payload = name.index(), .args = &.{x}, .tys = &.{pty}, .aux = &.{k} });
    }

    /// `Wrap(x)` into the nominal `ty`.
    pub fn wrap(self: *Builder, ty: TyId, x: Ref) Allocator.Error!Ref {
        return self.make(.{ .op = .wrap, .args = &.{x}, .tys = &.{ty} });
    }

    /// `Unwrap(x)` of a nominal to its backing type, unfolded (`Types.unfold`).
    pub fn unwrap(self: *Builder, x: Ref) Allocator.Error!Ref {
        const backing = try self.types.unfold(self.store.refTy(self.row, x));
        return self.make(.{ .op = .unwrap, .args = &.{x}, .tys = &.{backing} });
    }

    /// `Crash` of type `ty`, with its message.
    pub fn crash(self: *Builder, ty: TyId, message: Ref) Allocator.Error!Ref {
        return self.make(.{ .op = .crash, .payload = @backingInt(ir.CrashKind.written), .args = &.{message}, .tys = &.{ty} });
    }

    /// The crash of a literal that its conversion rejected, a `Crash` the
    /// compiler wrote rather than the author (`ir.CrashKind`).
    pub fn rejectedLiteral(self: *Builder, ty: TyId, message: Ref) Allocator.Error!Ref {
        return self.make(.{ .op = .crash, .payload = @backingInt(ir.CrashKind.rejected_literal), .args = &.{message}, .tys = &.{ty} });
    }

    /// The builtin `owner.method`: the table's entry when it holds one, and
    /// otherwise one this store names. `owner` and `method` are what the
    /// builtin's export name spells. The caller knows from the definition's
    /// module that it is a builtin: a package can declare a type with a
    /// builtin's name (`Bool` with a `not`), and that function is a
    /// `declaredPrim`, never a `namedPrim`.
    pub fn namedPrim(self: *Builder, owner: []const u8, method: []const u8) Allocator.Error!ir.PrimId {
        return self.namedPrimWithRole(owner, method, .none);
    }

    /// The function of a package at `definition` (N8h), named `owner.method`
    /// for the translator. The definition is the key, so two functions that
    /// two packages give one name are two primitives, and one function is
    /// one primitive however a body reaches it (F2). The builtin table is
    /// never read here: a package function whose names spell a builtin's
    /// gets none of its laws (F3). `intrinsic` says the definition is an
    /// intrinsic, which only a refusal's report reads (`ir.NamedPrim`).
    pub fn declaredPrim(self: *Builder, definition: ir.Definition, owner: []const u8, method: []const u8, intrinsic: bool) Allocator.Error!ir.PrimId {
        const gop = try self.declared_prims.getOrPut(self.gpa, definition);
        if (gop.found_existing) {
            std.debug.assert(self.store.primName(gop.value_ptr.*).intrinsic == intrinsic);
            return gop.value_ptr.*;
        }
        errdefer _ = self.declared_prims.remove(definition);
        const id = ir.PrimId.of(@intCast(prims.table.len + self.store.named_prims.items.len));
        try self.store.named_prims.append(self.gpa, .{
            .owner = try self.store.addBytes(owner),
            .method = try self.store.addBytes(method),
            .origin = .{ .declared = definition },
            .intrinsic = intrinsic,
        });
        gop.value_ptr.* = id;
        return id;
    }

    /// `namedPrim`, for a builtin iterator procedure the checker gave a role
    /// (N11k). The role is part of the primitive's identity: two primitives
    /// with one owner and method and different roles are two primitives.
    pub fn namedPrimWithRole(self: *Builder, owner: []const u8, method: []const u8, role: ir.IteratorRole) Allocator.Error!ir.PrimId {
        if (role == .none) if (prims.findNamed(owner, method)) |id| return id;
        const key = try std.fmt.allocPrint(self.gpa, "{s}\x00{s}\x00{d}", .{ owner, method, @backingInt(role) });
        const gop = try self.named_prims.getOrPut(self.gpa, key);
        if (gop.found_existing) {
            self.gpa.free(key);
            return gop.value_ptr.*;
        }
        const id = ir.PrimId.of(@intCast(prims.table.len + self.store.named_prims.items.len));
        try self.store.named_prims.append(self.gpa, .{ .owner = try self.store.addBytes(owner), .method = try self.store.addBytes(method), .role = role });
        gop.value_ptr.* = id;
        return id;
    }

    /// `Prim(id, args)` of the type `ty` the checker solved for the call.
    pub fn primOf(self: *Builder, id: ir.PrimId, args: []const Ref, ty: TyId) Allocator.Error!Ref {
        return self.make(.{ .op = .prim, .payload = id.index(), .args = args, .tys = &.{ty} });
    }

    /// `primOf`, for a call of a constrained primitive: `evidence` is the
    /// method the checker chose for each `where` requirement of its scheme,
    /// encoded as `ir.EvidenceWords` reads it, or empty where it has none
    /// (D7). The evidence is part of the node, so two calls that chose two
    /// methods are two nodes.
    pub fn primWith(self: *Builder, id: ir.PrimId, args: []const Ref, ty: TyId, evidence: []const u32) Allocator.Error!Ref {
        return self.make(.{ .op = .prim, .payload = id.index(), .args = args, .tys = &.{ty}, .aux = evidence });
    }

    /// `Closure(row, captures)` of the function type `ty`. A closure that
    /// captures nothing, of a row that only calls another row with its own
    /// parameters in order, is a closure of that row (N8c), and so on to the
    /// end of such a chain, so a rebuild finds nothing more to do. A chain
    /// that comes back to a row it passed is a cycle of rows that only call
    /// each other, and stays where it is.
    pub fn closure(self: *Builder, row: RowId, captures: []const Ref, ty: TyId) Allocator.Error!Ref {
        if (captures.len == 0 and self.rulesActive()) {
            var target = row;
            var steps: usize = 0;
            while (self.etaTarget(target)) |next| {
                if (next == row or steps == self.store.rows.items.len) break;
                target = next;
                steps += 1;
            }
            if (target != row) {
                self.algorithmStep();
                return self.make(.{ .op = .closure, .payload = target.index(), .tys = &.{ty} });
            }
        }
        return self.make(.{ .op = .closure, .payload = row.index(), .args = captures, .tys = &.{ty} });
    }

    // The row that `row` only calls, with `row`'s parameters in order, when
    // `row` has ended and its body is that call.
    fn etaTarget(self: *const Builder, row: RowId) ?RowId {
        const info = self.store.row(row);
        const end = self.store.region(info.body).end;
        if (end.kind != .value or end.refs.len != 1) return null;
        const ref = self.store.refSlice(end.refs)[0];
        if (ref.kind != .node) return null;
        const nd = self.store.node(ref.nodeId());
        if (nd.op != .call or nd.region != info.body) return null;
        const args = self.store.refSlice(nd.args);
        if (args.len != info.params.len) return null;
        for (args, 0..) |a, k| if (a != Ref.rowParam(@intCast(k))) return null;
        return RowId.of(nd.payload);
    }

    /// `Derived(method, subject)` over `args`, of type `ty`.
    pub fn derived(self: *Builder, method: []const u8, subject: TyId, args: []const Ref, ty: TyId) Allocator.Error!Ref {
        const name = try self.types.name(method);
        return self.make(.{ .op = .derived, .payload = name.index(), .args = args, .tys = &.{ty}, .aux = &.{subject.index()} });
    }

    /// `OptField(x, index)`: the optional field `index` of a record, as the
    /// `Try` of type `ty` that holds it.
    pub fn optField(self: *Builder, x: Ref, field_index: u32, ty: TyId) Allocator.Error!Ref {
        return self.make(.{ .op = .opt_field, .payload = field_index, .args = &.{x}, .tys = &.{ty} });
    }

    /// `Elem(list, index)` of the element type `ty`, under a bound that a
    /// dominating test proved.
    pub fn elem(self: *Builder, list: Ref, at: Ref, ty: TyId) Allocator.Error!Ref {
        return self.make(.{ .op = .elem, .args = &.{ list, at }, .tys = &.{ty} });
    }

    /// A `Dec` literal, by the bits of its `i128` representation.
    pub fn litDec(self: *Builder, bits: i128) Allocator.Error!Ref {
        return self.litRef(try self.types.decTy(), .{ .dec = @bitCast(bits) });
    }

    /// An embedded file's contents, a literal of the `List(U8)` type `ty`.
    pub fn litBytes(self: *Builder, ty: TyId, contents: []const u8) Allocator.Error!Ref {
        const span = try self.store.addBytes(contents);
        return self.litRef(ty, .{ .bytes = span });
    }

    /// A `Num.Numeral` literal of the type `ty`: the sign and the base-256
    /// digits a numeric literal spells, and the count of decimal digits
    /// after its point.
    pub fn litNumeral(self: *Builder, ty: TyId, negative: bool, before: []const u8, after: []const u8, after_count: u64) Allocator.Error!Ref {
        const span = try self.store.addBytes(before);
        _ = try self.store.addBytes(after);
        return self.litRef(ty, .{ .numeral = .{
            .digits = .{ .start = span.start, .len = @intCast(before.len + after.len) },
            .before_len = @intCast(before.len),
            .after_count = after_count,
            .negative = negative,
        } });
    }

    /// `Call(row, args)`.
    pub fn callRow(self: *Builder, row: RowId, args: []const Ref) Allocator.Error!Ref {
        return self.callRowAt(row, args, self.store.row(row).result);
    }

    /// `Call(row, args)` of the type `ty`: the row's result type, or a wider
    /// one where the call is read at a wider union (design.md "Row Coercion
    /// Primitive"). The verifier checks that the result widens to `ty`.
    pub fn callRowAt(self: *Builder, row: RowId, args: []const Ref, ty: TyId) Allocator.Error!Ref {
        return self.make(.{ .op = .call, .payload = row.index(), .args = args, .tys = &.{ty} });
    }

    /// A switch on `scrutinee` with closed `arms` and `joins`, delivering
    /// `outputs`. A rule can replace it by a value that is not a switch, so
    /// the result is a reference: output `k` of a switch is `Ref.node(n, k)`
    /// where `n` is the result's node.
    pub fn switchOn(self: *Builder, scrutinee: Ref, arms: []const RegionId, joins: []const RegionId, outputs: []const TyId, keys: []const u32) Allocator.Error!Ref {
        const regions = try self.gpa.alloc(RegionId, arms.len + joins.len);
        defer self.gpa.free(regions);
        @memcpy(regions[0..arms.len], arms);
        @memcpy(regions[arms.len..], joins);
        return self.make(.{ .op = .switch_, .payload = @intCast(arms.len), .args = &.{scrutinee}, .tys = outputs, .regions = regions, .aux = keys });
    }

    /// A switch on the tag union `scrutinee` with one closed arm per tag in
    /// `names`, in `arms`, and closed `joins`, delivering `outputs`. The
    /// scrutinee's own type fixes the switch: it gets one arm per member of
    /// that type, in name order, found by name. A given arm for a tag the
    /// type does not have is dead, because the value cannot hold that tag, and
    /// is dropped. A member with no given arm is a compiler bug.
    pub fn tagSwitchOn(self: *Builder, scrutinee: Ref, names: []const NameId, arms: []const RegionId, joins: []const RegionId, outputs: []const TyId) Allocator.Error!Ref {
        const kept = try self.liveTagArms(scrutinee, names, arms);
        defer self.gpa.free(kept);
        return self.switchOn(scrutinee, kept, joins, outputs, &.{});
    }

    /// `tagSwitchOn` for an exiting switch: no outputs, and arms that end in
    /// terminators or in jumps to `joins`.
    pub fn exitingTagSwitch(self: *Builder, scrutinee: Ref, names: []const NameId, arms: []const RegionId, joins: []const RegionId) Allocator.Error!NodeId {
        const kept = try self.liveTagArms(scrutinee, names, arms);
        defer self.gpa.free(kept);
        return self.exitingSwitch(scrutinee, kept, joins, &.{});
    }

    /// Whether the type of `scrutinee` has the tag `name`: whether an arm for
    /// it is live. A caller that knows the answer can skip building a dead arm.
    pub fn tagLive(self: *const Builder, scrutinee: Ref, name: NameId) bool {
        return self.types.memberIndex(self.store.refTy(self.row, scrutinee), name) != null;
    }

    /// The arms of `arms`, which are for the tags `names`, that `scrutinee`'s
    /// type has, one per member in the type's order. The caller frees the result.
    pub fn liveTagArms(self: *Builder, scrutinee: Ref, names: []const NameId, arms: []const RegionId) Allocator.Error![]RegionId {
        std.debug.assert(names.len == arms.len);
        const ty = self.store.refTy(self.row, scrutinee);
        const members = self.types.memberSlice(self.types.get(ty).tag_union);
        const kept = try self.gpa.alloc(RegionId, members.len);
        errdefer self.gpa.free(kept);
        for (members, kept) |m, *arm| {
            const at = std.mem.findScalar(NameId, names, m.name) orelse
                @import("base").invariant("reify builder: a switch has no arm for the tag {s}", .{self.types.nameText(m.name)});
            arm.* = arms[at];
        }
        return kept;
    }

    /// `And(first, operands...)`, each later operand a closed region.
    pub fn andOf(self: *Builder, first: Ref, operands: []const RegionId) Allocator.Error!Ref {
        return self.make(.{ .op = .and_, .args = &.{first}, .tys = &.{try self.types.boolTy()}, .regions = operands });
    }

    /// `Or(first, operands...)`.
    pub fn orOf(self: *Builder, first: Ref, operands: []const RegionId) Allocator.Error!Ref {
        return self.make(.{ .op = .or_, .args = &.{first}, .tys = &.{try self.types.boolTy()}, .regions = operands });
    }

    /// `List` of the list type `ty`, over its items.
    pub fn listOf(self: *Builder, ty: TyId, items: []const Ref) Allocator.Error!Ref {
        return self.make(.{ .op = .list, .args = items, .tys = &.{ty} });
    }

    /// A `ForRange` over `start` and `end` and then the initial slots in
    /// `args`, with `body` closed, one output per slot.
    pub fn forRange(self: *Builder, inclusive: bool, args: []const Ref, body: RegionId, outputs: []const TyId) Allocator.Error!Ref {
        return self.make(.{ .op = .for_range, .payload = @intFromBool(inclusive), .args = args, .tys = outputs, .regions = &.{body} });
    }

    /// A loop node of `op` over `args` (bounds or list, then initial slots).
    pub fn loopOf(self: *Builder, op: Op, args: []const Ref, body: RegionId, outputs: []const TyId) Allocator.Error!Ref {
        std.debug.assert(op.isLoop());
        return self.make(.{ .op = op, .args = args, .tys = outputs, .regions = &.{body} });
    }

    /// The input slot of the run-time name the walk numbered `leaf` (N18a).
    pub fn input(self: *Builder, ty: TyId, leaf: u32) Allocator.Error!Ref {
        return Ref.input(try self.store.slot(ty, .{ .leaf = leaf }));
    }

    /// The value a read of slot `s` is (N18e): `Input(s)`, or, where `s` is
    /// a projection of a slot the root reads whole, the projections that
    /// lead from the outermost such slot to `s`.
    pub fn slotRead(self: *Builder, s: ir.SlotId) Allocator.Error!Ref {
        const top = self.store.wholeAncestor(s) orelse return Ref.input(s);
        const value = try self.projectSlot(top, s);
        std.debug.assert(self.store.refTy(self.row, value) == self.store.slots.items[s.index()].ty);
        return value;
    }

    // The projections from slot `top`, which slot `s` is a projection of, to `s`.
    fn projectSlot(self: *Builder, top: ir.SlotId, s: ir.SlotId) Allocator.Error!Ref {
        if (s == top) return Ref.input(top);
        return switch (self.store.slots.items[s.index()].source) {
            .leaf => unreachable, // `top` is a slot that `s` is a projection of
            .field => |f| self.field(try self.projectSlot(top, f.of), f.k),
            .index => |f| self.index(try self.projectSlot(top, f.of), f.k),
            .unwrap => |of| self.unwrap(try self.projectSlot(top, of)),
        };
    }

    /// Build a node: apply the first rule that matches, or hash-cons it.
    pub fn make(self: *Builder, spec: NodeSpec) Allocator.Error!Ref {
        // N18b: a projection of a slot is a slot. This is the form of the
        // value, not a rewrite, so it holds with the rules off too. A
        // projection of a slot the root reads whole is a node (N18e).
        if (spec.args.len == 1 and spec.args[0].kind == .input and !self.store.slots.items[spec.args[0].target].whole) {
            const of = spec.args[0].slotId();
            const source: ?ir.Slot.Source = switch (spec.op) {
                .field => .{ .field = .{ .of = of, .k = spec.payload } },
                .index => .{ .index = .{ .of = of, .k = spec.payload } },
                .unwrap => .{ .unwrap = of },
                .lit, .crash, .derived, .record, .tuple, .list, .tag, .wrap, .closure, .payload, .elem, .opt_field, .prim, .call, .and_, .or_, .switch_, .for_range, .for_list, .loop, .lambda, .apply => null,
            };
            if (source) |projected| return Ref.input(try self.store.slot(spec.tys[0], projected));
        }
        if (std.debug.runtime_safety and spec.op == .switch_ and spec.aux.len == 0) {
            // A tag switch has one arm per member of its scrutinee's own type.
            if (self.types.armCount(self.store.refTy(self.row, spec.args[0]))) |count| {
                if (count != spec.payload) @import("base").invariant("reify builder: a switch has {d} arms for a scrutinee of {d} members", .{ spec.payload, count });
            }
        }
        if (self.rulesActive() and spec.op == .switch_) {
            if (spec.aux.len > 0) {
                if (self.laws != null) if (try laws_mod.lenSwitchToEmpty(self, spec)) |r| return r;
                return self.litSwitch(spec);
            }
            if (try self.decidedSwitch(spec)) |r| return r;
        }
        if (self.rulesActive() and (spec.op == .and_ or spec.op == .or_)) {
            if (try self.decidedOperands(spec)) |r| return r;
        }
        if (self.rulesActive() and spec.op == .prim) {
            if (try self.parityChain(spec)) |r| return r;
            if (try self.decidedNot(spec)) |r| return r;
            if (try self.knownOkOr(spec)) |r| return r;
            // N13m inside a loop over the list before N17, so the element
            // of a `ForList` over a known list is its element parameter.
            if (try self.boundedGet(spec)) |r| return r;
            if (try lists_mod.prim(self, spec)) |r| return r;
            if (self.laws != null) if (try laws_mod.prim(self, spec)) |r| return r;
            if (try self.rangeCompare(spec)) |r| return r;
            if (try self.paramOrder(spec)) |r| return r;
        }
        if (self.rulesActive() and spec.op == .elem) {
            if (self.loopElement(spec)) |r| return r;
        }
        if (self.rulesActive() and spec.op == .call) {
            if (try self.forwardedCall(spec)) |r| return r;
            if (try self.specializedCall(spec)) |r| return r;
            if (try self.scalarizedCall(spec)) |r| return r;
        }
        if (self.rulesActive() and spec.op == .apply) {
            if (try self.appliedClosure(spec)) |r| return r;
        }
        return self.makeByTable(spec);
    }

    // N8c over calls: a call of a finalized row that is not recursive and
    // whose body only calls another row over its own parameters is that
    // call, over the arguments those parameters stand for. So a call
    // through the row that gives a closure its calling convention (N8f)
    // meets the direct call, and dropped arguments go with the row.
    fn forwardedCall(self: *Builder, spec: NodeSpec) Allocator.Error!?Ref {
        const n = self.store.forwardingCall(RowId.of(spec.payload)) orelse return null;
        const inner = self.store.node(n);
        const inner_args = self.store.refSlice(inner.args);
        const args = try self.gpa.alloc(Ref, inner_args.len);
        defer self.gpa.free(args);
        for (inner_args, args) |a, *o| o.* = spec.args[a.output];
        self.algorithmStep();
        return try self.callRowAt(RowId.of(inner.payload), args, spec.tys[0]);
    }

    /// `Apply(f, args)` of the type `ty`: a call through the function value `f`.
    pub fn apply(self: *Builder, f: Ref, args: []const Ref, ty: TyId) Allocator.Error!Ref {
        const all = try self.gpa.alloc(Ref, args.len + 1);
        defer self.gpa.free(all);
        all[0] = f;
        @memcpy(all[1..], args);
        return self.make(.{ .op = .apply, .args = all, .tys = &.{ty} });
    }

    /// The row and captures of `ref` where it is a `Closure` node, and null
    /// for any other value. The captures stay valid until the next node is
    /// built.
    pub fn knownClosure(self: *const Builder, ref: Ref) ?struct { row: RowId, captures: []const Ref } {
        const n = self.nodeOf(ref) orelse return null;
        if (n.op != .closure) return null;
        return .{ .row = RowId.of(n.payload), .captures = self.store.refSlice(n.args) };
    }

    // N8i: `Apply(Closure(r, captures), args)` is `Call(r, captures ++ args)`,
    // and `Apply` of a switch output that every arm gives as a known
    // `Closure` is a switch whose every arm applies its own closure. The
    // second runs the call in exactly the cases it ran after the switch: the
    // switch stands in the region the `Apply` is built in, it has no joins,
    // and the arguments are built before it.
    fn appliedClosure(self: *Builder, spec: NodeSpec) Allocator.Error!?Ref {
        const f = spec.args[0];
        const rest = spec.args[1..];
        const n = self.nodeOf(f) orelse return null;
        if (n.op == .closure) {
            const captures = self.store.refSlice(n.args);
            const args = try self.gpa.alloc(Ref, captures.len + rest.len);
            defer self.gpa.free(args);
            @memcpy(args[0..captures.len], captures);
            @memcpy(args[captures.len..], rest);
            self.algorithmStep();
            return try self.callRowAt(RowId.of(n.payload), args, spec.tys[0]);
        }
        if (n.op != .switch_ or n.tys.len == 0 or n.regions.len != n.payload) return null;
        if (n.region != self.current()) return null;
        for (rest) |a| if (a.kind == .node and a.target >= f.target) return null;
        const arms = try self.gpa.dupe(RegionId, self.store.regionSlice(n.regions));
        defer self.gpa.free(arms);
        for (arms) |arm| {
            const end = self.store.region(arm).end;
            if (end.kind != .value) return null;
            const v = self.nodeOf(self.store.refSlice(end.refs)[f.output]) orelse return null;
            if (v.op != .closure) return null;
        }
        const scrutinee = self.store.refSlice(n.args)[0];
        const keys = try self.gpa.dupe(u32, self.store.wordSlice(n.aux));
        defer self.gpa.free(keys);
        const new_arms = try self.gpa.alloc(RegionId, arms.len);
        defer self.gpa.free(new_arms);
        for (arms, new_arms, 0..) |arm, *new, i| {
            new.* = try self.openArmAt(scrutinee, keys, @intCast(i));
            const clo = try self.available(self.store.refSlice(self.store.region(arm).end.refs)[f.output]);
            const v = try self.apply(clo, rest, spec.tys[0]);
            try self.close(.{ .value = &.{v} });
        }
        self.algorithmStep();
        return try self.switchOn(scrutinee, new_arms, &.{}, spec.tys, keys);
    }

    // N8i with N8d: a call that passes a known closure for a function
    // parameter of a finalized row calls the row specialized to that
    // closure, keyed by the rows' digests, over the closure's captures in
    // the parameter's place.
    fn specializedCall(self: *Builder, spec: NodeSpec) Allocator.Error!?Ref {
        const specializer = self.specializer orelse return null;
        const row = RowId.of(spec.payload);
        if (self.store.row(row).digest == null) return null;
        const at = for (spec.args, 0..) |a, i| {
            const n = self.nodeOf(a) orelse continue;
            if (n.op == .closure) break i;
        } else return null;
        const clo = self.nodeOf(spec.args[at]).?;
        const captures = try self.gpa.dupe(Ref, self.store.refSlice(clo.args));
        defer self.gpa.free(captures);
        const capture_tys = try self.gpa.alloc(TyId, captures.len);
        defer self.gpa.free(capture_tys);
        for (captures, capture_tys) |c, *t| t.* = self.store.refTy(self.row, c);
        const found = specializer.run(specializer.ctx, self, row, @intCast(at), RowId.of(clo.payload), capture_tys) catch |err| switch (err) {
            error.OutOfMemory => |e| return e,
            // The driver keeps the reason and stops after the caller's round.
            error.MeasureDidNotFall, error.RoundBoundExceeded, error.InvariantBroken => return null,
        };
        const target = found orelse return null;
        const built = try self.gpa.alloc(Ref, spec.args.len - 1 + captures.len);
        defer self.gpa.free(built);
        @memcpy(built[0..at], spec.args[0..at]);
        @memcpy(built[at..][0..captures.len], captures);
        @memcpy(built[at + captures.len ..], spec.args[at + 1 ..]);
        // The row was built over these arguments in this order, and its
        // finalize may have renumbered its parameters since.
        const order = target.order orelse {
            self.algorithmStep();
            return try self.callRowAt(target.row, built, spec.tys[0]);
        };
        const args = try self.gpa.alloc(Ref, order.len);
        defer self.gpa.free(args);
        for (order, args) |k, *a| a.* = built[k];
        self.algorithmStep();
        return try self.callRowAt(target.row, args, spec.tys[0]);
    }

    // N14a: a call of a finalized row, with an aggregate parameter that the
    // row only reads by field or index, is a call of the row with that
    // parameter split, over the components of the argument. A component of a
    // construction is the value the construction was given, so the call that
    // passes `{ a, b }` passes `a` and `b`. The row was built over the leaves
    // in order, and its finalize may have renumbered its parameters since.
    fn scalarizedCall(self: *Builder, spec: NodeSpec) Allocator.Error!?Ref {
        const scalarizer = self.scalarizer orelse return null;
        if (!self.algorithmOn(.scalar_call)) return null;
        const row = RowId.of(spec.payload);
        const found = scalarizer.run(scalarizer.ctx, self, row) catch |err| switch (err) {
            error.OutOfMemory => |e| return e,
            // The driver keeps the reason and stops after the caller's round.
            error.MeasureDidNotFall, error.RoundBoundExceeded, error.InvariantBroken => return null,
        };
        const target = found orelse return null;
        var scratch = std.heap.ArenaAllocator.init(self.gpa);
        defer scratch.deinit();
        const leaves = try scalar.leavesOf(scratch.allocator(), target.shapes);
        const count = if (target.order) |order| order.len else leaves.len;
        const args = try self.gpa.alloc(Ref, count);
        defer self.gpa.free(args);
        for (args, 0..) |*a, k| {
            const leaf = leaves[if (target.order) |order| order[k] else k];
            var ref = spec.args[leaf.index];
            for (leaf.path) |component| {
                const ty = self.store.refTy(self.row, ref);
                ref = switch (self.types.get(ty)) {
                    .record => try self.field(ref, component),
                    .tuple => try self.index(ref, component),
                    .bool_, .str, .int, .float, .dec, .tag_union, .list, .nominal, .func, .opaque_, .recursive => unreachable, // a shape splits records and tuples only
                };
            }
            a.* = ref;
        }
        self.algorithmFired(.scalar_call);
        return try self.callRowAt(target.row, args, spec.tys[0]);
    }

    // N13d over `And` and `Or` operands (normal-form 3.13): an operand that
    // an earlier operand, or a dominating arm, already decided to the value
    // that lets the connective go on, `True` for `And` and `False` for `Or`,
    // is removed. With no operand left the connective is that value.
    fn decidedOperands(self: *Builder, spec: NodeSpec) Allocator.Error!?Ref {
        const goes_on: u32 = @intFromBool(spec.op == .and_);
        const first = spec.args[0];
        const first_decided = try self.knownKey(first) == goes_on;
        var kept: std.ArrayList(RegionId) = .empty;
        defer kept.deinit(self.gpa);
        var earlier: std.ArrayList(Ref) = .empty;
        defer earlier.deinit(self.gpa);
        try earlier.append(self.gpa, first);
        for (spec.regions) |r| {
            const v = self.armValue(r) orelse {
                try kept.append(self.gpa, r);
                continue;
            };
            if (std.mem.findScalar(Ref, earlier.items, v) != null or try self.knownKey(v) == goes_on) continue;
            try kept.append(self.gpa, r);
            try earlier.append(self.gpa, v);
        }
        if (!first_decided) {
            if (kept.items.len == spec.regions.len) return null;
            self.algorithmStep();
            return try self.make(.{ .op = spec.op, .args = &.{first}, .tys = spec.tys, .regions = kept.items });
        }
        if (kept.items.len == 0) {
            self.algorithmStep();
            return try self.litBool(goes_on == 1);
        }
        // The next operand is first, built where the connective is.
        const next_value = self.armValue(kept.items[0]) orelse return null;
        self.algorithmStep();
        const next = try self.available(next_value);
        return try self.make(.{ .op = spec.op, .args = &.{next}, .tys = spec.tys, .regions = kept.items[1..] });
    }

    // N13m (normal-form 3.13): `List.get(xs, i)` where a dominating test
    // proved `i < List.len(xs)`, or inside the body of a `ForList` over `xs`
    // whose index is `i`, is `Ok` of the element: `Elem(xs, i)`, or the
    // body's element parameter. The result has the call's type, which is the
    // `Try` nominal when the call is read at it.
    fn boundedGet(self: *Builder, spec: NodeSpec) Allocator.Error!?Ref {
        const p = prims.lookup(ir.PrimId.of(spec.payload)) orelse return null;
        if (p.owner != .list or p.method != .get or !self.algorithmOn(.bounded_get)) return null;
        const xs = spec.args[0];
        const i = spec.args[1];
        const ty = spec.tys[0];
        const backing = switch (self.types.get(ty)) {
            .nominal => try self.types.unfold(ty),
            .tag_union => ty,
            .bool_, .str, .int, .float, .dec, .record, .tuple, .list, .func, .opaque_, .recursive => @import("base").invariant("reify builder: List.get does not give a Try", .{}),
        };
        const ok = self.types.findName("Ok") orelse @import("base").invariant("reify builder: List.get gives a type without Ok", .{});
        const at = self.types.memberIndex(backing, ok) orelse @import("base").invariant("reify builder: List.get gives a type without Ok", .{});
        const element_ty = self.types.tySlice(self.types.memberSlice(self.types.get(backing).tag_union)[at].tys)[0];
        const element = for (self.facts.items) |f| {
            const loop = f.loop orelse continue;
            if (loop.list == xs and f.ref == i) break loop.element;
        } else blk: {
            if (!self.provedInBounds(xs, i)) return null;
            break :blk try self.elem(xs, i, element_ty);
        };
        self.algorithmFired(.bounded_get);
        const tagged = try self.tag(backing, ok, &.{element});
        return if (backing == ty) tagged else try self.wrap(ty, tagged);
    }

    // N13m over `Item`: the item of the list a `ForList` body is over, at
    // that body's own index, is the body's element parameter, whichever
    // spelling of the loop gave the read.
    fn loopElement(self: *Builder, spec: NodeSpec) ?Ref {
        if (!self.algorithmOn(.bounded_get)) return null;
        for (self.facts.items) |f| {
            const loop = f.loop orelse continue;
            if (loop.list == spec.args[0] and f.ref == spec.args[1]) {
                self.algorithmFired(.bounded_get);
                return loop.element;
            }
        }
        return null;
    }

    // Whether a dominating test proved `i < List.len(xs)`.
    fn provedInBounds(self: *const Builder, xs: Ref, i: Ref) bool {
        for (self.facts.items) |f| {
            if (!f.isTest()) continue;
            if (self.impliesInBounds(f.ref, f.key, xs, i)) return true;
        }
        return false;
    }

    // Whether `ref` having arm `key` (1 for `True`) implies `i < List.len(xs)`.
    fn impliesInBounds(self: *const Builder, ref: Ref, key: u32, xs: Ref, i: Ref) bool {
        const n = self.nodeOf(ref) orelse return false;
        switch (n.op) {
            .prim => {
                const p = prims.lookup(ir.PrimId.of(n.payload)) orelse return false;
                const args = self.store.refSlice(n.args);
                if (p.owner == .bool_ and p.method == .not) return self.impliesInBounds(args[0], 1 - key, xs, i);
                if (p.owner != .u64) return false;
                // `i < len` is true, or `len <= i` is false.
                if (key == 1 and p.method == .is_lt) return args[0] == i and self.isLen(args[1], xs);
                if (key == 0 and p.method == .is_lte) return args[1] == i and self.isLen(args[0], xs);
                return false;
            },
            // Every operand of a true `And`, and of a false `Or`, has that value.
            .and_, .or_ => {
                if (key != @intFromBool(n.op == .and_)) return false;
                if (self.impliesInBounds(self.store.refSlice(n.args)[0], key, xs, i)) return true;
                for (self.store.regionSlice(n.regions)) |r| {
                    const v = self.armValue(r) orelse continue;
                    if (self.impliesInBounds(v, key, xs, i)) return true;
                }
                return false;
            },
            .lit, .crash, .derived, .record, .tuple, .list, .tag, .wrap, .closure, .field, .index, .payload, .elem, .opt_field, .unwrap, .call, .switch_, .for_range, .for_list, .loop, .lambda, .apply => return false,
        }
    }

    // Whether `ref` is `List.len(xs)`.
    fn isLen(self: *const Builder, ref: Ref, xs: Ref) bool {
        const n = self.nodeOf(ref) orelse return false;
        if (n.op != .prim) return false;
        const p = prims.lookup(ir.PrimId.of(n.payload)) orelse return false;
        return p.owner == .list and p.method == .len and self.store.refSlice(n.args)[0] == xs;
    }

    // N13u (normal-form 3.13): the interval of a value of a builtin integer
    // type where it is read. A literal is its value; a node N13u gave an
    // interval when it was built has it (`nodeRange`); anything else has its
    // type's full range. Each fact on the stack that bounds the value narrows
    // it: a dominating arm of a comparison with a literal, an arm of a
    // literal switch on it, and the index of the `ForRange` body it is.
    // `holds_in` is the innermost region whose fact the interval read, or
    // `none` where it read none.
    pub fn rangeOf(self: *const Builder, ref: Ref) ?Ranged {
        const int = self.intOf(ref) orelse return null;
        var out: Ranged = .{ .interval = ranges.full(int), .holds_in = RegionId.none };
        if (ref.kind == .node) {
            if (self.intLit(ref)) |v| return .{ .interval = ranges.point(v), .holds_in = RegionId.none };
            if (self.store.ranges.get(ref.nodeId())) |r| {
                // A node is read only where it is in scope, which its facts
                // enclose (`appendNode`), so its interval holds here.
                std.debug.assert(r.holds_in == RegionId.none or self.store.encloses(r.holds_in, self.current()));
                out = .{ .interval = r.interval, .holds_in = r.holds_in };
            }
        }
        for (self.facts.items) |f| {
            const iv = self.factInterval(f, ref, int) orelse continue;
            out.interval = ranges.meet(out.interval, iv);
            out.holds_in = self.deeper(out.holds_in, f.region);
        }
        return out;
    }

    /// An interval and the region it holds in (`rangeOf`).
    pub const Ranged = struct { interval: ir.Interval, holds_in: RegionId };

    // The builtin integer type of `ref`, if it has one.
    fn intOf(self: *const Builder, ref: Ref) ?types_mod.IntTy {
        return switch (self.types.get(self.store.refTy(self.row, ref))) {
            .int => |i| i,
            .bool_, .str, .float, .dec, .record, .tuple, .list, .tag_union, .nominal, .func, .opaque_, .recursive => null,
        };
    }

    // The value of `ref` when it is an integer literal.
    fn intLit(self: *const Builder, ref: Ref) ?i256 {
        const n = self.nodeOf(ref) orelse return null;
        if (n.op != .lit) return null;
        return litIntValue(self.types, self.store.lit(LitId.of(n.payload)));
    }

    // The interval fact `f` gives `ref`, of type `int`, if it bounds it.
    fn factInterval(self: *const Builder, f: Fact, ref: Ref, int: types_mod.IntTy) ?ir.Interval {
        if (f.index) |iv| return if (f.ref == ref) iv else null;
        if (f.loop != null) return null;
        if (f.ref == ref) {
            const l = f.lit orelse return null;
            return ranges.point(litIntValue(self.types, self.store.lit(l)) orelse return null);
        }
        if (f.key > 1) return null;
        return self.testInterval(f.ref, f.key == 1, ref, int);
    }

    // The interval `x`, of type `int`, has where the `Bool` `t` is `holds`:
    // `t` compares `x` with a literal, or is a true `And` or a false `Or`
    // one of whose operands does, as N13m reads a bound through them.
    fn testInterval(self: *const Builder, t: Ref, holds: bool, x: Ref, int: types_mod.IntTy) ?ir.Interval {
        const n = self.nodeOf(t) orelse return null;
        switch (n.op) {
            .prim => {
                const p = prims.lookup(ir.PrimId.of(n.payload)) orelse return null;
                if (p.owner.int() != int) return null;
                switch (p.method) {
                    .is_lt, .is_lte, .is_eq => {},
                    .is_gt,
                    .is_gte,
                    .not,
                    .plus,
                    .minus,
                    .times,
                    .div_trunc,
                    .plus_wrap,
                    .times_wrap,
                    .bitwise_and,
                    .bitwise_or,
                    .bitwise_xor,
                    .concat,
                    .len,
                    .get,
                    .is_empty,
                    .append,
                    .map,
                    .keep_if,
                    .fold,
                    .collect,
                    .first,
                    .last,
                    .prepend,
                    .single,
                    .with_capacity,
                    .set,
                    .drop_first,
                    .take_first,
                    .repeat,
                    .map2,
                    .map_with_index,
                    .fold_rev,
                    .sum,
                    .any,
                    .all,
                    .fold_with_index,
                    .with_index,
                    .from_iter,
                    .ok_or,
                    .from_numeral,
                    .is_negative,
                    .digits_before_pt,
                    .digits_after_pt,
                    .digits_after_pt_count,
                    => return null,
                }
                const args = self.store.refSlice(n.args);
                if (self.sameValue(args[0], x)) return ranges.ofTest(int, p.method, true, self.intLit(args[1]) orelse return null, holds);
                if (self.sameValue(args[1], x)) return ranges.ofTest(int, p.method, false, self.intLit(args[0]) orelse return null, holds);
                return null;
            },
            .and_, .or_ => {
                if (holds != (n.op == .and_)) return null;
                var out: ?ir.Interval = self.testInterval(self.store.refSlice(n.args)[0], holds, x, int);
                for (self.store.regionSlice(n.regions)) |r| {
                    const v = self.armValue(r) orelse continue;
                    const iv = self.testInterval(v, holds, x, int) orelse continue;
                    out = if (out) |o| ranges.meet(o, iv) else iv;
                }
                return out;
            },
            .lit, .crash, .derived, .record, .tuple, .list, .tag, .wrap, .closure, .field, .index, .payload, .elem, .opt_field, .unwrap, .call, .switch_, .for_range, .for_list, .loop, .lambda, .apply => return null,
        }
    }

    // Whether `a` and `b` give one value wherever both are evaluated: one
    // ref, or two nodes of one regionless projection or builtin op, with the
    // same payload, types and immediates, over operands that give one value.
    // A test in an `And` operand compares the copy of a value built in that
    // operand's region, not the copy the arm builds.
    fn sameValue(self: *const Builder, a: Ref, b: Ref) bool {
        if (a == b) return true;
        const x = self.nodeOf(a) orelse return false;
        const y = self.nodeOf(b) orelse return false;
        if (x.op != y.op or x.payload != y.payload) return false;
        switch (x.op) {
            .lit, .prim, .field, .index, .payload, .opt_field, .unwrap => {},
            .crash, .derived, .record, .tuple, .list, .tag, .wrap, .closure, .elem, .call, .switch_, .for_range, .for_list, .loop, .lambda, .apply, .and_, .or_ => return false,
        }
        if (x.regions.len != 0 or y.regions.len != 0) return false;
        if (!std.mem.eql(TyId, self.store.tySlice(x.tys), self.store.tySlice(y.tys))) return false;
        if (!std.mem.eql(u32, self.store.wordSlice(x.aux), self.store.wordSlice(y.aux))) return false;
        if (x.op == .lit) return std.meta.eql(self.store.lit(LitId.of(x.payload)), self.store.lit(LitId.of(y.payload)));
        const xs = self.store.refSlice(x.args);
        const ys = self.store.refSlice(y.args);
        if (xs.len != ys.len) return false;
        for (xs, ys) |p, q| if (!self.sameValue(p, q)) return false;
        return true;
    }

    // Of two regions on the chain of open regions, the inner one; `none`
    // stands for no region.
    fn deeper(self: *const Builder, a: RegionId, b: RegionId) RegionId {
        if (a == RegionId.none) return b;
        if (b == RegionId.none) return a;
        return if (self.store.region(b).depth > self.store.region(a).depth) b else a;
    }

    // N13u's interval of a node of a builtin integer type being built, where
    // it narrows the type or proves a checked op fits: interval arithmetic
    // over its operands' intervals for `plus`, `minus`, `times` and the
    // `_wrap` forms, and the result range of a finalized row for a `Call`
    // (N8k). Null for anything else.
    fn nodeRange(self: *Builder, spec: NodeSpec) Allocator.Error!?ir.NodeRange {
        if (spec.tys.len != 1) return null;
        const int = switch (self.types.get(spec.tys[0])) {
            .int => |i| i,
            .bool_, .str, .float, .dec, .record, .tuple, .list, .tag_union, .nominal, .func, .opaque_, .recursive => return null,
        };
        switch (spec.op) {
            .prim => {
                const p = prims.lookup(ir.PrimId.of(spec.payload)) orelse return null;
                if (p.owner.int() != int) return null;
                switch (p.method) {
                    .plus, .minus, .times, .plus_wrap, .times_wrap => {},
                    .is_eq,
                    .is_lt,
                    .is_lte,
                    .is_gt,
                    .is_gte,
                    .not,
                    .div_trunc,
                    .bitwise_and,
                    .bitwise_or,
                    .bitwise_xor,
                    .concat,
                    .len,
                    .get,
                    .is_empty,
                    .append,
                    .map,
                    .keep_if,
                    .fold,
                    .collect,
                    .first,
                    .last,
                    .prepend,
                    .single,
                    .with_capacity,
                    .set,
                    .drop_first,
                    .take_first,
                    .repeat,
                    .map2,
                    .map_with_index,
                    .fold_rev,
                    .sum,
                    .any,
                    .all,
                    .fold_with_index,
                    .with_index,
                    .from_iter,
                    .ok_or,
                    .from_numeral,
                    .is_negative,
                    .digits_before_pt,
                    .digits_after_pt,
                    .digits_after_pt_count,
                    => return null,
                }
                const ivs = try self.gpa.alloc(ir.Interval, spec.args.len);
                defer self.gpa.free(ivs);
                var holds_in = RegionId.none;
                for (spec.args, ivs) |a, *iv| {
                    const r = self.rangeOf(a) orelse return null;
                    iv.* = r.interval;
                    holds_in = self.deeper(holds_in, r.holds_in);
                }
                const interval = ranges.of(int, p.method, ivs).?;
                const fits = ranges.fits(int, p.method, ivs) and self.algorithmOn(.range_fit);
                if (fits) self.algorithmFired(.range_fit);
                if (!fits and !ranges.narrows(interval, int)) return null;
                return .{ .interval = interval, .holds_in = holds_in, .fits = fits };
            },
            .call => {
                const row = self.store.row(RowId.of(spec.payload));
                if (row.digest == null) return null;
                const r = row.result_range orelse return null;
                if (!ranges.narrows(r, int)) return null;
                return .{ .interval = r, .holds_in = RegionId.none, .fits = false };
            },
            .lit, .crash, .derived, .record, .tuple, .list, .tag, .wrap, .closure, .field, .index, .payload, .elem, .opt_field, .unwrap, .and_, .or_, .switch_, .for_range, .for_list, .loop, .lambda, .apply => return null,
        }
    }

    // N13u (normal-form 3.13): a comparison of a value with a literal that
    // the value's interval decides is that answer, as N13d decides a test a
    // dominating arm made. So inside `if x < 10`, `x < 20` is `True`, and in
    // the body of `for i in 0..10`, `i < 10` is.
    fn rangeCompare(self: *Builder, spec: NodeSpec) Allocator.Error!?Ref {
        if (spec.args.len != 2 or !self.algorithmOn(.range_compare)) return null;
        const p = prims.lookup(ir.PrimId.of(spec.payload)) orelse return null;
        if (p.owner.int() == null) return null;
        switch (p.method) {
            .is_lt, .is_lte, .is_eq => {},
            .is_gt,
            .is_gte,
            .not,
            .plus,
            .minus,
            .times,
            .div_trunc,
            .plus_wrap,
            .times_wrap,
            .bitwise_and,
            .bitwise_or,
            .bitwise_xor,
            .concat,
            .len,
            .get,
            .is_empty,
            .append,
            .map,
            .keep_if,
            .fold,
            .collect,
            .first,
            .last,
            .prepend,
            .single,
            .with_capacity,
            .set,
            .drop_first,
            .take_first,
            .repeat,
            .map2,
            .map_with_index,
            .fold_rev,
            .sum,
            .any,
            .all,
            .fold_with_index,
            .with_index,
            .from_iter,
            .ok_or,
            .from_numeral,
            .is_negative,
            .digits_before_pt,
            .digits_after_pt,
            .digits_after_pt_count,
            => return null,
        }
        const k0 = self.intLit(spec.args[0]);
        const k1 = self.intLit(spec.args[1]);
        if ((k0 == null) == (k1 == null)) return null;
        const x_first = k1 != null;
        const x = self.rangeOf(spec.args[if (x_first) 0 else 1]) orelse return null;
        const answer = ranges.decide(p.method, x_first, x.interval, (k1 orelse k0).?) orelse return null;
        self.algorithmFired(.range_compare);
        return try self.litBool(answer);
    }

    // N15c, the parameter half (normal-form 3.15): two parameters of the
    // root row as the operands of integer `plus` or `times`, or of `is_eq`
    // over a builtin integer type or `Str`, go in parameter order. The
    // root's parameters are its type in `Code(f)`, so no unrelated edit moves
    // them. Another row's parameters are numbered in first-read order (N8f),
    // which an order by position would change, so they stay as written.
    fn paramOrder(self: *Builder, spec: NodeSpec) Allocator.Error!?Ref {
        if (spec.args.len != 2 or !self.algorithmOn(.param_order)) return null;
        const p = prims.lookup(ir.PrimId.of(spec.payload)) orelse return null;
        if (!prims.ordersLiteralLast(p.owner, p.method)) return null;
        const a = spec.args[0];
        const b = spec.args[1];
        if (a.kind != .row_param or b.kind != .row_param or a.output <= b.output) return null;
        if (!self.store.row(self.row).fixed_params) return null;
        self.algorithmFired(.param_order);
        return try self.make(.{ .op = .prim, .payload = spec.payload, .args = &.{ b, a }, .tys = spec.tys });
    }

    // N15a over a checked `plus` (normal-form 3.15, N13u): a `plus` whose
    // operands include `plus` nodes of its type is one `Prim` over all of
    // their operands, in order, when the sum of the operands' negative lower
    // bounds and the sum of their positive upper bounds both fit the type.
    // Then every partial sum of every grouping fits, so `(a + b) + c` and
    // `a + (b + c)` fail nowhere and meet. Where the intervals do not prove
    // it, the grouping as written stays, because a regrouped sum can
    // overflow where the written one does not. An operand with an empty
    // interval always crashes where it is read and adds nothing to the
    // bounds, so a stronger fact never stops a chain a weaker one flattened.
    // It fires only in the settle round (`settle_round`), over operands that
    // no other rule changes any more.
    fn rangeChain(self: *Builder, spec: NodeSpec) Allocator.Error!?Ref {
        if (!self.settle_round or !self.algorithmOn(.range_chain)) return null;
        const p = prims.lookup(ir.PrimId.of(spec.payload)) orelse return null;
        const int = p.owner.int() orelse return null;
        if (p.method != .plus) return null;
        var flat: std.ArrayList(Ref) = .empty;
        defer flat.deinit(self.gpa);
        var spliced = false;
        for (spec.args) |a| {
            if (self.nodeOf(a)) |n| if (n.op == .prim and n.payload == spec.payload and a.output == 0) {
                try flat.appendSlice(self.gpa, self.store.refSlice(n.args));
                spliced = true;
                continue;
            };
            try flat.append(self.gpa, a);
        }
        if (!spliced) return null;
        const ivs = try self.gpa.alloc(ir.Interval, flat.items.len);
        defer self.gpa.free(ivs);
        for (flat.items, ivs) |x, *iv| iv.* = (self.rangeOf(x) orelse return null).interval;
        if (!ranges.chainFits(int, ivs)) return null;
        self.algorithmFired(.range_chain);
        return try self.make(.{ .op = .prim, .payload = spec.payload, .args = flat.items, .tys = spec.tys });
    }

    // N15d (normal-form 3.15): a `Bool.is_eq` is one canonical parity
    // chain, built in one step. `Bool.is_eq` is associative, commutative and
    // strict in each operand, so its operand order has no meaning that C2
    // keeps. Nested chains flatten, and a `Bool.not` around one toggles the
    // polarity. An operand a dominating test decided is its literal (N13d);
    // `True` drops, and `False` drops with a toggle. An operand that is a
    // `Bool.not`, or that N13s flips as a scrutinee, is its negation with a
    // toggle (`parity.operandFlips`). The operands sort by `parity.Key`, and
    // two equal neighbours whose cone cannot crash cancel. An odd polarity is
    // one `Bool.not` over the result (Q8). Null when `spec` is canonical.
    fn parityChain(self: *Builder, spec: NodeSpec) Allocator.Error!?Ref {
        if (!parity.isChainPrim(spec.payload) or !self.algorithmOn(.parity_chain)) return null;
        if (self.parity_emit) |e| if (std.mem.eql(Ref, e, spec.args)) return null;
        var ops: std.ArrayList(Ref) = .empty;
        defer ops.deinit(self.gpa);
        var odd = false;
        // Operands still to read, last first, with how many negations of
        // them were taken already.
        const Pending = struct { ref: Ref, flips: u8 };
        var stack: std.ArrayList(Pending) = .empty;
        defer stack.deinit(self.gpa);
        var i = spec.args.len;
        while (i > 0) {
            i -= 1;
            try stack.append(self.gpa, .{ .ref = spec.args[i], .flips = 0 });
        }
        while (stack.pop()) |item| {
            var x = item.ref;
            while (parity.isNot(self.store, x)) {
                odd = !odd;
                x = self.store.refSlice(self.store.node(x.nodeId()).args)[0];
            }
            if (try self.knownKey(x)) |key| {
                if (key == 0) odd = !odd;
                continue;
            }
            if (parity.isChain(self.store, x)) {
                const inner = self.store.refSlice(self.store.node(x.nodeId()).args);
                var k = inner.len;
                while (k > 0) {
                    k -= 1;
                    try stack.append(self.gpa, .{ .ref = inner[k], .flips = item.flips });
                }
                continue;
            }
            if (self.boolLit(x)) |v| {
                if (!v) odd = !odd;
                continue;
            }
            // The negation is built here, under this region's facts, so it
            // can fold leaves `x` kept and flip again: the operand the chain
            // holds decides (normal-form 3.0). Facts decide both polarities
            // of a test (`dualOf`), so the negation of a negation that
            // folded is exact and does not flip (design 16.3).
            if (polarity.flips(self.store, self.types, x)) {
                std.debug.assert(item.flips < 2 or !self.algorithmOn(.fact_polarity)); // with fact_polarity, a third flip would negate an exact negation, which does not flip (16.3)
                odd = !odd;
                try stack.append(self.gpa, .{ .ref = try self.negationOf(x), .flips = item.flips + 1 });
                continue;
            }
            try ops.append(self.gpa, x);
        }
        var keys: parity.Keys = .{ .gpa = self.gpa, .store = self.store, .types = self.types, .root = self.store.row(self.row).fixed_params };
        defer keys.deinit();
        try parity.sort(&keys, ops.items);
        var kept: usize = 0;
        var at: usize = 0;
        while (at < ops.items.len) {
            if (at + 1 < ops.items.len and ops.items[at] == ops.items[at + 1] and try self.coneSpeculatable(ops.items[at])) {
                at += 2;
                continue;
            }
            ops.items[kept] = ops.items[at];
            kept += 1;
            at += 1;
        }
        ops.shrinkRetainingCapacity(kept);
        if (!odd and std.mem.eql(Ref, ops.items, spec.args)) return null;
        self.algorithmFired(.parity_chain);
        const outer = self.parity_emit;
        self.parity_emit = ops.items;
        defer self.parity_emit = outer;
        const chain = switch (ops.items.len) {
            0 => return try self.litBool(!odd),
            1 => ops.items[0],
            else => try self.make(.{ .op = .prim, .payload = spec.payload, .args = ops.items, .tys = spec.tys }),
        };
        // The negation is the one N13t and N13q build (`negationOf`), so this
        // step lowers the measure alone, with those rows knocked out too
        // (normal-form 3.0). Over a chain of two or more operands it is a
        // `Bool.not`.
        return if (odd) try self.negationOf(chain) else chain;
    }

    // The value of `ref` when it is a `Bool` literal.
    fn boolLit(self: *const Builder, ref: Ref) ?bool {
        const n = self.nodeOf(ref) orelse return null;
        if (n.op != .lit) return null;
        return switch (self.store.lit(LitId.of(n.payload)).value) {
            .bool_ => |v| v,
            .int, .float, .str, .dec, .bytes, .numeral => null,
        };
    }

    // N13y (normal-form 3.13): a single-output `Bool` switch on `c` whose
    // arms are a value `y` and its negation is the parity chain of `c` and
    // `y`, through N15d: `if c y else !y` is `c == y`, and `if c !y else y`
    // is `!(c == y)`. `y` must read only what the switch's region reads, as
    // N7d requires. The other arm is compared structurally with the form
    // N13t gives the negation of `y` (`isNegation`). Both forms evaluate `c`
    // and `y` on every path, so the rule drops and adds no crash (C2). It
    // removes a switch. Its N13n mirror reads a literal switch with one key
    // as the `Bool` switch on `is_eq(s, k)` (`keyTestOf`), so
    // `if x == k { y } else { !y }` meets `(x == k) == y`.
    fn paritySwitch(self: *Builder, spec: NodeSpec) Allocator.Error!?Ref {
        if (!self.algorithmOn(.parity_switch) or !self.valueArms(spec)) return null;
        if (self.types.get(spec.tys[0]) != .bool_) return null;
        const kt = self.keyTestOf(spec);
        if (kt == null and !polarity.isBoolSwitch(self.types, self.store.refTy(self.row, spec.args[0]), spec.payload, spec.regions.len, spec.tys.len, spec.aux.len)) return null;
        // The arms in `Bool` arm order, the `False` arm first.
        const arms: [2]RegionId = if (kt) |k| k.arms else .{ spec.regions[0], spec.regions[1] };
        // The `True` arm is tried as `y` first, which gives the chain without
        // a negation.
        for ([_]u1{ 1, 0 }) |y_arm| {
            const y_region = arms[y_arm];
            const y = self.armValue(y_region).?;
            const other = self.armValue(arms[1 - y_arm]).?;
            var cmp: equal.Comparison = .{ .gpa = self.gpa, .store = self.store };
            defer cmp.deinit();
            if (!try self.isNegation(&cmp, other, y)) continue;
            if (!try self.movable(y_region)) continue;
            self.algorithmFired(.parity_switch);
            const c = if (kt) |k| try self.keyTestValue(k) else spec.args[0];
            const chain = try self.call(.bool_, .is_eq, &.{ c, try self.available(y) });
            return if (y_arm == 1) chain else try self.call(.bool_, .not, &.{chain});
        }
        return null;
    }

    // Whether `a` is the negation of `y` in the form N13t gives it
    // (`negationOf`): `Bool.not(y)`, or `z` where `y` is `Bool.not(z)`, the
    // other `Bool` literal, the flipped integer comparison, and the dual
    // connective or the switch with every operand or arm negated.
    fn isNegation(self: *const Builder, cmp: *equal.Comparison, a: Ref, y: Ref) Allocator.Error!bool {
        if (self.negated(a)) |inner| if (try cmp.values(inner, y)) return true;
        if (self.negated(y)) |z| return cmp.values(a, z);
        if (self.boolLit(y)) |v| return if (self.boolLit(a)) |w| w != v else false;
        if (a.output != 0 or y.output != 0) return false;
        const yn = self.nodeOf(y) orelse return false;
        const an = self.nodeOf(a) orelse return false;
        switch (yn.op) {
            .and_, .or_ => {
                const dual: Op = if (yn.op == .and_) .or_ else .and_;
                if (an.op != dual) return false;
                const yr = self.store.regionSlice(yn.regions);
                const ar = self.store.regionSlice(an.regions);
                if (yr.len != ar.len) return false;
                if (!try self.isNegation(cmp, self.store.refSlice(an.args)[0], self.store.refSlice(yn.args)[0])) return false;
                for (ar, yr) |x, w| if (!try self.isNegation(cmp, self.armValue(x) orelse return false, self.armValue(w) orelse return false)) return false;
                return true;
            },
            .prim => {
                const p = prims.lookup(ir.PrimId.of(yn.payload)) orelse return false;
                if (p.owner.int() == null or (p.method != .is_lt and p.method != .is_lte)) return false;
                if (an.op != .prim) return false;
                const q = prims.lookup(ir.PrimId.of(an.payload)) orelse return false;
                if (q.owner != p.owner or q.method != (if (p.method == .is_lt) prims.Method.is_lte else .is_lt)) return false;
                const ya = self.store.refSlice(yn.args);
                const aa = self.store.refSlice(an.args);
                return try cmp.values(aa[0], ya[1]) and try cmp.values(aa[1], ya[0]);
            },
            .switch_ => {
                const yr = polarity.boolArms(self.store, self.types, yn) orelse return false;
                if (an.op != .switch_ or an.payload != yn.payload) return false;
                const ar = polarity.boolArms(self.store, self.types, an) orelse return false;
                if (!std.mem.eql(u32, self.store.wordSlice(an.aux), self.store.wordSlice(yn.aux))) return false;
                if (!try cmp.values(self.store.refSlice(an.args)[0], self.store.refSlice(yn.args)[0])) return false;
                for (ar, yr) |x, w| if (!try self.isNegation(cmp, self.armValue(x).?, self.armValue(w).?)) return false;
                return true;
            },
            .lit, .crash, .derived, .record, .tuple, .list, .tag, .wrap, .closure, .field, .index, .payload, .elem, .opt_field, .unwrap, .call, .for_range, .for_list, .loop, .lambda, .apply => return false,
        }
    }

    // N13d over `Bool.not` (normal-form 3.13): the negation of a value that a
    // dominating arm, or an earlier operand of an enclosing `And` or `Or`,
    // decided is the opposite literal. So `if c !c else b` is
    // `Switch(c) { False: b, True: False }`, which N13o turns into
    // `And(Bool.not(c), b)`.
    fn decidedNot(self: *Builder, spec: NodeSpec) Allocator.Error!?Ref {
        const p = prims.lookup(ir.PrimId.of(spec.payload)) orelse return null;
        if (p.owner != .bool_ or p.method != .not or !self.algorithmOn(.decided_not)) return null;
        const key = try self.knownKey(spec.args[0]) orelse return null;
        self.algorithmFired(.decided_not);
        return try self.litBool(key == 0);
    }

    // N13c over `Try.ok_or` (normal-form 3.13): `ok_or` is a `match` on its
    // `Try` (`Builtin.roc`), so `ok_or(Ok(v), d)` is `v` and `ok_or(Err(e), d)`
    // is `d`. The `Try` is a nominal, so its tag is read through one `Wrap`.
    // What the rule drops is a value, so it is dead (C2).
    fn knownOkOr(self: *Builder, spec: NodeSpec) Allocator.Error!?Ref {
        const p = prims.lookup(ir.PrimId.of(spec.payload)) orelse return null;
        if (p.owner != .try_ or p.method != .ok_or or !self.algorithmOn(.known_ok_or)) return null;
        var t = spec.args[0];
        if (t.kind != .node) return null;
        if (self.store.node(t.nodeId()).op == .wrap) t = self.store.refSlice(self.store.node(t.nodeId()).args)[0];
        if (t.kind != .node) return null;
        const nd = self.store.node(t.nodeId());
        if (nd.op != .tag) return null;
        const ok = self.types.findName("Ok") orelse @import("base").invariant("reify N13c: a Try has no Ok tag", .{});
        self.algorithmFired(.known_ok_or);
        return if (nd.payload == ok.index()) self.store.refSlice(nd.args)[0] else spec.args[1];
    }

    // N13d over a `Bool` or tag switch (normal-form 3.13): a scrutinee that a
    // dominating arm, or an earlier operand of an enclosing `And` or `Or`,
    // tested selects its arm, when the switch has one output and that arm
    // ends in a value.
    fn decidedSwitch(self: *Builder, spec: NodeSpec) Allocator.Error!?Ref {
        const key = try self.knownKey(spec.args[0]) orelse return null;
        const arm = self.armOfKey(spec.args[0], key) orelse return null;
        if (arm >= spec.payload) return null;
        const r = try self.armResult(spec, spec.regions[arm]) orelse return null;
        self.algorithmStep();
        return r;
    }

    fn makeByTable(self: *Builder, spec: NodeSpec) Allocator.Error!Ref {
        if (self.rulesActive()) {
            for (table.rules, 0..) |rule, i| {
                if (rule.root != spec.op) continue;
                if (hooks_enabled and self.hooks.knocked_out[i]) continue;
                var b: Bindings = .{ .conds = rule.conds, .root = spec };
                if (!try self.matchRoot(rule, spec, &b)) continue;
                if (!try self.condsHold(rule, &b)) continue;
                if (hooks_enabled) self.hooks.fired[i] += 1;
                return self.instantiate(rule.result, &b, spec.tys);
            }
            // After the rows, so N15c puts a literal last in a two-operand
            // `plus` before the chain flattens: `1 + (a + b)` is `a + b + 1`.
            if (spec.op == .prim) {
                if (try self.rangeChain(spec)) |r| return r;
            }
            if (measure.sinkOp(spec.op, spec.payload)) {
                if (try self.sinkOp(spec)) |r| return r;
            }
            if (spec.op == .switch_) {
                if (try self.paritySwitch(spec)) |r| return r;
                if (try self.rejectedArm(spec)) |r| return r;
                if (try self.caseOfCase(spec)) |r| return r;
                if (try self.sinkKeyTest(spec)) |r| return r;
                // Before N7b: the hoist makes the arms smaller, and it adds no
                // test that the interchange would move.
                if (try self.hoistOp(spec)) |r| return r;
                if (try self.interchange(spec)) |r| return r;
            }
        }
        return self.cons_(spec);
    }

    // N7b (normal-form 3.7, rule 2): a switch one of whose arms ends in a
    // switch on a position that comes before its own, in the canonical order
    // of match.zig, is rebuilt with that position first. For each constructor
    // of the earlier position, the switch on its own position has the arms
    // the earlier test left: an arm that ended in the earlier test is its arm
    // for the constructor, and an arm that did not test it is copied under
    // the constructor's fact. So two matches with the same mapping from
    // inputs to arms reach one tree, whichever position their patterns test
    // first. What the rule leaves alone, each by a stated limit:
    //
    // | Left alone | Why |
    // |---|---|
    // | two `Bool` switches | N7d and N13o own their order: nested `if`s meet `and`, in the operand order the nesting gave |
    // | a position of another root, unless both are parameters of the root row | two parameters of the root are in parameter order, N15c's parameter half (`match.rootedBefore`); other roots have no order |
    // | a test that is not a position | a guard keeps its place: the first guard that holds wins |
    // | a switch with several outputs, or joins | N13c and N13d decide only single-output switches |
    fn interchange(self: *Builder, spec: NodeSpec) Allocator.Error!?Ref {
        if (!self.algorithmOn(.interchange)) return null;
        if (spec.tys.len != 1 or spec.regions.len != spec.payload) return null;
        for (spec.regions) |r| if (self.armValue(r) == null or !match.copyable(self.store, null, r)) return null;
        const p = spec.args[0];
        var p_steps: std.ArrayList(match.Step) = .empty;
        defer p_steps.deinit(self.gpa);
        const p_root = try match.positionOf(self.gpa, self.store, p, &p_steps);
        const p_is_bool = self.types.get(self.store.refTy(self.row, p)) == .bool_;

        // The earliest position an arm ends in a test of, and which arms do.
        const inner_of = try self.gpa.alloc(?NodeId, spec.regions.len);
        defer self.gpa.free(inner_of);
        var best: ?Ref = null;
        var best_root: Ref = undefined;
        var best_steps: std.ArrayList(match.Step) = .empty;
        defer best_steps.deinit(self.gpa);
        var steps: std.ArrayList(match.Step) = .empty;
        defer steps.deinit(self.gpa);
        for (spec.regions, inner_of) |arm, *slot| {
            slot.* = self.topSwitch(arm);
            const inner = slot.* orelse continue;
            const q = self.store.refSlice(self.store.node(inner).args)[0];
            steps.clearRetainingCapacity();
            const root = try match.positionOf(self.gpa, self.store, q, &steps);
            const q_is_bool = self.types.get(self.store.refTy(self.row, q)) == .bool_;
            if (!match.rootedBefore(self.store, self.types, self.row, root, steps.items, p_root, p_steps.items) or (p_is_bool and q_is_bool) or !try self.readable(q)) {
                slot.* = null;
                continue;
            }
            if (best == null or match.rootedBefore(self.store, self.types, self.row, root, steps.items, best_root, best_steps.items)) {
                best = q;
                best_root = root;
                best_steps.clearRetainingCapacity();
                try best_steps.appendSlice(self.gpa, steps.items);
            }
        }
        const first = best orelse return null;
        // Only the arms that end in a test of that position take part; one that ends in a test of another position is copied whole.
        for (spec.regions, inner_of) |_, *slot| {
            const inner = slot.* orelse continue;
            steps.clearRetainingCapacity();
            const root = try match.positionOf(self.gpa, self.store, self.store.refSlice(self.store.node(inner).args)[0], &steps);
            if (root != best_root or !match.samePosition(self.types, steps.items, best_steps.items)) slot.* = null;
        }

        // The constructors of the position: the arms of a tag or `Bool`
        // switch, or the keys that any of the tests names, and a default.
        const q = try self.available(first);
        const q_ty = self.store.refTy(self.row, q);
        const by_arm = self.types.armCount(q_ty) != null;
        var keys: std.ArrayList(u32) = .empty;
        defer keys.deinit(self.gpa);
        const count: u32 = if (self.types.armCount(q_ty)) |n| n else blk: {
            for (inner_of) |slot| {
                const inner = slot orelse continue;
                for (self.store.wordSlice(self.store.node(inner).aux)) |k| {
                    if (std.mem.findScalar(u32, keys.items, k) == null) try keys.append(self.gpa, k);
                }
            }
            std.mem.sort(u32, keys.items, self, struct {
                fn lt(b: *const Builder, x: u32, y: u32) bool {
                    return match.keyLess(b.store, b.types, x, y);
                }
            }.lt);
            break :blk @intCast(keys.items.len + 1);
        };

        const arms = try self.gpa.dupe(RegionId, spec.regions);
        defer self.gpa.free(arms);
        const p_keys = try self.gpa.dupe(u32, spec.aux);
        defer self.gpa.free(p_keys);
        const out_ty = try self.gpa.dupe(TyId, spec.tys);
        defer self.gpa.free(out_ty);
        // The inner tests, copied out of the store, which building grows.
        const InnerTest = struct { keys: []u32, arms: []RegionId };
        const inners = try self.gpa.alloc(?InnerTest, arms.len);
        defer {
            for (inners) |t| if (t) |x| {
                self.gpa.free(x.keys);
                self.gpa.free(x.arms);
            };
            self.gpa.free(inners);
        }
        for (inners, inner_of) |*t, slot| {
            const inner = slot orelse {
                t.* = null;
                continue;
            };
            const n = self.store.node(inner);
            t.* = .{ .keys = try self.gpa.dupe(u32, self.store.wordSlice(n.aux)), .arms = try self.gpa.dupe(RegionId, self.store.regionSlice(n.regions)) };
        }

        const q_arms = try self.gpa.alloc(RegionId, count);
        defer self.gpa.free(q_arms);
        const new_arms = try self.gpa.alloc(RegionId, arms.len);
        defer self.gpa.free(new_arms);
        for (q_arms, 0..) |*q_arm, c| {
            q_arm.* = try self.openArmAt(q, keys.items, @intCast(c));
            for (new_arms, arms, inners, 0..) |*na, old, inner, i| {
                na.* = try self.openArmAt(p, p_keys, @intCast(i));
                if (inner) |t| {
                    // The inner arm for this constructor: the arm of its index, or for a key the test does not name, its default.
                    const at = if (by_arm)
                        c
                    else if (c < keys.items.len)
                        std.mem.findScalar(u32, t.keys, keys.items[c]) orelse t.keys.len
                    else
                        t.keys.len;
                    try self.fillFrom(t.arms[at]);
                } else try self.fillFrom(old);
            }
            const inner_switch = try self.switchOn(p, new_arms, &.{}, out_ty, p_keys);
            try self.close(.{ .value = &.{inner_switch} });
        }
        self.algorithmFired(.interchange);
        return try self.switchOn(q, q_arms, &.{}, out_ty, keys.items);
    }

    // N13r, case-of-case (normal-form 3.13): a switch on the output of a
    // value switch `s` that stands in this region, where every arm of `s` ends
    // in a known `Tag` or `Lit`, is `s` with each arm continuing into the
    // outer arm its value selects. The outer arm is built in the arm of `s`,
    // with the output standing for the value the arm gave, so N13a and N13c
    // read its payloads and its own tests off it. Every test runs in the order
    // it ran, and an outer arm runs in the cases it ran. An outer arm that
    // two arms of `s` select would be copied, and the normal form shares such
    // an arm in a join of `s`; an exiting switch carries one join, the code
    // after it, so the rule does not apply there (plan 3.3, N13r).
    fn caseOfCase(self: *Builder, spec: NodeSpec) Allocator.Error!?Ref {
        const outer_t = spec.args[0];
        if (!self.readsAlone(outer_t) or !self.algorithmOn(.case_of_case)) return null;
        // The output may be read through the `Unwrap`s of a nominal, which the
        // arms built with `Wrap`s.
        var t = outer_t;
        var depth: u32 = 0;
        while (self.nodeOf(t)) |n| {
            if (n.op != .unwrap) break;
            t = self.store.refSlice(n.args)[0];
            depth += 1;
        }
        if (t.kind != .node or t.output != 0) return null;
        const inner = self.store.node(t.nodeId());
        if (inner.op != .switch_ or inner.region != self.current() or inner.tys.len != 1) return null;
        const inner_arms = self.store.regionSlice(inner.regions);
        if (inner_arms.len != inner.payload) return null;
        const joins_given = spec.regions[spec.payload..];
        if (spec.tys.len > 0 and joins_given.len != 0) return null;
        if (spec.tys.len == 0 and joins_given.len > 1) return null;
        for (spec.regions[0..spec.payload]) |r| {
            if (spec.tys.len > 0 and self.armValue(r) == null) return null;
        }

        // The outer arm each inner arm selects, once each.
        const known = try self.gpa.alloc(Ref, inner_arms.len);
        defer self.gpa.free(known);
        const selected = try self.gpa.alloc(u32, inner_arms.len);
        defer self.gpa.free(selected);
        const t_ty = self.store.refTy(self.row, outer_t);
        for (inner_arms, known, selected) |arm, *v, *sel| {
            v.* = self.armValue(arm) orelse return null;
            for (0..depth) |_| {
                const w = self.nodeOf(v.*) orelse return null;
                if (w.op != .wrap) return null;
                v.* = self.store.refSlice(w.args)[0];
            }
            const n = self.nodeOf(v.*) orelse return null;
            sel.* = switch (n.op) {
                .tag => self.types.memberIndex(t_ty, NameId.of(n.payload)) orelse return null,
                .lit => blk: {
                    const lit = self.store.lit(LitId.of(n.payload));
                    switch (lit.value) {
                        .bool_ => |b| break :blk @intFromBool(b),
                        .int, .str => {
                            const at = std.mem.findScalar(u32, spec.aux, n.payload) orelse break :blk @intCast(spec.aux.len);
                            break :blk @intCast(at);
                        },
                        .float, .dec, .bytes, .numeral => return null,
                    }
                },
                .crash, .derived, .record, .tuple, .list, .wrap, .closure, .field, .index, .payload, .elem, .opt_field, .unwrap, .prim, .call, .and_, .or_, .switch_, .for_range, .for_list, .loop, .lambda, .apply => return null,
            };
        }
        for (selected, 0..) |a, i| {
            if (std.mem.findScalar(u32, selected[0..i], a) != null) return null;
        }

        // `s` rebuilt with the outer arms in its arms.
        const outer = try self.gpa.dupe(RegionId, spec.regions[0..spec.payload]);
        defer self.gpa.free(outer);
        const joins = try self.gpa.dupe(RegionId, joins_given);
        defer self.gpa.free(joins);
        const keys = try self.gpa.dupe(u32, self.store.wordSlice(inner.aux));
        defer self.gpa.free(keys);
        const out_tys = try self.gpa.dupe(TyId, spec.tys);
        defer self.gpa.free(out_tys);
        const scrutinee = self.store.refSlice(inner.args)[0];
        const new_arms = try self.gpa.alloc(RegionId, inner_arms.len);
        defer self.gpa.free(new_arms);
        for (new_arms, known, selected, 0..) |*arm, v, sel, i| {
            arm.* = try self.openArmAt(scrutinee, keys, @intCast(i));
            const value = try self.available(v);
            const saved = self.case_subst;
            self.case_subst = .{ .from = outer_t, .to = value };
            defer self.case_subst = saved;
            try self.fillFrom(outer[sel]);
        }
        self.algorithmFired(.case_of_case);
        if (spec.tys.len == 0) return Ref.of(try self.exitingSwitch(scrutinee, new_arms, joins, keys));
        return try self.switchOn(scrutinee, new_arms, &.{}, out_tys, keys);
    }

    // N13v, sink an op into a switch (normal-form 3.13): an op over output 0
    // of a value switch `S` that stands in this region and that only the op
    // reads is `S` with each arm ending in the op over that arm's value,
    // when, built in each arm under that arm's facts, the op folds in every
    // arm but at most one. The op runs on the paths it ran on, and no op is
    // copied. The rule reads the fold off what the smart constructors built
    // in the arm (`sinkFolds`); it does not predict it. A refused attempt
    // leaves the arms it opened with no reader, and the next rebuild drops
    // them (N6). Hash-consing cannot find their nodes, because an abandoned
    // arm encloses no region that is built later.
    fn sinkOp(self: *Builder, spec: NodeSpec) Allocator.Error!?Ref {
        if (!self.algorithmOn(.sink_op) or spec.tys.len != 1) return null;
        if (spec.op == .and_ or spec.op == .or_) return self.sinkConnective(spec);
        for (spec.args, 0..) |a, j| {
            const sw = self.sinkSwitch(a, self.current()) orelse {
                if (try self.sinkHoisted(spec, j)) |r| return r;
                continue;
            };
            if (std.mem.count(Ref, spec.args, &.{a}) != 1) continue;
            // In the most-defined semantics a switch on a failing scrutinee
            // is the value its arms agree on, so the op moves in only where
            // the scrutinee cannot fail or the op is injective and strict.
            if (!injectiveOp(spec) and !try self.coneSpeculatable(self.store.refSlice(self.store.node(sw).args)[0])) continue;
            if (try self.sinkSwitchOp(spec, sw, j)) |r| return r;
        }
        return null;
    }

    // The value switch whose output 0 is `ref`, where the node being built
    // is its only reader and it stands in region `at`, has one output and no
    // joins, and every arm ends in a value.
    fn sinkSwitch(self: *const Builder, ref: Ref, at: RegionId) ?NodeId {
        if (ref.kind != .node or ref.output != 0 or !self.readsAlone(ref)) return null;
        const n = self.store.node(ref.nodeId());
        if (n.op != .switch_ or n.region != at or n.tys.len != 1) return null;
        const arms = self.store.regionSlice(n.regions);
        if (arms.len != n.payload) return null;
        for (arms) |r| if (self.armValue(r) == null) return null;
        return ref.nodeId();
    }

    // Whether the op of `spec` is injective and strict in each operand
    // (`prims.injectiveOf`, `prims.opInjective`).
    fn injectiveOp(spec: NodeSpec) bool {
        if (spec.op == .prim) return if (prims.lookup(ir.PrimId.of(spec.payload))) |p| p.injective else false;
        return prims.opInjective(spec.op);
    }

    // N13v over operand `j` of `spec`, the output of switch `sw`.
    fn sinkInto(self: *Builder, spec: NodeSpec, sw: NodeId, j: usize) Allocator.Error!?Ref {
        const n = self.store.node(sw);
        const scrutinee = self.store.refSlice(n.args)[0];
        const keys = try self.gpa.dupe(u32, self.store.wordSlice(n.aux));
        defer self.gpa.free(keys);
        const old = try self.gpa.dupe(RegionId, self.store.regionSlice(n.regions));
        defer self.gpa.free(old);
        const args = try self.gpa.dupe(Ref, spec.args);
        defer self.gpa.free(args);
        const tys = try self.gpa.dupe(TyId, spec.tys);
        defer self.gpa.free(tys);
        const aux = try self.gpa.dupe(u32, spec.aux);
        defer self.gpa.free(aux);
        const before = try match.inversions(self.gpa, self.store, self.types, null, sw);
        const arms = try self.gpa.alloc(RegionId, old.len);
        defer self.gpa.free(arms);
        const results = try self.gpa.alloc(Ref, old.len);
        defer self.gpa.free(results);
        const values = try self.gpa.alloc(Ref, old.len);
        defer self.gpa.free(values);
        const op_args = try self.gpa.dupe(Ref, args);
        defer self.gpa.free(op_args);
        // The op built in an arm reads no switch output alone.
        const saved = self.sole_reads;
        self.sole_reads = &.{};
        defer self.sole_reads = saved;
        for (old, arms, results, values, 0..) |r, *arm, *res, *v, i| {
            arm.* = try self.openArmAt(scrutinee, keys, @intCast(i));
            v.* = try self.available(self.armValue(r).?);
            op_args[j] = v.*;
            res.* = try self.armOp(.{ .op = spec.op, .payload = spec.payload, .args = op_args, .tys = tys, .aux = aux }, j, v.*);
            try self.close(.{ .value = &.{res.*} });
        }
        var others: std.ArrayList(Ref) = .empty;
        defer others.deinit(self.gpa);
        for (args, 0..) |a, k| if (k != j) try others.append(self.gpa, a);
        const same_others = try self.gpa.alloc([]const Ref, old.len);
        defer self.gpa.free(same_others);
        @memset(same_others, others.items);
        if (!try self.sinkFolds(results, values, same_others, &.{})) return null;
        if (try match.armInversions(self.gpa, self.store, self.types, null, self.current(), scrutinee, arms) > before) return null;
        if (try self.endsArmInverted(scrutinee)) return null;
        self.algorithmFired(.sink_op);
        return try self.switchOn(scrutinee, arms, &.{}, tys, keys);
    }

    // N13v over an `And` or `Or` whose first operand, or the value of a
    // later operand region, is the output of a switch `S`. The operands
    // after that one move into the arms of `S`, inside that operand's own
    // region, so no operand runs earlier or more often than it did. The
    // operands before it stay where they are. The mirrors read `S` first:
    // N7d's (`sinkMergedOperands`) where `S` is a merged switch, and N13x's
    // where the operand is `f(w, S)` (`sinkHoistedOperands`).
    fn sinkConnective(self: *Builder, spec: NodeSpec) Allocator.Error!?Ref {
        // The last operand has no later operand to move: the switch is
        // already its value.
        for (0..spec.regions.len) |j| {
            const at = if (j == 0) self.current() else spec.regions[j - 1];
            const v = if (j == 0) spec.args[0] else self.armValue(at) orelse continue;
            if (self.sinkSwitch(v, at)) |sw| {
                if (try self.sinkMergedOperands(spec, sw, j)) |r| return r;
                if (try self.sinkOperands(spec, sw, j, null)) |r| return r;
            } else if (try self.sinkHoistedOperands(spec, j, v, at)) |r| return r;
        }
        return null;
    }

    // N13v over operand `j` of the `And` or `Or` of `spec`: operand 0 is
    // its first operand, operand `j` > 0 the value of `spec.regions[j - 1]`.
    // With `form`, the operand is `f(w, S)` and arm `i` holds `f(w, a_i)`
    // (N13v's N13x mirror); arm `i`'s own value stays `a_i`.
    fn sinkOperands(self: *Builder, spec: NodeSpec, sw: NodeId, j: usize, form: ?*HoistForm) Allocator.Error!?Ref {
        const op = spec.op;
        const first = spec.args[0];
        const regions = try self.gpa.dupe(RegionId, spec.regions);
        defer self.gpa.free(regions);
        const later = regions[j..];
        const n = self.store.node(sw);
        const keys = try self.gpa.dupe(u32, self.store.wordSlice(n.aux));
        defer self.gpa.free(keys);
        const old = try self.gpa.dupe(RegionId, self.store.regionSlice(n.regions));
        defer self.gpa.free(old);
        const old_scrutinee = self.store.refSlice(n.args)[0];
        const before = try match.inversions(self.gpa, self.store, self.types, null, sw);
        const saved = self.sole_reads;
        self.sole_reads = &.{};
        defer self.sole_reads = saved;
        // Operand `j` > 0 is rebuilt in a new operand region, opened as the
        // rebuild opens every operand region.
        const own: ?RegionId = if (j == 0) null else try self.openOperand(&.{first}, op);
        const scrutinee = try self.available(old_scrutinee);
        if (form) |h| for (h.args, 0..) |*a, k| if (k != h.j) {
            a.* = try self.available(a.*);
        };
        const arms = try self.gpa.alloc(RegionId, old.len);
        defer self.gpa.free(arms);
        const results = try self.gpa.alloc(Ref, old.len);
        defer self.gpa.free(results);
        const values = try self.gpa.alloc(Ref, old.len);
        defer self.gpa.free(values);
        const copies = try self.gpa.alloc(Ref, old.len * later.len);
        defer self.gpa.free(copies);
        for (old, arms, results, values, 0..) |r, *arm, *res, *v, i| {
            arm.* = try self.openArmAt(scrutinee, keys, @intCast(i));
            v.* = try self.available(self.armValue(r).?);
            const operand = if (form) |h| try self.buildHoisted(h.*, v.*) else v.*;
            res.* = try self.connectiveArm(op, operand, later, copies[i * later.len ..][0..later.len]);
            try self.close(.{ .value = &.{res.*} });
        }
        const per_arm = try self.gpa.alloc([]const Ref, old.len);
        defer self.gpa.free(per_arm);
        for (per_arm, 0..) |*o, i| o.* = copies[i * later.len ..][0..later.len];
        const folds = try self.sinkFolds(results, values, per_arm, &.{});
        const inverted = try match.armInversions(self.gpa, self.store, self.types, null, self.current(), scrutinee, arms) > before or (own == null and try self.endsArmInverted(scrutinee));
        if (!folds or inverted) {
            // The opened operand region is abandoned with the arms.
            if (own != null) try self.close(.{ .value = &.{try self.litBool(false)} });
            return null;
        }
        self.algorithmFired(if (form == null) .sink_op else .sink_hoisted);
        const sunk = try self.switchOn(scrutinee, arms, &.{}, &.{try self.types.boolTy()}, keys);
        return try self.connectiveAround(spec, j, own, sunk);
    }

    // `op(v, later...)` built in the current region, each later operand
    // copied into a new operand region; `copies` gets the copies.
    fn connectiveArm(self: *Builder, op: Op, v: Ref, later: []const RegionId, copies: []Ref) Allocator.Error!Ref {
        const new_ops = try self.gpa.alloc(RegionId, later.len);
        defer self.gpa.free(new_ops);
        for (later, new_ops, copies) |l, *new, *c| {
            new.* = try self.openOperand(&.{v}, op);
            c.* = try self.available(self.armValue(l).?);
            try self.close(.{ .value = &.{c.*} });
        }
        return self.make(.{ .op = op, .args = &.{v}, .tys = &.{try self.types.boolTy()}, .regions = new_ops });
    }

    // The connective of `spec` over the sunk switch of operand `j`: the
    // switch itself for operand 0; else `own`, the operand region opened for
    // it, closed over the switch, after the operands before it.
    fn connectiveAround(self: *Builder, spec: NodeSpec, j: usize, own: ?RegionId, sunk: Ref) Allocator.Error!Ref {
        const r = own orelse return sunk;
        try self.close(.{ .value = &.{sunk} });
        const kept = try self.gpa.alloc(RegionId, j);
        defer self.gpa.free(kept);
        @memcpy(kept[0 .. j - 1], spec.regions[0 .. j - 1]);
        kept[j - 1] = r;
        return self.make(.{ .op = spec.op, .args = &.{spec.args[0]}, .tys = &.{try self.types.boolTy()}, .regions = kept });
    }

    // N13v's N13x mirror over operand `j` of an `And` or `Or`, the value
    // `x` standing in region `at`: `x` is `f(w, S)` of an op N13x hoists,
    // which only the connective reads, whose operand `S` is the output of a
    // switch only `f` reads. The operands after `x` move into the arms of
    // `S` with `f`, as `sinkOperands` moves them into a switch, over the
    // form N13x gives (`hoistForm`, `buildHoisted`). N13x's condition over
    // the scrutinee holds (`hoistSound`).
    fn sinkHoistedOperands(self: *Builder, spec: NodeSpec, j: usize, x: Ref, at: RegionId) Allocator.Error!?Ref {
        if (!self.algorithmOn(.sink_hoisted)) return null;
        if (x.kind != .node or x.output != 0 or !self.readsAlone(x)) return null;
        const fnode = self.store.node(x.nodeId());
        if (fnode.region != at or fnode.tys.len != 1 or !hoistsOp(fnode)) return null;
        const fargs = try self.gpa.dupe(Ref, self.store.refSlice(fnode.args));
        defer self.gpa.free(fargs);
        for (fargs, 0..) |y, k| {
            const sw = self.sinkSwitch(y, at) orelse continue;
            if (std.mem.count(Ref, fargs, &.{y}) != 1) continue;
            var form = try self.hoistForm(x.nodeId(), k);
            defer form.deinit(self.gpa);
            if (!try self.hoistSound(form, self.store.refSlice(self.store.node(sw).args)[0])) continue;
            if (try self.sinkOperands(spec, sw, j, &form)) |r| return r;
        }
        return null;
    }

    // N13v's N7d mirror over operand `j` of an `And` or `Or`, the output of
    // the merged switch `sw`: `sinkMerged` with the later operands moved
    // into the outer arms, as `sinkOperands` moves them.
    fn sinkMergedOperands(self: *Builder, spec: NodeSpec, sw: NodeId, j: usize) Allocator.Error!?Ref {
        if (!self.algorithmOn(.sink_merged)) return null;
        const splits = self.mergeSplits(sw) orelse return null;
        const regions = try self.gpa.dupe(RegionId, spec.regions);
        defer self.gpa.free(regions);
        const before = try match.inversions(self.gpa, self.store, self.types, null, sw);
        const saved = self.sole_reads;
        self.sole_reads = &.{};
        defer self.sole_reads = saved;
        for (table.rules) |rule| {
            if (!table.mergeRow(rule)) continue;
            var split: u32 = 1;
            while (split <= splits) : (split += 1) {
                const m = self.readMerge(rule, sw, split) orelse continue;
                const own: ?RegionId = if (j == 0) null else try self.openOperand(&.{spec.args[0]}, spec.op);
                var nested = try self.buildNested(m, .{ .connective = .{ .op = spec.op, .later = regions[j..] } });
                defer nested.deinit(self.gpa);
                const holds = blk: {
                    const counted = try self.innerFolds(&nested, nested.others, true) orelse break :blk false;
                    if (!try self.sinkFolds(&nested.results, &nested.values, &nested.others, &counted)) break :blk false;
                    if (try match.armInversions(self.gpa, self.store, self.types, null, self.current(), nested.scrutinee, &nested.arms) > before) break :blk false;
                    break :blk own != null or !try self.endsArmInverted(nested.scrutinee);
                };
                if (!holds) {
                    // The opened operand region is abandoned with the arms.
                    if (own != null) try self.close(.{ .value = &.{try self.litBool(false)} });
                    continue;
                }
                self.algorithmFired(.sink_merged);
                const sunk = try self.switchOn(nested.scrutinee, &nested.arms, &.{}, &.{try self.types.boolTy()}, nested.keys());
                return try self.connectiveAround(spec, j, own, sunk);
            }
        }
        return null;
    }

    // Whether a switch on `q` that ended the current region would be a test
    // out of order in the switch the region is an arm of. The op N13v sinks
    // may end the arm, and the sunk form is a switch where the op was not, so
    // N13v refuses it there whether or not the op ends the arm (5.3,
    // `unhoisted_tests`).
    fn endsArmInverted(self: *Builder, q: Ref) Allocator.Error!bool {
        const here = self.current();
        const region = self.store.region(here);
        if (region.kind != .arm) return false;
        var i = self.facts.items.len;
        const p = while (i > 0) {
            i -= 1;
            const f = self.facts.items[i];
            if (f.region == here and f.isTest()) break f.ref;
        } else return false;
        return match.invertsArm(self.gpa, self.store, self.types, region.parent, p, q);
    }

    // The op N13v builds in an arm over the arm's operand `spec.args[j]`,
    // whose own arm value is `v`. Its fold test reads the other operands in
    // the arm's view (opswitch design 16.5, `armView`): built over those
    // views, the op stays only where it folded to a literal or to a value
    // of `v`, so no view of another operand stays. Anywhere else the op is
    // built over the other operands as they were built, the view of a value
    // the arm reads (normal-form 3.0).
    fn armOp(self: *Builder, spec: NodeSpec, j: usize, v: Ref) Allocator.Error!Ref {
        if (self.algorithmOn(.sink_view)) {
            const args = try self.gpa.dupe(Ref, spec.args);
            defer self.gpa.free(args);
            var viewed = false;
            for (args, 0..) |*a, k| if (k != j) {
                const w = try self.armView(a.*);
                viewed = viewed or w != a.*;
                a.* = w;
            };
            if (viewed) {
                var with_views = spec;
                with_views.args = args;
                const r = try self.make(with_views);
                if (self.nodeOf(r)) |nd| if (nd.op == .lit) return r;
                if (try self.inCone(r, &.{v})) return r;
            }
        }
        return self.make(spec);
    }

    // A value `w` the current arm can read, rebuilt here by its own
    // constructor under the arm's facts, as a copy of a value the arm cannot
    // read is (`copyNode`). Only `w`'s own node is rebuilt; what it reads is
    // read as built. `w` itself where it stands in this region or is no
    // single-output node.
    fn armView(self: *Builder, w: Ref) Allocator.Error!Ref {
        if (w.kind != .node or w.output != 0) return w;
        const nd = self.store.node(w.nodeId());
        if (nd.region == self.current() or nd.tys.len != 1) return w;
        return self.copyNode(w.nodeId());
    }

    // N13v's fold condition over the op built in each arm: `results[i]`,
    // built over `values[i]`, the value of arm `i`, and `others[i]`, the
    // other operands as arm `i` reads them. A result folded when it is a
    // literal, a value in the cone of the other operands, or a value in the
    // cone of the arm's value; anything else, a node hash-consing found
    // elsewhere included, keeps the op. At most one arm keeps it. When one
    // does, every other arm is a literal or a value of its own arm's value,
    // so the other operands are read once, as before. When none does, at
    // most one arm is a value of the other operands, for the same reason.
    // An arm `i` with `counted[i]` set folded by M1' of the N7d mirror
    // (`continueFolds`).
    fn sinkFolds(self: *Builder, results: []const Ref, values: []const Ref, others: []const []const Ref, counted: []const bool) Allocator.Error!bool {
        var kept: u32 = 0;
        var read_others: u32 = 0;
        for (results, values, others, 0..) |r, v, o, i| {
            if (i < counted.len and counted[i]) continue;
            if (self.nodeOf(r)) |nd| if (nd.op == .lit) continue;
            if (try self.inCone(r, o)) {
                read_others += 1;
                continue;
            }
            if (try self.inCone(r, &.{v})) continue;
            kept += 1;
        }
        if (kept > 1) return false;
        if (kept == 1) return read_others == 0;
        return read_others <= 1;
    }

    // Whether `target` is one of `roots` or a value they read, through
    // operands and the ends of the regions they own.
    fn inCone(self: *Builder, target: Ref, roots: []const Ref) Allocator.Error!bool {
        var seen: collections.DenseMapUnmanaged(NodeId, void) = .empty;
        defer seen.deinit(self.gpa);
        var stack: std.ArrayList(Ref) = .empty;
        defer stack.deinit(self.gpa);
        try stack.appendSlice(self.gpa, roots);
        while (stack.pop()) |r| {
            if (r == target) return true;
            if (r.kind != .node) continue;
            if ((try seen.getOrPut(self.gpa, r.nodeId())).found_existing) continue;
            const nd = self.store.node(r.nodeId());
            try stack.appendSlice(self.gpa, self.store.refSlice(nd.args));
            for (self.store.regionSlice(nd.regions)) |sub| try self.pushEnd(&stack, sub);
        }
        return false;
    }

    /// A value that the reading of a merged switch binds to a pattern
    /// variable of an N7d merge row (`readMerge`).
    const MergedVal = union(enum) {
        /// This value.
        ref: Ref,
        /// The negation of this value, built as `table.Tmpl.negation` builds it.
        negated: Ref,
        /// Operands `lo` to `hi` of the merged switch's `And` or `Or`
        /// scrutinee, as one `And` or `Or`. Operand 0 is the first operand,
        /// operand `i` the value of operand region `i - 1`.
        run: struct { lo: u32, hi: u32 },
        /// The key of a literal switch, which no node holds.
        key: LitId,
    };

    /// A merged switch read through one N7d merge row: what the row's result
    /// binds when it is read as a pattern. The row's argument pattern then
    /// builds the nested switches that the row merges (`buildNested`).
    const MergeReading = struct {
        rule: table.Rule,
        /// The merged switch.
        sw: NodeId,
        vals: [16]?MergedVal = @splat(null),
        regions: [4]?RegionId = @splat(null),
        owners: [4]?prims.Owner = @splat(null),
    };

    // The reading of the switch `sw` through the merge row `rule`
    // (`table.mergeRow`): the row's result read as a pattern. An `And` or
    // `Or` scrutinee of `n` operands has the splits 1 to `n - 1`: the first
    // `split` operands bind the first operand of the result's connective,
    // and the rest the second. Any other scrutinee has split 1 only. Null
    // when the result does not match at this split.
    fn readMerge(self: *const Builder, rule: table.Rule, sw: NodeId, split: u32) ?MergeReading {
        const res = rule.result.bool_switch;
        const n = self.store.node(sw);
        const q = self.store.refSlice(n.args)[0];
        if (!polarity.isBoolSwitch(self.types, self.store.refTy(self.row, q), n.payload, n.regions.len, n.tys.len, n.aux.len)) return null;
        for (self.store.regionSlice(n.regions)) |r| if (self.armValue(r) == null) return null;
        var m: MergeReading = .{ .rule = rule, .sw = sw };
        for (res.arms, self.store.regionSlice(n.regions)) |a, r| switch (a) {
            .region => |k| m.regions[k] = r,
            .value => unreachable, // test "every N7d merge row reads back to its nested switches" keeps merge rows within the forms read here
        };
        switch (res.scrutinee.*) {
            .and_, .or_ => |ops| {
                const qn = self.nodeOf(q) orelse return null;
                if (qn.op != (if (res.scrutinee.* == .and_) Op.and_ else Op.or_)) return null;
                const count: u32 = 1 + qn.regions.len;
                if (split >= count) return null;
                if (std.debug.runtime_safety and ops.len != 2)
                    @import("base").invariant("reify builder: an N7d merge row's connective has two operands", .{});
                for (ops, [_][2]u32{ .{ 0, split }, .{ split, count } }) |o, run| switch (o) {
                    .value => |t| if (!self.readRun(t.*, qn, run[0], run[1], &m)) return null,
                    .region, .rest, .negated_rest => unreachable, // test "every N7d merge row reads back to its nested switches" keeps merge rows within the forms read here
                };
            },
            .var_, .prim, .bool_switch, .region_value, .lit_bool, .lit_int, .folded, .folded_pair, .rest, .negation, .lit_switch => if (split != 1 or !self.readTmpl(res.scrutinee.*, q, &m)) return null,
        }
        // A mirror row's literal switch is keyed by a literal of an owner
        // that a literal switch can key, as the row's pattern requires.
        if (!self.keysAreLits(m, rule.args[0])) return null;
        for (rule.conds) |c| switch (c) {
            .key_owner => |o| if (m.owners[o]) |owner| if (owner.int() == null and owner != .str) return null,
            // Whether the regions can move decides whether N7d merges, not
            // what a merged switch reads back as.
            .movable => {},
            .int_owner, .not_float_owner, .is_lit, .speculatable, .nonzero_lit, .movable_rest, .speculatable_rest, .polarity_flips, .folds, .folds_pair, .same_ty, .value_bool_switch, .not_lit => unreachable, // test "every N7d merge row reads back to its nested switches" keeps merge rows within the forms read here
        };
        return m;
    }

    // Whether every key variable of the literal switches in pattern `p` is
    // bound to a literal.
    fn keysAreLits(self: *const Builder, m: MergeReading, p: table.Pat) bool {
        const sp = switchPat(p);
        if (sp.key) |k| switch (m.vals[k].?) {
            .key => {},
            .ref => |r| if (self.nodeOf(r)) |nd| {
                if (nd.op != .lit) return false;
            } else return false,
            .negated, .run => return false,
        };
        for (sp.arms) |a| switch (a) {
            .value => |inner| if (!self.keysAreLits(m, inner.*)) return false,
            .lit, .region => {},
        };
        return true;
    }

    // Operand `i` of the `And` or `Or` node `q`: its first operand, or the
    // value of operand region `i - 1`.
    fn operandOf(self: *const Builder, q: ir.Node, i: u32) Ref {
        if (i == 0) return self.store.refSlice(q.args)[0];
        return self.armValue(self.store.regionSlice(q.regions)[i - 1]).?;
    }

    // Template `t` of a merge row's connective read over operands `lo` to
    // `hi` of `q`.
    fn readRun(self: *const Builder, t: table.Tmpl, q: ir.Node, lo: u32, hi: u32, m: *MergeReading) bool {
        if (t == .var_) {
            m.vals[t.var_] = .{ .run = .{ .lo = lo, .hi = hi } };
            return true;
        }
        return hi - lo == 1 and self.readTmpl(t, self.operandOf(q, lo), m);
    }

    // Template `t` of a merge row's result read as a pattern over `ref`.
    fn readTmpl(self: *const Builder, t: table.Tmpl, ref: Ref, m: *MergeReading) bool {
        switch (t) {
            .var_ => |k| m.vals[k] = .{ .ref = ref },
            .negation => |v| switch (v.*) {
                .var_ => |k| m.vals[k] = .{ .negated = ref },
                .prim, .bool_switch, .and_, .or_, .region_value, .lit_bool, .lit_int, .folded, .folded_pair, .rest, .negation, .lit_switch => return self.readTmpl(v.*, self.negated(ref) orelse return false, m),
            },
            .prim => |pp| {
                const nd = self.nodeOf(ref) orelse return false;
                if (nd.op != .prim) return false;
                const p = prims.lookup(ir.PrimId.of(nd.payload)) orelse return false;
                if (p.method != pp.method) return false;
                switch (pp.owner) {
                    .fixed => |o| if (o != p.owner) return false,
                    .bind => |o| if (m.owners[o]) |owner| {
                        if (owner != p.owner) return false;
                    } else {
                        m.owners[o] = p.owner;
                    },
                }
                const args = self.store.refSlice(nd.args);
                if (args.len != pp.args.len) return false;
                for (pp.args, args) |sub, a| if (!self.readTmpl(sub, a, m)) return false;
            },
            .bool_switch => |bs| {
                const nd = self.nodeOf(ref) orelse return false;
                if (nd.op != .switch_) return false;
                const s = self.store.refSlice(nd.args)[0];
                if (!polarity.isBoolSwitch(self.types, self.store.refTy(self.row, s), nd.payload, nd.regions.len, nd.tys.len, nd.aux.len)) return false;
                const arms = polarity.boolArms(self.store, self.types, nd) orelse return false;
                if (!self.readTmpl(bs.scrutinee.*, s, m)) return false;
                for (bs.arms, arms) |a, r| switch (a) {
                    .value => |v| if (!self.readTmpl(v.*, self.armValue(r).?, m)) return false,
                    .region => unreachable, // test "every N7d merge row reads back to its nested switches" keeps merge rows within the forms read here
                };
            },
            .lit_switch => |ls| {
                const nd = self.nodeOf(ref) orelse return false;
                if (nd.op != .switch_ or nd.aux.len != 1) return false;
                const arms = polarity.boolArms(self.store, self.types, nd) orelse return false;
                if (!self.readTmpl(ls.scrutinee.*, self.store.refSlice(nd.args)[0], m)) return false;
                switch (ls.key.*) {
                    .var_ => |k| m.vals[k] = .{ .key = LitId.of(self.store.wordSlice(nd.aux)[0]) },
                    .prim, .bool_switch, .and_, .or_, .region_value, .lit_bool, .lit_int, .folded, .folded_pair, .rest, .negation, .lit_switch => unreachable, // test "every N7d merge row reads back to its nested switches" keeps merge rows within the forms read here
                }
                for (ls.arms, arms) |a, r| switch (a) {
                    .value => |v| if (!self.readTmpl(v.*, self.armValue(r).?, m)) return false,
                    .region => unreachable, // test "every N7d merge row reads back to its nested switches" keeps merge rows within the forms read here
                };
            },
            .and_, .or_, .region_value, .lit_bool, .lit_int, .folded, .folded_pair, .rest => unreachable, // test "every N7d merge row reads back to its nested switches" keeps merge rows within the forms read here
        }
        return true;
    }

    // The value a merge reading binds to variable `k`, built in the current region.
    fn mergedValue(self: *Builder, m: MergeReading, k: table.Var) Allocator.Error!Ref {
        switch (m.vals[k].?) {
            .ref => |r| return self.available(r),
            .negated => |r| return self.negationOf(try self.available(r)),
            .key => |l| return self.make(.{ .op = .lit, .payload = l.index(), .tys = &.{self.store.lit(l).ty} }),
            .run => |run| {
                const q = self.store.refSlice(self.store.node(m.sw).args)[0];
                const qn = self.nodeOf(q).?;
                const first = try self.available(self.operandOf(qn, run.lo));
                if (run.hi - run.lo == 1) return first;
                const later = try self.gpa.dupe(RegionId, self.store.regionSlice(qn.regions)[run.lo .. run.hi - 1]);
                defer self.gpa.free(later);
                const regions = try self.gpa.alloc(RegionId, later.len);
                defer self.gpa.free(regions);
                for (later, regions) |l, *r| {
                    r.* = try self.openOperand(&.{first}, qn.op);
                    const v = try self.available(self.armValue(l).?);
                    try self.close(.{ .value = &.{v} });
                }
                return if (qn.op == .and_) self.andOf(first, regions) else self.orOf(first, regions);
            },
        }
    }

    // The literal key a merge reading binds to variable `k`: a key of a
    // literal switch, or a literal node of an `is_eq`.
    fn mergedKey(self: *const Builder, m: MergeReading, k: table.Var) u32 {
        return switch (m.vals[k].?) {
            .key => |l| l.index(),
            .ref => |r| self.nodeOf(r).?.payload,
            .negated, .run => unreachable, // a mirror row's key variable is read from a key or an is_eq literal operand
        };
    }

    /// The op that N13v's N7d mirror builds over each arm of the nested
    /// switches: `spec` with operand `j` replaced, or an `And` or `Or` over
    /// the arm's value and copies of the operand regions `later`.
    const ArmOp = union(enum) {
        prim: struct { spec: NodeSpec, j: usize },
        connective: struct { op: Op, later: []const RegionId },
    };

    // Whether the op of an `ArmOp` has a `Bool` result, the ops M1' reads.
    fn armOpBool(self: *const Builder, op: ArmOp) bool {
        return switch (op) {
            .prim => |po| self.types.get(po.spec.tys[0]) == .bool_,
            .connective => true,
        };
    }

    /// The nested switches of a merge reading, built in the current region:
    /// the outer switch's scrutinee, key and closed arms. Per arm: its value,
    /// what the arm ends in (the op over the value, or the value when no op
    /// is given), whether the value is an inner switch, and the values of
    /// the arms of the merged switch that no outer arm holds, as that arm
    /// reads them.
    const Nested = struct {
        scrutinee: Ref,
        key: ?u32,
        arms: [2]RegionId,
        values: [2]Ref,
        results: [2]Ref,
        inner: [2]bool,
        only_inner: [2][4]?Ref,
        /// The scrutinee of the inner switch of an arm that holds one.
        inner_scrutinee: [2]?Ref,
        /// For a connective op, the copies of the later operands each arm
        /// reads (`copies` holds them).
        others: [2][]const Ref,
        copies: ?[]Ref,

        fn keys(self: *const Nested) []const u32 {
            return if (self.key) |*k| k[0..1] else &.{};
        }

        fn deinit(self: *Nested, gpa: Allocator) void {
            if (self.copies) |c| gpa.free(c);
        }
    };

    /// A switch pattern of a merge row: its scrutinee variable, the key
    /// variable of a literal switch, and its arms in arm order (a literal
    /// switch's keyed arm first).
    const SwitchPat = struct { scrutinee: table.Var, key: ?table.Var, arms: [2]table.Arm };

    fn switchPat(p: table.Pat) SwitchPat {
        return switch (p) {
            .bool_switch => |bs| .{ .scrutinee = patVar(bs.scrutinee.*), .key = null, .arms = bs.arms },
            .lit_switch => |ls| .{ .scrutinee = patVar(ls.scrutinee.*), .key = patVar(ls.key.*), .arms = ls.arms },
            .any, .lit_bool, .lit_int, .prim, .op, .component, .connective, .same_arms, .tag_arm, .rest, .identity, .absorbing => unreachable, // test "every N7d merge row reads back to its nested switches" keeps merge rows within the forms read here
        };
    }

    // The variable of a merge row's switch scrutinee or key pattern.
    fn patVar(p: table.Pat) table.Var {
        return switch (p) {
            .any => |k| k,
            .lit_bool, .lit_int, .prim, .op, .component, .bool_switch, .connective, .same_arms, .tag_arm, .rest, .identity, .absorbing, .lit_switch => unreachable, // test "every N7d merge row reads back to its nested switches" keeps merge rows within the forms read here
        };
    }

    // Open arm `i` of the switch of pattern `sp` on `s`.
    fn openPatArm(self: *Builder, sp: SwitchPat, s: Ref, keys: []const u32, i: u32) Allocator.Error!RegionId {
        return if (sp.key == null) self.openArm(s, i) else self.openLitArm(s, keys, i);
    }

    // The nested switches that the row of reading `m` merges, built from
    // the row's argument pattern, with `op` over each outer arm.
    fn buildNested(self: *Builder, m: MergeReading, op: ?ArmOp) Allocator.Error!Nested {
        const sp = switchPat(m.rule.args[0]);
        const ty = self.store.tySlice(self.store.node(m.sw).tys)[0];
        // The arms of the merged switch that an outer arm holds itself.
        var outer: [4]bool = @splat(false);
        for (sp.arms) |a| switch (a) {
            .region => |k| outer[k] = true,
            .lit, .value => {},
        };
        var out: Nested = undefined;
        out.scrutinee = try self.mergedValue(m, sp.scrutinee);
        out.key = if (sp.key) |k| self.mergedKey(m, k) else null;
        out.inner_scrutinee = @splat(null);
        out.others = @splat(&.{});
        out.copies = if (op) |o| switch (o) {
            .connective => |c| try self.gpa.alloc(Ref, 2 * c.later.len),
            .prim => null,
        } else null;
        errdefer out.deinit(self.gpa);
        for (sp.arms, &out.arms, &out.values, &out.results, &out.inner, &out.only_inner, &out.inner_scrutinee, 0..) |a, *arm, *v, *res, *inner, *only, *inner_s, i| {
            arm.* = try self.openPatArm(sp, out.scrutinee, out.keys(), @intCast(i));
            only.* = @splat(null);
            switch (a) {
                .region => |k| {
                    v.* = try self.available(self.armValue(m.regions[k].?).?);
                    inner.* = false;
                },
                .value => |p| {
                    var s: Ref = undefined;
                    v.* = try self.innerSwitch(m, p.*, ty, &s);
                    inner_s.* = s;
                    inner.* = true;
                    for (m.regions, outer, only) |r, held, *o| if (r != null and !held) {
                        o.* = try self.available(self.armValue(r.?).?);
                    };
                },
                .lit => unreachable, // test "every N7d merge row reads back to its nested switches" keeps merge rows within the forms read here
            }
            // M1'a: for a `Bool` result, the op over an inner switch is its
            // only reader, so plain N13v can sink it into the inner arms.
            const inner_reads = [_]Ref{v.*};
            const outer_reads = self.sole_reads;
            if (inner.* and op != null and armOpBool(self, op.?)) self.sole_reads = &inner_reads;
            defer self.sole_reads = outer_reads;
            res.* = if (op) |o| switch (o) {
                .prim => |po| blk: {
                    const args = try self.gpa.dupe(Ref, po.spec.args);
                    defer self.gpa.free(args);
                    args[po.j] = v.*;
                    break :blk try self.armOp(.{ .op = po.spec.op, .payload = po.spec.payload, .args = args, .tys = po.spec.tys, .aux = po.spec.aux }, po.j, v.*);
                },
                .connective => |c| blk: {
                    const mine = out.copies.?[i * c.later.len ..][0..c.later.len];
                    out.others[i] = mine;
                    break :blk try self.connectiveArm(c.op, v.*, c.later, mine);
                },
            } else v.*;
            try self.close(.{ .value = &.{res.*} });
        }
        return out;
    }

    // An inner switch of a merge row's argument pattern, whose arms are
    // arms of the merged switch, copied here.
    fn innerSwitch(self: *Builder, m: MergeReading, p: table.Pat, ty: TyId, scrutinee: *Ref) Allocator.Error!Ref {
        const sp = switchPat(p);
        const s = try self.mergedValue(m, sp.scrutinee);
        scrutinee.* = s;
        const key: [1]u32 = .{if (sp.key) |k| self.mergedKey(m, k) else 0};
        const keys: []const u32 = if (sp.key == null) &.{} else &key;
        var arms: [2]RegionId = undefined;
        for (sp.arms, &arms, 0..) |a, *arm, i| {
            arm.* = try self.openPatArm(sp, s, keys, @intCast(i));
            switch (a) {
                .region => |k| try self.fillFrom(m.regions[k].?),
                .lit, .value => unreachable, // test "every N7d merge row reads back to its nested switches" keeps merge rows within the forms read here
            }
        }
        return self.switchOn(s, &arms, &.{}, &.{ty}, keys);
    }

    // N13v's N7d mirror (normal-form 3.13): N13v over a switch `sw` on an
    // `And`, an `Or` or a `Bool` switch reads `sw` through each N7d merge
    // row, at each split, as the nested switches the row merges
    // (`readMerge`, `buildNested`), and moves the op into the arms of the
    // outer switch. So the op meets the inner switch where the nested form
    // has it, as N13v on the nested form would. Each arm that holds an inner
    // switch must end in a literal or a value of a merged arm that only the
    // inner switches reach (M1), so no inner switch stays; N13v's own
    // conditions hold over the outer arms. The first reading that passes
    // wins.
    fn sinkMerged(self: *Builder, spec: NodeSpec, sw: NodeId, j: usize) Allocator.Error!?Ref {
        if (!self.algorithmOn(.sink_merged)) return null;
        const splits = self.mergeSplits(sw) orelse return null;
        const args = try self.gpa.dupe(Ref, spec.args);
        defer self.gpa.free(args);
        const tys = try self.gpa.dupe(TyId, spec.tys);
        defer self.gpa.free(tys);
        const aux = try self.gpa.dupe(u32, spec.aux);
        defer self.gpa.free(aux);
        const op: ArmOp = .{ .prim = .{ .spec = .{ .op = spec.op, .payload = spec.payload, .args = args, .tys = tys, .aux = aux }, .j = j } };
        const bool_result = self.types.get(tys[0]) == .bool_;
        var others: std.ArrayList(Ref) = .empty;
        defer others.deinit(self.gpa);
        for (args, 0..) |a, k| if (k != j) try others.append(self.gpa, a);
        const before = try match.inversions(self.gpa, self.store, self.types, null, sw);
        // The op built in an arm reads no switch output alone.
        const saved = self.sole_reads;
        self.sole_reads = &.{};
        defer self.sole_reads = saved;
        for (table.rules) |rule| {
            if (!table.mergeRow(rule)) continue;
            var split: u32 = 1;
            while (split <= splits) : (split += 1) {
                const m = self.readMerge(rule, sw, split) orelse continue;
                var nested = try self.buildNested(m, op);
                defer nested.deinit(self.gpa);
                const counted = try self.innerFolds(&nested, .{ others.items, others.items }, bool_result) orelse continue;
                if (!try self.sinkFolds(&nested.results, &nested.values, &.{ others.items, others.items }, &counted)) continue;
                if (try match.armInversions(self.gpa, self.store, self.types, null, self.current(), nested.scrutinee, &nested.arms) > before) continue;
                if (try self.endsArmInverted(nested.scrutinee)) continue;
                self.algorithmFired(.sink_merged);
                return try self.switchOn(nested.scrutinee, &nested.arms, &.{}, tys, nested.keys());
            }
        }
        return null;
    }

    // The splits of the scrutinee of the merged switch `sw` that the N7d
    // merge rows read (`readMerge`): `n - 1` for an `And` or `Or` of `n`
    // operands, 1 for a `Bool` switch. Null for any other scrutinee.
    fn mergeSplits(self: *const Builder, sw: NodeId) ?u32 {
        const q = self.store.refSlice(self.store.node(sw).args)[0];
        const qn = self.nodeOf(q) orelse return null;
        return switch (qn.op) {
            .and_, .or_ => @intCast(qn.regions.len),
            .switch_ => 1,
            .lit, .crash, .derived, .record, .tuple, .list, .tag, .wrap, .closure, .field, .index, .payload, .elem, .opt_field, .unwrap, .prim, .call, .for_range, .for_list, .loop, .lambda, .apply => null,
        };
    }

    // M1 of N13v's N7d mirror: each outer arm whose value is an inner switch
    // ends in a literal or in a value of a merged arm that only the inner
    // switches reach, so the inner switch and its copy of a shared arm leave
    // the term. For a `Bool` result, M1' (`continueFolds`) also lets such an
    // arm end in N13o's connective over the inner scrutinee; the arms it
    // lets through are set in the result, which `sinkFolds` counts as
    // folded. Null when an arm fails both.
    fn innerFolds(self: *Builder, n: *const Nested, others: [2][]const Ref, bool_result: bool) Allocator.Error!?[2]bool {
        var counted: [2]bool = @splat(false);
        for (n.results, n.inner, n.only_inner, n.inner_scrutinee, others, &counted) |r, inner, only, rs, o, *c| {
            if (!inner) continue;
            if (self.nodeOf(r)) |nd| if (nd.op == .lit) continue;
            var roots: [4]Ref = undefined;
            var len: usize = 0;
            for (only) |x| if (x) |v| {
                roots[len] = v;
                len += 1;
            };
            if (try self.inCone(r, roots[0..len])) continue;
            if (bool_result and try self.continueFolds(r, rs.?, roots[0..len], o)) {
                c.* = true;
                continue;
            }
            return null;
        }
        // M1'c: the stop arm keeps the op. Where it folds too, plain N13v
        // over the merged switch reads both merged arms folded, so M1'
        // leaves it to N13v.
        if (std.mem.findScalar(bool, &counted, true) == null) return counted;
        for (n.results, n.values, n.inner, others) |r, v, inner, o| {
            if (inner) continue;
            if (self.nodeOf(r)) |nd| if (nd.op == .lit) return null;
            if (try self.inCone(r, o) or try self.inCone(r, &.{v})) return null;
        }
        return counted;
    }

    // M1' of N13v's N7d mirror (opswitch design 17.2), for a `Bool` result:
    // the arm that holds the inner switch on `r` ends in `r` (N13e) or in
    // `and_(r, v)` or `or_(r, v)` (N13o), with `v` a value of the merged arms
    // only the inner switch reaches (`roots`) and of no other operand. So the
    // op folded in both inner arms, the inner switch left, and no `Bool.not`
    // over `r` was added: each such form fails `args[0] == r`.
    fn continueFolds(self: *Builder, res: Ref, r: Ref, roots: []const Ref, others: []const Ref) Allocator.Error!bool {
        if (res == r) return true;
        if (res.output != 0) return false;
        const nd = self.nodeOf(res) orelse return false;
        if (nd.op != .and_ and nd.op != .or_) return false;
        if (self.store.refSlice(nd.args)[0] != r) return false;
        const ops = self.store.regionSlice(nd.regions);
        if (ops.len != 1) return false;
        const v = self.armValue(ops[0]) orelse return false;
        return try self.inCone(v, roots) and !try self.inCone(v, others);
    }

    // N13v over operand `j` of `spec`, the output of switch `sw`: through
    // the N7d mirror first, then over `sw` itself.
    fn sinkSwitchOp(self: *Builder, spec: NodeSpec, sw: NodeId, j: usize) Allocator.Error!?Ref {
        if (try self.sinkMerged(spec, sw, j)) |r| return r;
        return self.sinkInto(spec, sw, j);
    }

    // N13v's N13x mirror (normal-form 3.13): N13v over operand `jo` of
    // `spec`, a node `f(w, S)` of an op that N13x hoists (`hoistsOp`), which
    // only `spec` reads, whose operand at position `j` is the output of a
    // switch `S` that only `f` reads (the rebuild's `sole_reads` holds both).
    // N13x makes `f(w, S)` of `switch(s, f(w, a_i))`, so N13v reads it back
    // as that switch, through the same form (`hoistForm`, `buildHoisted`),
    // and moves the op into its arms with `f`. Every arm but at most one
    // ends in a literal or in a value of its own `a_i`, never of `w`, so `w`
    // is read once and no op is copied. The conditions of N13v and of N13x
    // over `s` hold.
    fn sinkHoisted(self: *Builder, spec: NodeSpec, jo: usize) Allocator.Error!?Ref {
        if (!self.algorithmOn(.sink_hoisted)) return null;
        const a = spec.args[jo];
        if (a.kind != .node or a.output != 0 or !self.readsAlone(a)) return null;
        if (std.mem.count(Ref, spec.args, &.{a}) != 1) return null;
        const fnode = self.store.node(a.nodeId());
        if (fnode.region != self.current() or fnode.tys.len != 1 or !hoistsOp(fnode)) return null;
        const fargs = try self.gpa.dupe(Ref, self.store.refSlice(fnode.args));
        defer self.gpa.free(fargs);
        for (fargs, 0..) |x, j| {
            const sw = self.sinkSwitch(x, self.current()) orelse continue;
            if (std.mem.count(Ref, fargs, &.{x}) != 1) continue;
            const s = self.store.refSlice(self.store.node(sw).args)[0];
            var form = try self.hoistForm(a.nodeId(), j);
            defer form.deinit(self.gpa);
            if (!try self.hoistSound(form, s)) continue;
            if (!injectiveOp(spec) and !try self.coneSpeculatable(s)) continue;
            if (try self.sinkThroughHoisted(spec, jo, form, sw)) |r| return r;
        }
        return null;
    }

    // The arms of `sinkHoisted`: in arm `i` of `sw`, the op over `f(w, a_i)`.
    fn sinkThroughHoisted(self: *Builder, spec: NodeSpec, jo: usize, form: HoistForm, sw: NodeId) Allocator.Error!?Ref {
        const n = self.store.node(sw);
        const scrutinee = self.store.refSlice(n.args)[0];
        const keys = try self.gpa.dupe(u32, self.store.wordSlice(n.aux));
        defer self.gpa.free(keys);
        const old = try self.gpa.dupe(RegionId, self.store.regionSlice(n.regions));
        defer self.gpa.free(old);
        const op_args = try self.gpa.dupe(Ref, spec.args);
        defer self.gpa.free(op_args);
        const tys = try self.gpa.dupe(TyId, spec.tys);
        defer self.gpa.free(tys);
        const aux = try self.gpa.dupe(u32, spec.aux);
        defer self.gpa.free(aux);
        const before = try match.inversions(self.gpa, self.store, self.types, null, sw);
        const arms = try self.gpa.alloc(RegionId, old.len);
        defer self.gpa.free(arms);
        // The op built in an arm reads no switch output alone.
        const saved = self.sole_reads;
        self.sole_reads = &.{};
        defer self.sole_reads = saved;
        var kept: u32 = 0;
        for (old, arms, 0..) |r, *arm, i| {
            arm.* = try self.openArmAt(scrutinee, keys, @intCast(i));
            const v = try self.available(self.armValue(r).?);
            op_args[jo] = try self.buildHoisted(form, v);
            const res = try self.armOp(.{ .op = spec.op, .payload = spec.payload, .args = op_args, .tys = tys, .aux = aux }, jo, v);
            try self.close(.{ .value = &.{res} });
            if (self.nodeOf(res)) |nd| if (nd.op == .lit) continue;
            if (try self.inCone(res, &.{v})) continue;
            kept += 1;
        }
        if (kept > 1) return null;
        if (try match.armInversions(self.gpa, self.store, self.types, null, self.current(), scrutinee, arms) > before) return null;
        if (try self.endsArmInverted(scrutinee)) return null;
        self.algorithmFired(.sink_hoisted);
        return try self.switchOn(scrutinee, arms, &.{}, tys, keys);
    }

    /// A literal switch with one key read as N13n's `Bool` switch on
    /// `is_eq(s, k)` (`keyTestOf`): the owner of `s`, `s`, the key, and the
    /// arms in `Bool` arm order, the `False` arm first.
    const KeyTest = struct { owner: prims.Owner, scrutinee: Ref, key: LitId, arms: [2]RegionId };

    // N13n's equation read backward, the one reading every N13n mirror of an
    // algorithm uses (N13v's in `sinkKeyTest`, N13y's in `paritySwitch`), as
    // the table's `/N13n` rows compose with the N13n row: a literal switch
    // on `s` with one key `k` is the `Bool` switch on `is_eq(s, k)` whose
    // `True` arm is the keyed arm and whose `False` arm is the default arm.
    // `s` is an integer or a `Str`, the owners N13n keys (`key_owner`). Null
    // for any other switch.
    fn keyTestOf(self: *const Builder, spec: NodeSpec) ?KeyTest {
        if (spec.op != .switch_ or spec.aux.len != 1 or spec.regions.len != spec.payload or spec.payload != 2) return null;
        const scrutinee = spec.args[0];
        const owner: prims.Owner = switch (self.types.get(self.store.refTy(self.row, scrutinee))) {
            .int => |t| .ofInt(t),
            .str => .str,
            .bool_, .float, .dec, .record, .tuple, .list, .tag_union, .nominal, .func, .opaque_, .recursive => return null,
        };
        return .{ .owner = owner, .scrutinee = scrutinee, .key = LitId.of(spec.aux[0]), .arms = .{ spec.regions[1], spec.regions[0] } };
    }

    // The test `is_eq(s, k)` of a key-test reading, built here.
    fn keyTestValue(self: *Builder, kt: KeyTest) Allocator.Error!Ref {
        const lit = try self.make(.{ .op = .lit, .payload = kt.key.index(), .tys = &.{self.store.lit(kt.key).ty} });
        return self.call(kt.owner, .is_eq, &.{ kt.scrutinee, lit });
    }

    // The N13n mirror of N13v (plan 3.7): a literal switch with one key `k`
    // on the output of a switch `S` that only it reads, and that its arms do
    // not read, is a `Bool` switch on `is_eq(S, k)`. N13v sinks the
    // comparison into the arms of `S`, when its conditions hold, and the
    // `Bool` switch is then built on what that gives, so N13n never sees
    // `is_eq(S, k)` again.
    fn sinkKeyTest(self: *Builder, spec: NodeSpec) Allocator.Error!?Ref {
        if (!self.algorithmOn(.sink_op) or spec.tys.len != 1) return null;
        const kt = self.keyTestOf(spec) orelse return null;
        const scrutinee = kt.scrutinee;
        const sw = self.sinkSwitch(scrutinee, self.current()) orelse return null;
        var free: std.ArrayList(Ref) = .empty;
        defer free.deinit(self.gpa);
        try self.freeRefs(spec.regions, &free);
        if (std.mem.findScalar(Ref, free.items, scrutinee) != null) return null;
        const id = prims.find(kt.owner, .is_eq).?;
        if (!prims.get(id).injective and !try self.coneSpeculatable(self.store.refSlice(self.store.node(sw).args)[0])) return null;
        const lit = try self.make(.{ .op = .lit, .payload = kt.key.index(), .tys = &.{self.store.lit(kt.key).ty} });
        const bool_ty = try self.types.boolTy();
        const test_spec: NodeSpec = .{ .op = .prim, .payload = id.index(), .args = &.{ scrutinee, lit }, .tys = &.{bool_ty} };
        const tys = try self.gpa.dupe(TyId, spec.tys);
        defer self.gpa.free(tys);
        const c = try self.sinkSwitchOp(test_spec, sw, 0) orelse return null;
        var bool_arms: [2]RegionId = undefined;
        for (&bool_arms, kt.arms, 0..) |*a, from, key_bit| {
            a.* = try self.openArm(c, @intCast(key_bit));
            try self.fillFrom(from);
        }
        return try self.switchOn(c, &bool_arms, &.{}, tys, &.{});
    }

    // N13x, hoist the same op out of a switch (normal-form 3.13): a value
    // switch whose every arm ends in the same op, with the same payload,
    // types and operands in every position but one, is that op over a
    // switch of the one operand. The op ran on every path through the
    // switch, and it now runs once after it, on the same paths. `Bool.not`
    // is not hoisted, because N13t moves it into the arms. `Payload` and
    // `Elem` are not hoisted, because only the test of their arm makes them
    // defined (normal-form 1.1). In the most-defined semantics a switch on a
    // failing scrutinee is the value its arms agree on, so the op comes out
    // only where the scrutinee cannot fail or the op is injective and strict.
    // An `And` or `Or` in every arm that ends in one operand is N7d's
    // factoring over every value switch (`hoistConnective`).
    fn hoistOp(self: *Builder, spec: NodeSpec) Allocator.Error!?Ref {
        if (!self.algorithmOn(.hoist_op) or spec.tys.len != 1 or spec.regions.len != spec.payload or spec.payload < 2) return null;
        const v0 = self.armValue(spec.regions[0]) orelse return null;
        if (v0.output != 0) return null;
        const n0 = self.nodeOf(v0) orelse return null;
        if (n0.op == .and_ or n0.op == .or_) return self.hoistConnective(spec, n0.op);
        if (!hoistsOp(n0)) return null;
        // The one position whose operand differs between the arms.
        var differs: ?usize = null;
        for (spec.regions[1..]) |r| {
            const v = self.armValue(r) orelse return null;
            if (v.output != 0) return null;
            const n = self.nodeOf(v) orelse return null;
            if (n.op != n0.op or n.payload != n0.payload or n.regions.len != 0) return null;
            if (!std.mem.eql(TyId, self.store.tySlice(n.tys), self.store.tySlice(n0.tys))) return null;
            if (!std.mem.eql(u32, self.store.wordSlice(n.aux), self.store.wordSlice(n0.aux))) return null;
            const args = self.store.refSlice(n.args);
            const args0 = self.store.refSlice(n0.args);
            if (args.len != args0.len) return null;
            for (args, args0, 0..) |a, a0, k| {
                if (a == a0) continue;
                if (differs) |d| {
                    if (d != k) return null;
                } else differs = k;
            }
        }
        // Equal arms are N13g's.
        const j = differs orelse return null;
        // The new switch has one output type: a `Wrap` into a wider union
        // can read a narrower union in one arm.
        const operand_ty = self.store.refTy(self.row, self.store.refSlice(n0.args)[j]);
        for (spec.regions[1..]) |r| {
            if (self.store.refTy(self.row, self.store.refSlice(self.nodeOf(self.armValue(r).?).?.args)[j]) != operand_ty) return null;
        }
        // A key test of the new switch, `is_eq(S, k)`, is the form N13v's
        // N13n mirror moves into the arms when it folds there. Once a switch
        // reads it, `key_tests_of_switches` counts it, and that component
        // comes before `nodes`, so N13x leaves it to the mirror.
        if (measure.keyTested(self.store, n0.op, n0.payload, self.store.refSlice(n0.args)) == j) return null;
        const scrutinee = spec.args[0];
        var form = try self.hoistForm(v0.nodeId(), j);
        defer form.deinit(self.gpa);
        if (!try self.hoistSound(form, scrutinee)) return null;
        for (form.args, 0..) |a, k| {
            // A shared operand is one ref in two sibling arms, so it stands in
            // a region that encloses the switch.
            if (k != j) std.debug.assert(self.visible(a));
        }
        const old = try self.gpa.dupe(RegionId, spec.regions);
        defer self.gpa.free(old);
        const keys = try self.gpa.dupe(u32, spec.aux);
        defer self.gpa.free(keys);
        const before = try match.armInversions(self.gpa, self.store, self.types, null, self.current(), scrutinee, old);
        const arms = try self.gpa.alloc(RegionId, old.len);
        defer self.gpa.free(arms);
        for (old, arms, 0..) |r, *arm, i| {
            const operand = self.store.refSlice(self.nodeOf(self.armValue(r).?).?.args)[j];
            arm.* = try self.openArmAt(scrutinee, keys, @intCast(i));
            try self.close(.{ .value = &.{try self.available(operand)} });
        }
        // A refused attempt leaves its arms with no reader, as N13v's does.
        if (try match.armInversions(self.gpa, self.store, self.types, null, self.current(), scrutinee, arms) > before) return null;
        self.algorithmFired(.hoist_op);
        const sw = try self.switchOn(scrutinee, arms, &.{}, &.{operand_ty}, keys);
        // The op reads the new switch, which nothing else reads, but the
        // next round's rebuild says so; N13v finds every arm keeps the op.
        const saved = self.sole_reads;
        self.sole_reads = &.{};
        defer self.sole_reads = saved;
        return try self.buildHoisted(form, sw);
    }

    /// The form that N13x hoists out of a switch and that N13v's N13x mirror
    /// reads back (`sinkHoisted`): an op with its payload, types, aux and
    /// operands, whose operand at position `j` is open. One definition
    /// serves both directions. The slices are owned.
    const HoistForm = struct {
        op: Op,
        payload: u32,
        args: []Ref,
        tys: []TyId,
        aux: []u32,
        j: usize,

        fn deinit(self: *HoistForm, gpa: Allocator) void {
            gpa.free(self.args);
            gpa.free(self.tys);
            gpa.free(self.aux);
        }
    };

    // Whether N13x hoists node `n`, an op without regions out of every arm:
    // an op N13v moves (`measure.sinkOp`), but not `Elem`. A `Payload` comes
    // out: it ran on every path through the switch and runs once after it
    // on the same paths, reading the same value on each, so it crashes
    // where it crashed before (C2). `And` and `Or` are `hoistConnective`'s.
    fn hoistsOp(n: ir.Node) bool {
        return measure.sinkOp(n.op, n.payload) and n.regions.len == 0 and n.op != .elem and n.op != .and_ and n.op != .or_;
    }

    // The form of node `n` with position `j` open.
    fn hoistForm(self: *Builder, n: NodeId, j: usize) Allocator.Error!HoistForm {
        const nd = self.store.node(n);
        const args = try self.gpa.dupe(Ref, self.store.refSlice(nd.args));
        errdefer self.gpa.free(args);
        const tys = try self.gpa.dupe(TyId, self.store.tySlice(nd.tys));
        errdefer self.gpa.free(tys);
        return .{ .op = nd.op, .payload = nd.payload, .args = args, .tys = tys, .aux = try self.gpa.dupe(u32, self.store.wordSlice(nd.aux)), .j = j };
    }

    // The op of `form` over `operand` at its open position, built here.
    fn buildHoisted(self: *Builder, form: HoistForm, operand: Ref) Allocator.Error!Ref {
        const args = try self.gpa.dupe(Ref, form.args);
        defer self.gpa.free(args);
        args[form.j] = operand;
        return self.make(.{ .op = form.op, .payload = form.payload, .args = args, .tys = form.tys, .aux = form.aux });
    }

    // Whether the op of `form` and a switch on `scrutinee` around its open
    // operand commute in the most-defined semantics: a switch on a failing
    // scrutinee is the value its arms agree on, so the scrutinee cannot fail
    // or the op is injective and strict.
    fn hoistSound(self: *Builder, form: HoistForm, scrutinee: Ref) Allocator.Error!bool {
        if (injectiveOp(.{ .op = form.op, .payload = form.payload, .tys = &.{} })) return true;
        return self.coneSpeculatable(scrutinee);
    }

    // N13x over `And` or `Or` (N7d's factoring, over every value switch):
    // arms `op(S_i, y)` whose last operands compute one value `y`, which
    // reads only what the switch's region can read, are
    // `op(switch(s, op(S_i)), y)`. `y` runs after the switch on the paths
    // where it ran before, and a one-operand `op(S_i)` is its operand.
    fn hoistConnective(self: *Builder, spec: NodeSpec, op: Op) Allocator.Error!?Ref {
        const old = try self.gpa.dupe(RegionId, spec.regions);
        defer self.gpa.free(old);
        const lasts = try self.gpa.alloc(RegionId, old.len);
        defer self.gpa.free(lasts);
        for (old, lasts) |r, *last| {
            const v = self.armValue(r) orelse return null;
            if (v.output != 0) return null;
            const n = self.nodeOf(v) orelse return null;
            if (n.op != op) return null;
            const operands = self.store.regionSlice(n.regions);
            if (operands.len == 0) return null;
            last.* = operands[operands.len - 1];
        }
        for (lasts[1..]) |last| {
            var cmp: equal.Comparison = .{ .gpa = self.gpa, .store = self.store };
            defer cmp.deinit();
            if (!try cmp.regions(lasts[0], last)) return null;
        }
        var free: std.ArrayList(Ref) = .empty;
        defer free.deinit(self.gpa);
        try self.freeRefs(lasts[0..1], &free);
        for (free.items) |f| if (!self.visible(f)) return null;

        const scrutinee = spec.args[0];
        const keys = try self.gpa.dupe(u32, spec.aux);
        defer self.gpa.free(keys);
        const before = try match.armInversions(self.gpa, self.store, self.types, null, self.current(), scrutinee, old);
        const bool_ty = try self.types.boolTy();
        const arms = try self.gpa.alloc(RegionId, old.len);
        defer self.gpa.free(arms);
        var operands: std.ArrayList(RegionId) = .empty;
        defer operands.deinit(self.gpa);
        var kept: std.ArrayList(RegionId) = .empty;
        defer kept.deinit(self.gpa);
        for (old, arms, 0..) |r, *arm, i| {
            const n = self.nodeOf(self.armValue(r).?).?;
            const first_old = self.store.refSlice(n.args)[0];
            operands.clearRetainingCapacity();
            try operands.appendSlice(self.gpa, self.store.regionSlice(n.regions));
            arm.* = try self.openArmAt(scrutinee, keys, @intCast(i));
            const first = try self.available(first_old);
            kept.clearRetainingCapacity();
            for (operands.items[0 .. operands.items.len - 1]) |o| {
                const new = try self.openOperand(&.{first}, op);
                try self.fillFrom(o);
                try kept.append(self.gpa, new);
            }
            const value = if (kept.items.len == 0) first else if (op == .and_) try self.andOf(first, kept.items) else try self.orOf(first, kept.items);
            try self.close(.{ .value = &.{value} });
        }
        if (try match.armInversions(self.gpa, self.store, self.types, null, self.current(), scrutinee, arms) > before) return null;
        self.algorithmFired(.hoist_op);
        const sw = try self.switchOn(scrutinee, arms, &.{}, &.{bool_ty}, keys);
        const saved = self.sole_reads;
        self.sole_reads = &.{};
        defer self.sole_reads = saved;
        const y = try self.openOperand(&.{sw}, op);
        try self.fillFrom(lasts[0]);
        return if (op == .and_) try self.andOf(sw, &.{y}) else try self.orOf(sw, &.{y});
    }

    // N13w, a rejected literal's arm (normal-form 3.13): a switch `o` on the
    // output of a value switch `s` that stands in this region, one of whose
    // arms ends in the crash of a rejected literal. Follow each arm of `s`,
    // and of each value switch such an arm ends in, to the value it gives
    // for the output. When every such value but one is a known `Tag` or
    // `Lit` that selects an arm of `o` ending in a rejected literal's crash,
    // and the work the one other value needs from inside `s` is
    // speculatable, `o` switches on that value, and `s` and its tests go.
    // C2 allows it: a path to a rejected literal crashes, so only the one
    // other path computes a result, and the work moved out of `s` cannot
    // fail. Unlike N13r, several values may select one rejected arm,
    // because `o` keeps its own arms and nothing is copied into `s`. `o` is
    // the only reader of the output, as for N13r, so nothing is computed
    // twice.
    fn rejectedArm(self: *Builder, spec: NodeSpec) Allocator.Error!?Ref {
        const outer_t = spec.args[0];
        if (!self.readsAlone(outer_t) or !self.algorithmOn(.rejected_arm)) return null;
        if (spec.tys.len == 0 or spec.regions.len != spec.payload) return null;
        const found = try match.rejectedKept(self.gpa, self.store, self.types, self.row, self.current(), outer_t, spec.regions, spec.aux) orelse return null;

        // `o` rebuilt over the kept value, its arms reading it for the output.
        const outer = try self.gpa.dupe(RegionId, spec.regions);
        defer self.gpa.free(outer);
        const keys = try self.gpa.dupe(u32, spec.aux);
        defer self.gpa.free(keys);
        const out_tys = try self.gpa.dupe(TyId, spec.tys);
        defer self.gpa.free(out_tys);
        const t_ty = self.store.refTy(self.row, outer_t);
        var scrutinee = try self.available(found.value);
        for (0..found.depth) |_| scrutinee = try self.unwrap(scrutinee);
        const saved = self.case_subst;
        self.case_subst = .{ .from = outer_t, .to = scrutinee };
        defer self.case_subst = saved;
        self.algorithmFired(.rejected_arm);
        switch (self.types.get(t_ty)) {
            .tag_union => |span| {
                const members = self.types.memberSlice(span);
                const names = try self.gpa.alloc(NameId, members.len);
                defer self.gpa.free(names);
                for (members, names) |m, *name| name.* = m.name;
                var live_names: std.ArrayList(NameId) = .empty;
                defer live_names.deinit(self.gpa);
                var live_arms: std.ArrayList(RegionId) = .empty;
                defer live_arms.deinit(self.gpa);
                for (names, outer) |name, old| {
                    if (!self.tagLive(scrutinee, name)) continue;
                    try live_names.append(self.gpa, name);
                    try live_arms.append(self.gpa, try self.openTagArm(scrutinee, name));
                    try self.fillFrom(old);
                }
                return try self.tagSwitchOn(scrutinee, live_names.items, live_arms.items, &.{}, out_tys);
            },
            .bool_, .str, .int, .float, .dec, .record, .tuple, .list, .nominal, .func, .opaque_, .recursive => {
                const new_arms = try self.gpa.alloc(RegionId, outer.len);
                defer self.gpa.free(new_arms);
                for (new_arms, outer, 0..) |*arm, old, i| {
                    arm.* = try self.openArmAt(scrutinee, keys, @intCast(i));
                    try self.fillFrom(old);
                }
                return try self.switchOn(scrutinee, new_arms, &.{}, out_tys, keys);
            },
        }
    }

    // The switch an arm ends in, when the arm ends in exactly its one
    // output, the switch has no joins, and its arms all end in a value.
    fn topSwitch(self: *const Builder, arm: RegionId) ?NodeId {
        const end = self.store.region(arm).end;
        if (end.kind != .value) return null;
        const refs = self.store.refSlice(end.refs);
        if (refs.len != 1 or refs[0].kind != .node or refs[0].output != 0) return null;
        const id = refs[0].nodeId();
        const n = self.store.node(id);
        if (n.op != .switch_ or n.region != arm or n.tys.len != 1) return null;
        const regions = self.store.regionSlice(n.regions);
        if (regions.len != n.payload) return null;
        for (regions) |r| if (self.store.region(r).end.kind != .value) return null;
        return id;
    }

    // Whether the position `q` can be read where the switch being built
    // stands: its root is visible, and every payload on the way is of a tag
    // that a dominating arm decided.
    fn readable(self: *const Builder, q: Ref) Allocator.Error!bool {
        var at = q;
        while (at.kind == .node) {
            const n = self.store.node(at.nodeId());
            const arg = self.store.refSlice(n.args);
            switch (n.op) {
                .field, .index, .unwrap => {},
                .payload => if (try self.knownKey(arg[0]) != n.payload) return false,
                .lit, .crash, .derived, .record, .tuple, .list, .tag, .wrap, .closure, .elem, .opt_field, .prim, .call, .and_, .or_, .switch_, .for_range, .for_list, .loop, .lambda, .apply => break,
            }
            at = arg[0];
        }
        return self.visible(at);
    }

    // N7 over one literal switch (normal-form 3.7, 3.13). An arm that a
    // known scrutinee selects replaces the switch; arms a dominating arm
    // rules out, and the later arm of a repeated key, are dropped; the keyed
    // arms go in ascending key order; and a default arm that ends in a
    // literal switch on the same scrutinee merges into this one (N7c).
    fn litSwitch(self: *Builder, spec: NodeSpec) Allocator.Error!Ref {
        const scrutinee = spec.args[0];
        const keys = spec.aux;
        const arms = spec.regions[0..spec.payload];
        std.debug.assert(arms.len == keys.len + 1);
        var excluded: std.ArrayList(u32) = .empty;
        defer excluded.deinit(self.gpa);
        var known = try self.litKnown(scrutinee, &excluded);
        // N13u: a key outside the scrutinee's interval selects no input, and
        // an interval that is one key's value selects that key's arm, as a
        // comparison with the key would decide (`rangeCompare`).
        const range: ?ir.Interval = if (self.algorithmOn(.range_compare)) if (self.rangeOf(scrutinee)) |r| r.interval else null else null;
        if (known == null) if (range) |iv| if (iv.lo == iv.hi) for (keys) |k| {
            if (litIntValue(self.types, self.store.lit(LitId.of(k))) == iv.lo) known = LitId.of(k);
        };
        var kept: std.ArrayList(u32) = .empty;
        defer kept.deinit(self.gpa);
        if (known) |l| {
            const i = std.mem.findScalar(u32, keys, l.index()) orelse keys.len;
            if (try self.armResult(spec, arms[i])) |r| {
                self.algorithmStep();
                return r;
            }
            if (i < keys.len) try kept.append(self.gpa, @intCast(i));
        } else for (keys, 0..) |k, i| {
            if (std.mem.findScalar(u32, excluded.items, k) != null) continue;
            if (std.mem.findScalar(u32, keys[0..i], k) != null) continue;
            if (range) |iv| if (litIntValue(self.types, self.store.lit(LitId.of(k)))) |v| if (!ranges.contains(iv, v)) {
                self.algorithmFired(.range_compare);
                continue;
            };
            try kept.append(self.gpa, @intCast(i));
        }
        std.mem.sort(u32, kept.items, LitOrder{ .b = self, .keys = keys }, LitOrder.lt);
        if (kept.items.len == 0) {
            if (try self.armResult(spec, arms[keys.len])) |r| {
                self.algorithmStep();
                return r;
            }
        }
        if (try self.mergeDefault(spec, kept.items)) |r| {
            self.algorithmStep();
            return r;
        }
        // Keys dropped or reordered.
        const same = kept.items.len == keys.len and for (kept.items, 0..) |k, i| {
            if (k != i) break false;
        } else true;
        if (!same) self.algorithmStep();

        const regions = try self.gpa.alloc(RegionId, kept.items.len + 1 + (spec.regions.len - arms.len));
        defer self.gpa.free(regions);
        const new_keys = try self.gpa.alloc(u32, kept.items.len);
        defer self.gpa.free(new_keys);
        for (kept.items, regions[0..kept.items.len], new_keys) |i, *r, *k| {
            r.* = arms[i];
            k.* = keys[i];
        }
        regions[kept.items.len] = arms[keys.len];
        @memcpy(regions[kept.items.len + 1 ..], spec.regions[arms.len..]);
        var out = spec;
        out.payload = @intCast(kept.items.len + 1);
        out.regions = regions;
        out.aux = new_keys;
        return self.makeByTable(out);
    }

    const LitOrder = struct {
        b: *const Builder,
        keys: []const u32,

        // Integers by value, strings by their bytes (`match.keyLess`).
        fn lt(self: LitOrder, x: u32, y: u32) bool {
            return match.keyLess(self.b.store, self.b.types, self.keys[x], self.keys[y]);
        }
    };

    // The literal `scrutinee` is, when it is one or a dominating arm says so;
    // otherwise null, with the keys dominating default arms exclude appended.
    fn litKnown(self: *Builder, scrutinee: Ref, excluded: *std.ArrayList(u32)) Allocator.Error!?LitId {
        if (self.nodeOf(scrutinee)) |n| if (n.op == .lit) return LitId.of(n.payload);
        for (self.facts.items) |f| {
            if (f.ref != scrutinee or !f.isTest()) continue;
            if (f.lit) |l| return l;
            try excluded.appendSlice(self.gpa, self.store.wordSlice(f.excluded));
        }
        return null;
    }

    // The value of a one-output switch whose taken arm is `arm`, when the
    // arm ends in a value.
    fn armResult(self: *Builder, spec: NodeSpec, arm: RegionId) Allocator.Error!?Ref {
        if (spec.tys.len != 1) return null;
        const v = self.armValue(arm) orelse return null;
        return try self.available(v);
    }

    // N7c: when the default arm ends in exactly the outputs of a literal
    // switch on the same scrutinee, built in that arm and without joins, the
    // two become one switch. The inner arms are copied under the merged
    // switch's facts; an inner key the outer arms already test is unreachable.
    fn mergeDefault(self: *Builder, spec: NodeSpec, kept: []const u32) Allocator.Error!?Ref {
        const keys = spec.aux;
        const default = spec.regions[keys.len];
        const end = self.store.region(default).end;
        if (end.kind != .value) return null;
        const refs = self.store.refSlice(end.refs);
        if (refs.len != spec.tys.len or refs.len == 0 or refs[0].kind != .node) return null;
        const inner_id = refs[0].nodeId();
        for (refs, 0..) |r, k| if (r.kind != .node or r.nodeId() != inner_id or r.output != k) return null;
        const inner = self.store.node(inner_id);
        if (inner.op != .switch_ or inner.aux.len == 0 or inner.region != default) return null;
        if (self.store.refSlice(inner.args)[0] != spec.args[0]) return null;
        if (self.store.regionSlice(inner.regions).len != inner.payload) return null;

        const inner_keys = try self.gpa.dupe(u32, self.store.wordSlice(inner.aux));
        defer self.gpa.free(inner_keys);
        const inner_arms = try self.gpa.dupe(RegionId, self.store.regionSlice(inner.regions));
        defer self.gpa.free(inner_arms);
        var merged: std.ArrayList(u32) = .empty;
        defer merged.deinit(self.gpa);
        var regions: std.ArrayList(RegionId) = .empty;
        defer regions.deinit(self.gpa);
        for (kept) |i| {
            try merged.append(self.gpa, keys[i]);
            try regions.append(self.gpa, spec.regions[i]);
        }
        var copied: std.ArrayList(u32) = .empty;
        defer copied.deinit(self.gpa);
        for (inner_keys, 0..) |k, j| {
            if (std.mem.findScalar(u32, merged.items, k) != null) continue;
            try merged.append(self.gpa, k);
            try copied.append(self.gpa, @intCast(j));
        }
        for (copied.items, kept.len..) |j, idx| {
            try regions.append(self.gpa, try self.openLitArm(spec.args[0], merged.items, @intCast(idx)));
            try self.fillFrom(inner_arms[j]);
        }
        try regions.append(self.gpa, try self.openLitArm(spec.args[0], merged.items, @intCast(merged.items.len)));
        try self.fillFrom(inner_arms[inner_keys.len]);
        try regions.appendSlice(self.gpa, spec.regions[keys.len + 1 ..]);
        var out = spec;
        out.payload = @intCast(merged.items.len + 1);
        out.regions = regions.items;
        out.aux = merged.items;
        return try self.litSwitch(out);
    }

    fn rulesActive(self: *const Builder) bool {
        if (hooks_enabled) return !self.hooks.rules_off;
        return true;
    }

    /// Build a node without applying any rule. Only the derivation tool and
    /// tests reach this, through the rules-off mode or directly.
    pub fn makeRaw(self: *Builder, spec: NodeSpec) Allocator.Error!Ref {
        return self.cons_(spec);
    }

    /// Whether table row `row` matches node `ref` and its conditions hold
    /// there. The derivation tool asks this of a critical pair's peak, built
    /// in the rules-off mode, before the row's region closes.
    pub fn rewrites(self: *Builder, row: usize, ref: Ref) Allocator.Error!bool {
        comptime std.debug.assert(hooks_enabled);
        const n = self.nodeOf(ref) orelse return false;
        const rule = table.rules[row];
        if (rule.root != n.op) return false;
        const spec: NodeSpec = .{
            .op = n.op,
            .payload = n.payload,
            .args = self.store.refSlice(n.args),
            .tys = self.store.tySlice(n.tys),
            .regions = self.store.regionSlice(n.regions),
            .aux = self.store.wordSlice(n.aux),
        };
        var b: Bindings = .{ .conds = rule.conds, .root = spec };
        return try self.matchRoot(rule, spec, &b) and try self.condsHold(rule, &b);
    }

    // A node that owns regions is keyed without its region ids, which are
    // new for every node, and a candidate with the key is the same node only
    // when each of its regions ends alike over equal values (`equal.zig`).
    // So an `if` written twice is one node, like any value written twice.
    // A switch with joins or with no outputs never merges: its joins are
    // still open, and it ends the region it stands in.
    fn cons_(self: *Builder, spec: NodeSpec) Allocator.Error!Ref {
        const here = self.current();
        const start: u32 = @intCast(self.key_words.items.len);
        try self.appendKey(spec);
        const key: NodeKey = .{ .start = start, .len = @as(u32, @intCast(self.key_words.items.len)) - start };
        const gop = try self.cons.getOrPutContext(self.gpa, key, .{ .words = &self.key_words });
        if (gop.found_existing) {
            self.key_words.shrinkRetainingCapacity(start);
            var cand = gop.value_ptr.*;
            while (cand != NodeId.none) {
                if (self.store.encloses(self.store.nodes.items(.region)[cand.index()], here) and try self.sameRegions(cand, spec)) {
                    try self.store.provenance.add(self.gpa, cand, self.origins);
                    return Ref.of(cand);
                }
                cand = self.same_key.items[cand.index()];
            }
        }
        const prev = if (gop.found_existing) gop.value_ptr.* else NodeId.none;
        const n = try self.appendNode(spec, here);
        try self.same_key.append(self.gpa, prev);
        gop.value_ptr.* = n;
        try self.store.provenance.add(self.gpa, n, self.origins);
        return Ref.of(n);
    }

    fn appendKey(self: *Builder, spec: NodeSpec) Allocator.Error!void {
        const w = &self.key_words;
        try w.appendSlice(self.gpa, &.{ @backingInt(spec.op), spec.payload, @intCast(spec.tys.len) });
        for (spec.tys) |t| try w.append(self.gpa, t.index());
        try w.append(self.gpa, @intCast(spec.args.len));
        for (spec.args) |a| {
            const bits: u64 = @bitCast(a);
            try w.appendSlice(self.gpa, &.{ @truncate(bits), @truncate(bits >> 32) });
        }
        try w.append(self.gpa, @intCast(spec.regions.len));
        for (spec.regions) |r| try w.append(self.gpa, @backingInt(self.store.region(r).kind));
        try w.append(self.gpa, @intCast(spec.aux.len));
        try w.appendSlice(self.gpa, spec.aux);
    }

    // Whether node `cand`'s regions end alike, one by one, over equal values
    // to the regions of `spec`.
    fn sameRegions(self: *Builder, cand: NodeId, spec: NodeSpec) Allocator.Error!bool {
        const regions = spec.regions;
        if (regions.len == 0) return true;
        if (spec.op == .switch_ and spec.tys.len == 0) return false;
        if (!self.mergeable(regions)) return false;
        const theirs = self.store.regionSlice(self.store.node(cand).regions);
        if (theirs.len != regions.len) return false;
        var cmp: equal.Comparison = .{ .gpa = self.gpa, .store = self.store };
        defer cmp.deinit();
        for (theirs, regions) |a, b| if (!try cmp.regions(a, b)) return false;
        return true;
    }

    fn mergeable(self: *const Builder, regions: []const RegionId) bool {
        for (regions) |r| {
            const reg = self.store.region(r);
            if (reg.kind == .join or reg.end.kind == .open) return false;
        }
        return true;
    }

    fn appendNode(self: *Builder, spec: NodeSpec, here: RegionId) Allocator.Error!NodeId {
        const range = try self.nodeRange(spec);
        const spec_flag = self.speculatableOf(spec) or (range != null and range.?.fits);
        const n = try self.store.appendNode(.{
            .op = spec.op,
            .flags = .{ .speculatable = spec_flag },
            .payload = spec.payload,
            .region = here,
            .args = try self.store.addRefs(spec.args),
            .tys = try self.store.addTys(spec.tys),
            .regions = try self.store.addRegionIds(spec.regions),
            .aux = try self.store.addWords(spec.aux),
        });
        try self.copy_of.append(self.gpa, null);
        // The facts an interval read are on the stack, so their region
        // encloses the node's, and hash-consing finds the node only in a
        // region its own encloses (`cons_`): the interval holds wherever the
        // node is read.
        if (range) |r| std.debug.assert(r.holds_in == RegionId.none or self.store.encloses(r.holds_in, here));
        if (range) |r| try self.store.ranges.put(self.gpa, n, r);
        self.region_nodes.items[here.index()] += 1;
        for (spec.regions) |r| self.store.setOwner(r, n);
        if (!spec_flag) self.store.regions.items(.speculatable)[here.index()] = false;
        return n;
    }

    fn speculatableOf(self: *const Builder, spec: NodeSpec) bool {
        return switch (opSpeculatable(spec.op)) {
            .always => true,
            .never => false,
            .by_prim => if (prims.lookup(ir.PrimId.of(spec.payload))) |p| p.speculatable else false,
            .by_row => self.store.row(RowId.of(spec.payload)).speculatable,
            .by_regions => for (spec.regions) |r| {
                const reg = self.store.region(r);
                if (!reg.speculatable) break false;
                switch (reg.end.kind) {
                    .value, .continue_ => {},
                    .open, .jump, .return_, .branch, .break_ => break false,
                }
            } else true,
        };
    }

    fn primResultTy(self: *Builder, id: ir.PrimId, args: []const Ref) Allocator.Error!TyId {
        const p = prims.get(id);
        return switch (p.method) {
            .is_eq, .is_lt, .is_lte, .is_gt, .is_gte, .not => self.types.boolTy(),
            .plus, .minus, .times, .div_trunc, .plus_wrap, .times_wrap, .bitwise_and, .bitwise_or, .bitwise_xor, .concat => self.store.refTy(self.row, args[0]),
            .len => self.types.intTy(.u64),
            .is_empty => self.types.boolTy(),
            .append, .keep_if => self.store.refTy(self.row, args[0]),
            .fold => self.store.refTy(self.row, args[1]),
            .get, .map, .collect, .first, .last, .prepend, .single, .with_capacity, .set, .drop_first, .take_first, .repeat, .map2, .map_with_index, .fold_rev, .sum, .any, .all, .fold_with_index, .with_index, .from_iter, .ok_or, .from_numeral, .is_negative, .digits_before_pt, .digits_after_pt, .digits_after_pt_count => unreachable, // their result types are not derivable from their arguments, and they are never built through `call`
        };
    }

    const Bindings = struct {
        vars: [16]?Ref = @splat(null),
        /// A variable bound to a literal that no node holds: a literal
        /// switch's key. Matching builds nothing, so the node is built only
        /// where the rule's result reads the variable as a value.
        lits: [16]?LitId = @splat(null),
        owners: [4]?prims.Owner = @splat(null),
        regions: [4]?RegionId = @splat(null),
        seqs: [4]?Seq = @splat(null),
        /// Runs of a chain's arguments, by the same sequence variables: a
        /// rule's runs are all operands or all arguments.
        arg_seqs: [4]?ArgSeq = @splat(null),
        /// The operands of the node being built, when its root is an `And` or `Or`.
        root_first: Ref = undefined,
        root_regions: []const RegionId = &.{},
        /// The rule's conditions, checked as soon as their variables are
        /// bound, so a failing one makes a sequence variable try its next run.
        conds: []const table.Cond = &.{},
        /// The node being built, which `folds` and `folded` evaluate.
        root: NodeSpec,
    };

    /// Where a run of operands lives: the node being built, or a built node.
    const SeqSrc = union(enum) { root, node: NodeId };

    /// Arguments `lo` to `hi` of `src`. They are read when used: building
    /// nodes can move the store's argument arrays.
    const ArgSeq = struct { src: SeqSrc, lo: u32, hi: u32 };

    fn argsOf(self: *const Builder, src: SeqSrc, b: *const Bindings) []const Ref {
        return switch (src) {
            .root => b.root.args,
            .node => |n| self.store.refSlice(self.store.node(n).args),
        };
    }

    // Arguments `pos` onward of `src` against `pats`, where a run binds a
    // sequence variable, shortest first, as `matchOperands` does.
    fn matchArgs(self: *Builder, pats: []const table.Pat, src: SeqSrc, pos: u32, root: NodeSpec, b: *Bindings) Allocator.Error!bool {
        const count: u32 = @intCast(self.argsOf(src, b).len);
        if (pats.len == 0) return pos == count and try self.boundCondsHold(b);
        switch (pats[0]) {
            .rest => |k| {
                var hi = pos;
                while (hi <= count) : (hi += 1) {
                    var trial = b.*;
                    trial.arg_seqs[k] = .{ .src = src, .lo = pos, .hi = hi };
                    if (try self.matchArgs(pats[1..], src, hi, root, &trial)) {
                        b.* = trial;
                        return true;
                    }
                }
                return false;
            },
            .any, .lit_bool, .lit_int, .prim, .op, .component, .bool_switch, .connective, .same_arms, .tag_arm, .identity, .absorbing, .lit_switch => {
                if (pos >= count) return false;
                var trial = b.*;
                if (!try self.matchPat(pats[0], self.argsOf(src, b)[pos], root, &trial)) return false;
                if (!try self.matchArgs(pats[1..], src, pos + 1, root, &trial)) return false;
                b.* = trial;
                return true;
            },
        }
    }

    /// Operands `lo` to `hi` of `src`, where operand 0 is the first and
    /// operand `i` is region `i - 1`.
    const Seq = struct { src: SeqSrc, lo: u32, hi: u32 };

    fn operandCount(self: *const Builder, src: SeqSrc, b: *const Bindings) u32 {
        return 1 + @as(u32, @intCast(switch (src) {
            .root => b.root_regions.len,
            .node => |n| self.store.node(n).regions.len,
        }));
    }

    fn operandFirst(self: *const Builder, src: SeqSrc, b: *const Bindings) Ref {
        return switch (src) {
            .root => b.root_first,
            .node => |n| self.store.refSlice(self.store.node(n).args)[0],
        };
    }

    fn operandRegion(self: *const Builder, src: SeqSrc, b: *const Bindings, i: u32) RegionId {
        return switch (src) {
            .root => b.root_regions[i - 1],
            .node => |n| self.store.regionSlice(self.store.node(n).regions)[i - 1],
        };
    }

    // The value operand `i` of `src` delivers.
    fn matchRoot(self: *Builder, rule: table.Rule, spec: NodeSpec, b: *Bindings) Allocator.Error!bool {
        if (rule.root == .switch_) {
            if (spec.args.len != 1) return false;
            return switch (rule.args[0]) {
                .bool_switch => |bs| self.matchSwitch(bs, spec.args[0], spec.regions, spec.payload, spec.tys.len, spec.aux.len, spec, b),
                .same_arms => |sa| self.matchSameArms(sa, spec, b),
                .tag_arm => |k| self.matchTagArm(k, spec, b),
                .lit_switch => |ls| self.matchLitSwitch(ls, spec, spec, b),
                .any, .lit_bool, .lit_int, .prim, .op, .component, .connective, .rest, .identity, .absorbing => unreachable, // the table check keeps only switch-shaped argument patterns at a switch_ root
            };
        }
        if (rule.root == .and_ or rule.root == .or_) {
            if (spec.args.len != 1) return false;
            b.root_first = spec.args[0];
            b.root_regions = spec.regions;
            return self.matchOperands(rule.args[0].connective.operands, .root, 0, spec, b);
        }
        if (rule.root_prim) |rp| {
            const p = prims.lookup(ir.PrimId.of(spec.payload)) orelse return false;
            if (p.method != rp.method) return false;
            if (!bindOwner(rp.owner, p.owner, b)) return false;
        }
        return self.matchArgs(rule.args, .root, 0, spec, b);
    }

    fn matchSwitch(self: *Builder, bs: @FieldType(table.Pat, "bool_switch"), scrutinee: Ref, regions: []const RegionId, arms: u32, outputs: usize, keys: usize, root: NodeSpec, b: *Bindings) Allocator.Error!bool {
        if (!polarity.isBoolSwitch(self.types, self.store.refTy(self.row, scrutinee), arms, regions.len, outputs, keys)) return false;
        if (!try self.matchPat(bs.scrutinee.*, scrutinee, root, b)) return false;
        // The arms of this switch bind their region variables before a nested
        // switch's arms do, so a template reuses the arm it can reuse.
        for (bs.arms, regions) |arm, r| switch (arm) {
            .lit, .region => if (!try self.matchArm(arm, r, root, b)) return false,
            .value => {},
        };
        for (bs.arms, regions) |arm, r| switch (arm) {
            .value => if (!try self.matchArm(arm, r, root, b)) return false,
            .lit, .region => {},
        };
        return true;
    }

    // A switch with one output whose every arm ends in one value, which a
    // result reads through `region_value`.
    fn valueArms(self: *const Builder, spec: NodeSpec) bool {
        if (spec.tys.len != 1 or spec.regions.len != spec.payload) return false;
        for (spec.regions) |r| if (self.armValue(r) == null) return false;
        return true;
    }

    fn matchSameArms(self: *Builder, sa: @FieldType(table.Pat, "same_arms"), spec: NodeSpec, b: *Bindings) Allocator.Error!bool {
        if (!self.valueArms(spec)) return false;
        if (!try self.matchPat(sa.scrutinee.*, spec.args[0], spec, b)) return false;
        for (spec.regions) |r| if (!try self.matchArm(.{ .region = sa.region }, r, spec, b)) return false;
        return true;
    }

    // The key reads as its literal node, built here like any literal.
    fn matchLitSwitch(self: *Builder, ls: @FieldType(table.Pat, "lit_switch"), spec: NodeSpec, root: NodeSpec, b: *Bindings) Allocator.Error!bool {
        if (spec.aux.len != 1 or spec.tys.len != 1 or spec.payload != 2 or spec.regions.len != 2) return false;
        const lit = self.store.lit(LitId.of(spec.aux[0]));
        const int = switch (self.types.get(lit.ty)) {
            .int => |i| i,
            .bool_, .str, .float, .dec, .record, .tuple, .tag_union, .list, .nominal, .func, .opaque_, .recursive => return false,
        };
        if (!bindOwner(ls.owner, prims.Owner.ofInt(int), b)) return false;
        if (!try self.matchPat(ls.scrutinee.*, spec.args[0], root, b)) return false;
        // Every key pattern of the table is a variable (`table.zig`, the mirror of a `Bool` switch).
        const key = switch (ls.key.*) {
            .any => |k| k,
            .lit_bool, .lit_int, .prim, .op, .component, .bool_switch, .connective, .same_arms, .tag_arm, .rest, .identity, .absorbing, .lit_switch => unreachable, // every key pattern of a literal-switch rule is a variable (table check)
        };
        if (!self.bindLit(key, LitId.of(spec.aux[0]), b)) return false;
        // As in `matchSwitch`, this switch's arms bind their region variables first.
        for (ls.arms, spec.regions) |arm, r| switch (arm) {
            .lit, .region => if (!try self.matchArm(arm, r, root, b)) return false,
            .value => {},
        };
        for (ls.arms, spec.regions) |arm, r| switch (arm) {
            .value => if (!try self.matchArm(arm, r, root, b)) return false,
            .lit, .region => {},
        };
        return true;
    }

    fn matchTagArm(self: *Builder, k: table.RegionVar, spec: NodeSpec, b: *Bindings) Allocator.Error!bool {
        if (!self.valueArms(spec) or spec.aux.len != 0) return false;
        const n = self.nodeOf(spec.args[0]) orelse return false;
        if (n.op != .tag) return false;
        // A tag switch has one arm per member of its scrutinee's type, in
        // member order, so the tag's name finds its arm.
        const arm = self.types.memberIndex(self.store.tySlice(n.tys)[0], NameId.of(n.payload)) orelse
            @import("base").invariant("reify builder: a tag is not a member of its own union", .{});
        b.regions[k] = spec.regions[arm];
        return true;
    }

    // Match `elems` against the operands of `src` from operand `pos` on. A
    // sequence variable tries its shortest run first, and the next when the
    // rest of the elements, or a condition bound by then, fails.
    fn matchOperands(self: *Builder, elems: []const table.OperandPat, src: SeqSrc, pos: u32, root: NodeSpec, b: *Bindings) Allocator.Error!bool {
        const count = self.operandCount(src, b);
        if (elems.len == 0) return pos == count and try self.boundCondsHold(b);
        switch (elems[0]) {
            .arm => |arm| {
                if (pos >= count) return false;
                var trial = b.*;
                const ok = if (pos == 0)
                    try self.matchFirst(arm, self.operandFirst(src, b), root, &trial)
                else
                    try self.matchArm(arm, self.operandRegion(src, b, pos), root, &trial);
                if (!ok or !try self.matchOperands(elems[1..], src, pos + 1, root, &trial)) return false;
                b.* = trial;
                return true;
            },
            .rest => |k| {
                var hi = pos;
                while (hi <= count) : (hi += 1) {
                    var trial = b.*;
                    trial.seqs[k] = .{ .src = src, .lo = pos, .hi = hi };
                    if (try self.matchOperands(elems[1..], src, hi, root, &trial)) {
                        b.* = trial;
                        return true;
                    }
                }
                return false;
            },
        }
    }

    // The first operand is a value, not a region.
    fn matchFirst(self: *Builder, arm: table.Arm, ref: Ref, root: NodeSpec, b: *Bindings) Allocator.Error!bool {
        switch (arm) {
            .region => return false,
            .lit => |want| {
                const n = self.nodeOf(ref) orelse return false;
                if (n.op != .lit) return false;
                return switch (self.store.lit(LitId.of(n.payload)).value) {
                    .bool_ => |v| v == want,
                    .int, .float, .str, .dec, .bytes, .numeral => false,
                };
            },
            .value => |pat| return self.matchPat(pat.*, ref, root, b),
        }
    }

    fn matchArm(self: *Builder, arm: table.Arm, r: RegionId, root: NodeSpec, b: *Bindings) Allocator.Error!bool {
        switch (arm) {
            .region => |k| {
                if (b.regions[k]) |bound| {
                    var cmp: equal.Comparison = .{ .gpa = self.gpa, .store = self.store };
                    defer cmp.deinit();
                    return cmp.regions(bound, r);
                }
                b.regions[k] = r;
                return true;
            },
            .lit => |want| {
                const n = self.nodeOf(self.armValue(r) orelse return false) orelse return false;
                if (n.op != .lit) return false;
                return switch (self.store.lit(LitId.of(n.payload)).value) {
                    .bool_ => |v| v == want,
                    .int, .float, .str, .dec, .bytes, .numeral => false,
                };
            },
            .value => |pat| return self.matchPat(pat.*, self.armValue(r) orelse return false, root, b),
        }
    }

    // The one value a region ends with, if it ends in `Value` with one.
    fn armValue(self: *const Builder, r: RegionId) ?Ref {
        return polarity.armValue(self.store, r);
    }

    fn bindOwner(pat: table.OwnerPat, owner: prims.Owner, b: *Bindings) bool {
        switch (pat) {
            .fixed => |o| return o == owner,
            .bind => |k| {
                if (b.owners[k]) |bound| return bound == owner;
                b.owners[k] = owner;
                return true;
            },
        }
    }

    fn bindVar(self: *const Builder, k: table.Var, ref: Ref, b: *Bindings) bool {
        if (b.lits[k]) |l| return self.isLit(ref, l);
        if (b.vars[k]) |bound| return bound == ref;
        b.vars[k] = ref;
        return true;
    }

    fn bindLit(self: *const Builder, k: table.Var, l: LitId, b: *Bindings) bool {
        if (b.vars[k]) |bound| return self.isLit(bound, l);
        if (b.lits[k]) |bound| return bound == l;
        b.lits[k] = l;
        return true;
    }

    // Whether `ref` is the node of literal `l`.
    fn isLit(self: *const Builder, ref: Ref, l: LitId) bool {
        const n = self.nodeOf(ref) orelse return false;
        return n.op == .lit and n.payload == l.index();
    }

    fn matchPat(self: *Builder, pat: table.Pat, ref: Ref, root: NodeSpec, b: *Bindings) Allocator.Error!bool {
        switch (pat) {
            .any => |k| return self.bindVar(k, ref, b),
            .lit_bool => |want| {
                const n = self.nodeOf(ref) orelse return false;
                if (n.op != .lit) return false;
                return switch (self.store.lit(LitId.of(n.payload)).value) {
                    .bool_ => |v| v == want,
                    .int, .float, .str, .dec, .bytes, .numeral => false,
                };
            },
            .lit_int => |want| {
                const n = self.nodeOf(ref) orelse return false;
                if (n.op != .lit) return false;
                return litIntValue(self.types, self.store.lit(LitId.of(n.payload))) == want;
            },
            .prim => |pp| {
                const n = self.nodeOf(ref) orelse return false;
                if (n.op != .prim) return false;
                const p = prims.lookup(ir.PrimId.of(n.payload)) orelse return false;
                if (p.method != pp.method) return false;
                if (!bindOwner(pp.owner, p.owner, b)) return false;
                return self.matchArgs(pp.args, .{ .node = ref.nodeId() }, 0, root, b);
            },
            .identity => {
                const n = self.nodeOf(ref) orelse return false;
                const p = prims.get(ir.PrimId.of(root.payload));
                // The identity of `List.concat` is the empty list, and of `Str.concat` the empty string.
                if (p.method == .concat) return switch (p.owner) {
                    .list => n.op == .list and n.args.len == 0,
                    .str => n.op == .lit and switch (self.store.lit(LitId.of(n.payload)).value) {
                        .str => |text| text.len == 0,
                        .int, .float, .bool_, .dec, .bytes, .numeral => false,
                    },
                    .bool_, .iter, .try_, .u8, .i8, .u16, .i16, .u32, .i32, .u64, .i64, .u128, .i128, .f32, .f64, .numeral => false,
                };
                if (n.op != .lit) return false;
                const want = prims.identityInt(p.owner.int() orelse return false, p.method) orelse return false;
                return litIntValue(self.types, self.store.lit(LitId.of(n.payload))) == want;
            },
            .absorbing => |k| {
                const n = self.nodeOf(ref) orelse return false;
                if (n.op != .lit) return false;
                const p = prims.get(ir.PrimId.of(root.payload));
                const want = prims.absorbingInt(p.owner.int() orelse return false, p.method) orelse return false;
                if (litIntValue(self.types, self.store.lit(LitId.of(n.payload))) != want) return false;
                return self.bindVar(k, ref, b);
            },
            // `matchArgs` binds a run.
            .rest => unreachable, // matchArgs binds a run, so a rest pattern never reaches matchPat
            .op => |op| {
                const n = self.nodeOf(ref) orelse return false;
                if (n.op != op.op) return false;
                const args = self.store.refSlice(n.args);
                if (args.len != op.args.len) return false;
                for (op.args, args) |sub, a| {
                    if (!try self.matchPat(sub, a, root, b)) return false;
                }
                return true;
            },
            .component => |c| {
                const n = self.nodeOf(ref) orelse return false;
                if (n.op != c.op) return false;
                const position: u32 = switch (root.op) {
                    .field, .index => root.payload,
                    .payload => blk: {
                        if (n.payload != root.payload) return false;
                        break :blk root.aux[0];
                    },
                    .lit, .crash, .derived, .record, .tuple, .list, .tag, .wrap, .closure, .elem, .opt_field, .unwrap, .prim, .call, .and_, .or_, .switch_, .for_range, .for_list, .loop, .lambda, .apply => return false,
                };
                const args = self.store.refSlice(n.args);
                // A record that leaves a member unset lists the members it
                // sets, and a read of an unset member has no value to bind.
                const at = if (n.op == .record) self.recordArgAt(n, position) orelse return false else position;
                return self.bindVar(c.bind, args[at], b);
            },
            .bool_switch => |bs| {
                const n = self.nodeOf(ref) orelse return false;
                if (n.op != .switch_ or ref.output != 0) return false;
                return self.matchSwitch(bs, self.store.refSlice(n.args)[0], self.store.regionSlice(n.regions), n.payload, n.tys.len, n.aux.len, root, b);
            },
            .connective => |c| {
                const n = self.nodeOf(ref) orelse return false;
                if (n.op != c.op) return false;
                return self.matchOperands(c.operands, .{ .node = ref.nodeId() }, 0, root, b);
            },
            .lit_switch => |ls| {
                const n = self.nodeOf(ref) orelse return false;
                if (n.op != .switch_ or ref.output != 0) return false;
                return self.matchLitSwitch(ls, .{
                    .op = n.op,
                    .payload = n.payload,
                    .args = self.store.refSlice(n.args),
                    .tys = self.store.tySlice(n.tys),
                    .regions = self.store.regionSlice(n.regions),
                    .aux = self.store.wordSlice(n.aux),
                }, root, b);
            },
            // The table's check keeps these at a `switch_` root.
            .same_arms, .tag_arm => unreachable, // the table check keeps same_arms and tag_arm at a switch_ root
        }
    }

    fn nodeOf(self: *const Builder, ref: Ref) ?ir.Node {
        return switch (ref.kind) {
            .node => self.store.node(ref.nodeId()),
            .row_param, .region_param, .input => null,
        };
    }

    fn condsHold(self: *Builder, rule: table.Rule, b: *const Bindings) Allocator.Error!bool {
        for (rule.conds) |c| if (!try self.condHolds(c, b)) return false;
        return true;
    }

    fn boundCondsHold(self: *Builder, b: *const Bindings) Allocator.Error!bool {
        for (b.conds) |c| {
            const bound = switch (c) {
                .int_owner, .key_owner, .not_float_owner => |k| b.owners[k] != null,
                .is_lit, .speculatable, .nonzero_lit, .polarity_flips, .same_ty, .value_bool_switch, .not_lit => |k| b.vars[k] != null or b.lits[k] != null,
                .movable => |k| b.regions[k] != null,
                .movable_rest => |k| b.seqs[k] != null,
                .speculatable_rest => |k| b.arg_seqs[k] != null,
                // Its operands are the root's, checked once the rule matched.
                .folds, .folds_pair => false,
            };
            if (bound and !try self.condHolds(c, b)) return false;
        }
        return true;
    }

    fn condHolds(self: *Builder, c: table.Cond, b: *const Bindings) Allocator.Error!bool {
        // A literal no node holds is a literal, speculatable, and no `Bool` switch.
        switch (c) {
            .is_lit, .speculatable, .nonzero_lit, .polarity_flips, .same_ty, .value_bool_switch, .not_lit => |k| if (b.lits[k]) |l| return switch (c) {
                .is_lit, .speculatable => true,
                .nonzero_lit => litNonzero(self.store.lit(l).value),
                .same_ty => self.store.lit(l).ty == b.root.tys[0],
                .polarity_flips, .value_bool_switch, .not_lit => false,
                .int_owner, .key_owner, .not_float_owner, .movable, .movable_rest, .speculatable_rest, .folds, .folds_pair => unreachable, // these conditions are not literal-indexed, so the outer prong never selects them
            },
            .int_owner, .key_owner, .not_float_owner, .movable, .movable_rest, .speculatable_rest, .folds, .folds_pair => {},
        }
        return switch (c) {
            .int_owner => |k| b.owners[k].?.int() != null,
            .key_owner => |k| b.owners[k].?.int() != null or b.owners[k].? == .str,
            .not_float_owner => |k| b.owners[k].?.float() == null,
            .is_lit => |k| if (self.nodeOf(b.vars[k].?)) |n| n.op == .lit else false,
            .speculatable => |k| try self.coneSpeculatable(b.vars[k].?),
            .nonzero_lit => |k| if (self.nodeOf(b.vars[k].?)) |n| n.op == .lit and litNonzero(self.store.lit(LitId.of(n.payload)).value) else false,
            .movable => |k| try self.movable(b.regions[k].?),
            .movable_rest => |k| blk: {
                const seq = b.seqs[k].?;
                var i = @max(seq.lo, 1);
                while (i < seq.hi) : (i += 1) {
                    if (!try self.movable(self.operandRegion(seq.src, b, i))) break :blk false;
                }
                break :blk true;
            },
            .speculatable_rest => |k| blk: {
                const seq = b.arg_seqs[k].?;
                for (self.argsOf(seq.src, b)[seq.lo..seq.hi]) |a| {
                    if (!try self.coneSpeculatable(a)) break :blk false;
                }
                break :blk true;
            },
            .polarity_flips => |k| polarity.flips(self.store, self.types, b.vars[k].?),
            .folds => blk: {
                const folded = try self.foldOf(b.root) orelse break :blk false;
                if (folded == .str) self.gpa.free(folded.str);
                break :blk true;
            },
            .folds_pair => |pair| blk: {
                const folded = try self.foldPair(b, pair) orelse break :blk false;
                if (folded == .str) self.gpa.free(folded.str);
                break :blk true;
            },
            .same_ty => |k| self.store.refTy(self.row, b.vars[k].?) == b.root.tys[0],
            .value_bool_switch => |k| if (self.nodeOf(b.vars[k].?)) |n| n.op == .switch_ and polarity.boolArms(self.store, self.types, n) != null else false,
            .not_lit => |k| if (self.nodeOf(b.vars[k].?)) |n| n.op != .lit else true,
        };
    }

    // The root's builtin over the two literals the variables of `pair` bound.
    fn foldPair(self: *const Builder, b: *const Bindings, pair: [2]table.Var) Allocator.Error!?prims.Folded {
        const args = [2]Ref{ b.vars[pair[0]].?, b.vars[pair[1]].? };
        return self.foldOf(.{ .op = .prim, .payload = b.root.payload, .args = &args, .tys = b.root.tys });
    }

    // The value of the builtin `spec` builds over its literal operands, or
    // null where it fails or no literal of its owner folds. Integers fold by
    // the evaluator's arithmetic, which is exact; floats fold by the IEEE
    // operations of their type in strict float mode, with Roc's canonical
    // `NaN` (`prims.foldFloat`), so the bits do not depend on the host; and
    // `Str` folds its equality and its concatenation. A `str` result is owned
    // by the caller.
    fn foldOf(self: *const Builder, spec: NodeSpec) Allocator.Error!?prims.Folded {
        // A builtin the table does not hold, or a function of another package,
        // has no semantics to fold with.
        const p = prims.lookup(ir.PrimId.of(spec.payload)) orelse return null;
        // A numeral builtin's value is a `Try`, a `List(U8)` or a scalar read
        // off an opaque `Num.Numeral`, which no rule folds.
        if (prims.isNumeralMethod(p.method)) return null;
        if (p.owner.int()) |int| {
            const ints = try self.gpa.alloc(i256, spec.args.len);
            defer self.gpa.free(ints);
            for (spec.args, ints) |a, *v| v.* = litIntValue(self.types, self.store.lit(LitId.of(self.nodeOf(a).?.payload))).?;
            return prims.foldIntAll(int, p.method, ints);
        }
        const lits = try self.gpa.alloc(ir.Lit, spec.args.len);
        defer self.gpa.free(lits);
        for (spec.args, lits) |a, *v| v.* = self.store.lit(LitId.of(self.nodeOf(a).?.payload));
        if (p.owner.float()) |float| {
            const second: u64 = if (lits.len > 1) lits[1].value.float else 0;
            return prims.foldFloat(float, p.method, lits[0].value.float, second);
        }
        return switch (p.owner) {
            .bool_ => switch (p.method) {
                .not => .{ .bool_ = !lits[0].value.bool_ },
                // A parity chain (N15d) of any length.
                .is_eq => blk: {
                    var odd = false;
                    for (lits) |l| odd = odd != !l.value.bool_;
                    break :blk .{ .bool_ = !odd };
                },
                .is_lt, .is_lte, .is_gt, .is_gte, .plus, .minus, .times, .div_trunc, .plus_wrap, .times_wrap, .bitwise_and, .bitwise_or, .bitwise_xor, .concat, .len, .get, .is_empty, .append, .map, .keep_if, .fold, .collect, .first, .last, .prepend, .single, .with_capacity, .set, .drop_first, .take_first, .repeat, .map2, .map_with_index, .fold_rev, .sum, .any, .all, .fold_with_index, .with_index, .from_iter, .ok_or, .from_numeral, .is_negative, .digits_before_pt, .digits_after_pt, .digits_after_pt_count => unreachable, // bool owners only have the not and is_eq folds
            },
            .str => switch (p.method) {
                .is_eq => .{ .bool_ = std.mem.eql(u8, self.store.byteSlice(lits[0].value.str), self.store.byteSlice(lits[1].value.str)) },
                // A chain N15a flattened concatenates every operand in order.
                .concat => blk: {
                    var out: std.ArrayList(u8) = .empty;
                    errdefer out.deinit(self.gpa);
                    for (lits) |l| try out.appendSlice(self.gpa, self.store.byteSlice(l.value.str));
                    break :blk .{ .str = try out.toOwnedSlice(self.gpa) };
                },
                .is_lt, .is_lte, .is_gt, .is_gte, .not, .plus, .minus, .times, .div_trunc, .plus_wrap, .times_wrap, .bitwise_and, .bitwise_or, .bitwise_xor, .len, .get, .is_empty, .append, .map, .keep_if, .fold, .collect, .first, .last, .prepend, .single, .with_capacity, .set, .drop_first, .take_first, .repeat, .map2, .map_with_index, .fold_rev, .sum, .any, .all, .fold_with_index, .with_index, .from_iter, .ok_or, .from_numeral, .is_negative, .digits_before_pt, .digits_after_pt, .digits_after_pt_count => unreachable, // str owners only have the is_eq and concat folds
            },
            // A list literal is the embedded bytes of a file, whose elements
            // the rules do not read, and an iterator or a `Try` is never a literal.
            .list, .iter, .try_ => null,
            .f32, .f64, .u8, .i8, .u16, .i16, .u32, .i32, .u64, .i64, .u128, .i128 => unreachable, // number owners fold above
            .numeral => unreachable, // every builtin of Num.Numeral is a numeral builtin, which returned above
        };
    }

    // The value of an integer literal, or null for another literal. The bits
    // of `-1` at `I128` and of the highest `U128` are one `u128`; only the
    // type tells them apart.
    fn litIntValue(types: *const types_mod.Types, lit: ir.Lit) ?i256 {
        return match.litIntValue(types, lit);
    }

    fn litNonzero(v: ir.LitValue) bool {
        return switch (v) {
            .int => |bits| bits != 0,
            .float => |bits| (bits << 1) != 0,
            .bool_ => |x| x,
            .dec => |bits| bits != 0,
            .str, .bytes, .numeral => false,
        };
    }

    // `tys` are the output types of the node the rule replaces; a result
    // switch delivers them.
    fn instantiate(self: *Builder, t: table.Tmpl, b: *const Bindings, tys: []const TyId) Allocator.Error!Ref {
        switch (t) {
            .var_ => |k| {
                if (b.lits[k]) |l| return self.makeByTable(.{ .op = .lit, .payload = l.index(), .tys = &.{self.store.lit(l).ty} });
                return self.available(b.vars[k].?);
            },
            .prim => |pp| {
                const owner: prims.Owner = switch (pp.owner) {
                    .fixed => |o| o,
                    .bind => |k| b.owners[k].?,
                };
                var args: std.ArrayList(Ref) = .empty;
                defer args.deinit(self.gpa);
                for (pp.args) |sub| switch (sub) {
                    .rest => |k| {
                        const seq = b.arg_seqs[k].?;
                        const run = try self.gpa.dupe(Ref, self.argsOf(seq.src, b)[seq.lo..seq.hi]);
                        defer self.gpa.free(run);
                        for (run) |a| try args.append(self.gpa, try self.available(a));
                    },
                    .var_, .prim, .bool_switch, .and_, .or_, .region_value, .lit_bool, .lit_int, .folded, .folded_pair, .negation, .lit_switch => try args.append(self.gpa, try self.instantiate(sub, b, tys)),
                };
                // A chain of one operand is that operand, as a one-operand `And` is.
                if (args.items.len == 1 and prims.associativeOf(pp.method)) return args.items[0];
                return self.call(owner, pp.method, args.items);
            },
            .rest => unreachable, // rest is expanded among a chain's arguments above
            .bool_switch => |bs| {
                const bool_ty = try self.types.boolTy();
                const scrutinee = try self.instantiate(bs.scrutinee.*, b, &.{bool_ty});
                var arms: [2]RegionId = undefined;
                for (&arms, bs.arms, 0..) |*arm, a, key| switch (a) {
                    .region => |k| {
                        const r = b.regions[k].?;
                        if (self.store.region(r).owner == NodeId.none) {
                            arm.* = r;
                        } else {
                            arm.* = try self.openArm(scrutinee, @intCast(key));
                            try self.fillFrom(r);
                        }
                    },
                    .value => |v| {
                        arm.* = try self.openArm(scrutinee, @intCast(key));
                        const value = try self.instantiate(v.*, b, tys);
                        try self.close(.{ .value = &.{value} });
                    },
                };
                return self.switchOn(scrutinee, &arms, &.{}, tys, &.{});
            },
            .and_, .or_ => |ops| return self.connectiveOf(if (t == .and_) .and_ else .or_, ops, b),
            .region_value => |k| return self.available(self.armValue(b.regions[k].?).?),
            .lit_bool => |v| return self.litBool(v),
            .lit_int => |l| {
                const owner: prims.Owner = switch (l.owner) {
                    .fixed => |o| o,
                    .bind => |k| b.owners[k].?,
                };
                return self.litInt(try self.types.intTy(owner.int().?), l.value);
            },
            .negation => |v| return self.negationOf(try self.instantiate(v.*, b, tys)),
            .lit_switch => |ls| {
                const scrutinee = try self.instantiate(ls.scrutinee.*, b, tys);
                // The key is a literal by the row's condition, read without a
                // node where no node holds it.
                const key: u32 = switch (ls.key.*) {
                    .var_ => |k| if (b.lits[k]) |l| l.index() else self.nodeOf(try self.instantiate(ls.key.*, b, tys)).?.payload,
                    .prim, .bool_switch, .and_, .or_, .region_value, .lit_bool, .lit_int, .folded, .folded_pair, .rest, .negation, .lit_switch => self.nodeOf(try self.instantiate(ls.key.*, b, tys)).?.payload,
                };
                const keys = [_]u32{key};
                var arms: [2]RegionId = undefined;
                for (ls.arms, &arms, 0..) |a, *arm, i| {
                    arm.* = try self.openLitArm(scrutinee, &keys, @intCast(i));
                    switch (a) {
                        .region => |k| try self.fillFrom(b.regions[k].?),
                        .value => |v| {
                            const value = try self.instantiate(v.*, b, tys);
                            try self.close(.{ .value = &.{value} });
                        },
                    }
                }
                return self.switchOn(scrutinee, &arms, &.{}, tys, &keys);
            },
            .folded => return self.literalOf((try self.foldOf(b.root)).?, tys[0]),
            .folded_pair => |pair| return self.literalOf((try self.foldPair(b, pair)).?, tys[0]),
        }
    }

    // The literal of type `ty` that holds a folded value.
    fn literalOf(self: *Builder, folded: prims.Folded, ty: TyId) Allocator.Error!Ref {
        return switch (folded) {
            .bool_ => |v| self.litBool(v),
            .int => |v| self.litRef(ty, .{ .int = @truncate(@as(u256, @bitCast(v))) }),
            .float => |bits| self.litRef(ty, .{ .float = bits }),
            .str => |text| {
                defer self.gpa.free(text);
                return self.litStr(text);
            },
        };
    }

    /// The negation of `ref`, built in the current region with the
    /// `Bool.not` pushed to the leaves (`table.Tmpl.negation`).
    fn negationOf(self: *Builder, ref: Ref) Allocator.Error!Ref {
        const n = self.nodeOf(ref) orelse return self.call(.bool_, .not, &.{ref});
        switch (n.op) {
            .and_, .or_ => {
                const dual: Op = if (n.op == .and_) .or_ else .and_;
                const first = try self.negationOf(try self.available(self.store.refSlice(n.args)[0]));
                const old = try self.gpa.dupe(RegionId, self.store.regionSlice(n.regions));
                defer self.gpa.free(old);
                const regions = try self.gpa.alloc(RegionId, old.len);
                defer self.gpa.free(regions);
                for (old, regions) |r, *o| {
                    o.* = try self.openOperand(&.{first}, dual);
                    const v = try self.negationOf(try self.available(self.armValue(r).?));
                    try self.close(.{ .value = &.{v} });
                }
                return if (dual == .and_) self.andOf(first, regions) else self.orOf(first, regions);
            },
            .prim => {
                const p = prims.lookup(ir.PrimId.of(n.payload)) orelse return self.call(.bool_, .not, &.{ref});
                const args = self.store.refSlice(n.args);
                if (p.method == .not) return self.available(args[0]);
                if (p.owner.int() != null and (p.method == .is_lt or p.method == .is_lte)) {
                    const a = args[0];
                    const c = args[1];
                    return self.call(p.owner, if (p.method == .is_lt) .is_lte else .is_lt, &.{ c, a });
                }
                return self.call(.bool_, .not, &.{ref});
            },
            .switch_ => {
                const arms_now = polarity.boolArms(self.store, self.types, n) orelse return self.call(.bool_, .not, &.{ref});
                const scrutinee = self.store.refSlice(n.args)[0];
                const keys = try self.gpa.dupe(u32, self.store.wordSlice(n.aux));
                defer self.gpa.free(keys);
                const old = try self.gpa.dupe(RegionId, arms_now);
                defer self.gpa.free(old);
                const arms = try self.gpa.alloc(RegionId, old.len);
                defer self.gpa.free(arms);
                for (old, arms, 0..) |r, *o, key| {
                    o.* = try self.openArmAt(scrutinee, keys, @intCast(key));
                    const v = try self.negationOf(try self.available(self.armValue(r).?));
                    try self.close(.{ .value = &.{v} });
                }
                return self.switchOn(scrutinee, arms, &.{}, &.{try self.types.boolTy()}, keys);
            },
            .lit, .crash, .derived, .record, .tuple, .list, .tag, .wrap, .closure, .field, .index, .payload, .elem, .opt_field, .unwrap, .call, .for_range, .for_list, .loop, .lambda, .apply => return self.call(.bool_, .not, &.{ref}),
        }
    }

    /// One operand of an `And` or `Or` result, before it is placed.
    const Item = struct {
        what: union(enum) { ref: Ref, region: RegionId, tmpl: *const table.Tmpl },
        negated: bool = false,
    };

    fn connectiveOf(self: *Builder, op: Op, ops: []const table.OperandTmpl, b: *const Bindings) Allocator.Error!Ref {
        var items: std.ArrayList(Item) = .empty;
        defer items.deinit(self.gpa);
        for (ops) |o| switch (o) {
            .value => |t| try items.append(self.gpa, .{ .what = .{ .tmpl = t } }),
            .region => |k| try items.append(self.gpa, .{ .what = .{ .region = b.regions[k].? } }),
            .rest, .negated_rest => |k| {
                const seq = b.seqs[k].?;
                var i = seq.lo;
                while (i < seq.hi) : (i += 1) {
                    const what: @FieldType(Item, "what") = if (i == 0) .{ .ref = self.operandFirst(seq.src, b) } else .{ .region = self.operandRegion(seq.src, b, i) };
                    try items.append(self.gpa, .{ .what = what, .negated = o == .negated_rest });
                }
            },
        };
        // An `And` of no operands is `True`, and an `Or` of none is `False`:
        // N13p's identity rows give it when the identity is the only operand.
        if (items.items.len == 0) return self.litBool(op == .and_);
        const first = try self.itemValue(items.items[0], b);
        // A one-operand `And` or `Or` is its operand, as N13p makes it.
        if (items.items.len == 1) return first;
        var regions: std.ArrayList(RegionId) = .empty;
        defer regions.deinit(self.gpa);
        for (items.items[1..]) |item| {
            // An operand region of the node being built is placed as it is.
            if (item.what == .region and !item.negated and self.store.region(item.what.region).owner == NodeId.none) {
                self.store.regions.items(.kind)[item.what.region.index()] = .operand;
                try regions.append(self.gpa, item.what.region);
                continue;
            }
            const r = try self.openOperand(&.{first}, op);
            const value = try self.itemValue(item, b);
            try self.close(.{ .value = &.{value} });
            try regions.append(self.gpa, r);
        }
        return if (op == .and_) self.andOf(first, regions.items) else self.orOf(first, regions.items);
    }

    // The item's value, built in the current region.
    fn itemValue(self: *Builder, item: Item, b: *const Bindings) Allocator.Error!Ref {
        const bool_ty = try self.types.boolTy();
        const v = switch (item.what) {
            .ref => |r| try self.available(r),
            .region => |r| try self.available(self.armValue(r).?),
            .tmpl => |t| try self.instantiate(t.*, b, &.{bool_ty}),
        };
        return if (item.negated) self.negationOf(v) else v;
    }

    /// The value `ref` reads, available in the current region: `ref` itself
    /// when its node or parameter is visible here, else a copy built here,
    /// with every region the copied nodes own copied too.
    pub fn available(self: *Builder, ref: Ref) Allocator.Error!Ref {
        if (self.case_subst) |sub| if (ref == sub.from) return sub.to;
        if (self.visible(ref)) return ref;
        switch (ref.kind) {
            .row_param, .input => unreachable, // a row parameter or a slot is visible in every region of its own row
            .region_param => {
                if (self.param_subst.get(ref.regionId())) |values| return values[ref.output];
                const c = self.region_copy.items[ref.target];
                std.debug.assert(c != RegionId.none and self.store.encloses(c, self.current()));
                return Ref.regionParam(c, ref.output);
            },
            .node => {
                const n = ref.nodeId();
                const copy = if (self.copy_of.items[n.index()]) |c| (if (self.visible(c)) c else try self.copyNode(n)) else try self.copyNode(n);
                if (ref.output == 0) return copy;
                return Ref.node(copy.nodeId(), ref.output);
            },
        }
    }

    fn visible(self: *const Builder, ref: Ref) bool {
        const here = self.current();
        return switch (ref.kind) {
            .row_param, .input => true,
            .region_param => self.store.encloses(ref.regionId(), here),
            .node => self.store.encloses(self.store.nodes.items(.region)[ref.target], here),
        };
    }

    fn copyNode(self: *Builder, n: NodeId) Allocator.Error!Ref {
        // The copy is the node, so it comes from where the node came from.
        const origins = try self.gpa.dupe(provenance.OriginId, self.store.provenance.of(n));
        defer self.gpa.free(origins);
        const outer = self.origins;
        self.origins = origins;
        defer self.origins = outer;
        const nd = self.store.node(n);
        // Building appends to the pools these spans point into, so the copy reads owned slices.
        const old_args = try self.gpa.dupe(Ref, self.store.refSlice(nd.args));
        defer self.gpa.free(old_args);
        const tys = try self.gpa.dupe(TyId, self.store.tySlice(nd.tys));
        defer self.gpa.free(tys);
        const aux = try self.gpa.dupe(u32, self.store.wordSlice(nd.aux));
        defer self.gpa.free(aux);
        const old_regions = try self.gpa.dupe(RegionId, self.store.regionSlice(nd.regions));
        defer self.gpa.free(old_regions);

        const args = try self.gpa.alloc(Ref, old_args.len);
        defer self.gpa.free(args);
        for (old_args, args) |a, *o| o.* = try self.available(a);
        const regions = try self.gpa.alloc(RegionId, old_regions.len);
        defer self.gpa.free(regions);
        if (old_regions.len > 0) {
            // What the regions read from outside is built here, where the
            // original's owner read it, not inside one of the copies.
            var free: std.ArrayList(Ref) = .empty;
            defer free.deinit(self.gpa);
            try self.freeRefs(old_regions, &free);
            for (free.items) |f| _ = try self.available(f);
            // A join is created before an arm that jumps to it, so copying in
            // id order creates every join before its jumps.
            const order = try self.gpa.alloc(usize, old_regions.len);
            defer self.gpa.free(order);
            for (order, 0..) |*o, i| o.* = i;
            std.mem.sort(usize, order, old_regions, struct {
                fn lt(rs: []const RegionId, a: usize, b: usize) bool {
                    return rs[a].index() < rs[b].index();
                }
            }.lt);
            for (order) |i| {
                const old = old_regions[i];
                const kind = self.store.region(old).kind;
                const params = try self.gpa.dupe(TyId, self.store.tySlice(self.store.region(old).params));
                defer self.gpa.free(params);
                regions[i] = switch (kind) {
                    .arm => try self.openArmAt(args[0], aux, @intCast(i)),
                    .operand => try self.openOperand(args[0..1], nd.op),
                    .join, .loop_body, .lambda_body => try self.openRegion(kind, params),
                    .row_body => unreachable, // row_body regions are never owned by a node
                };
                if (kind == .loop_body and nd.op == .for_list) try self.noteListLoop(regions[i], args[0]);
                if (kind == .loop_body and nd.op == .for_range) try self.noteRangeLoop(regions[i], args[0], args[1], nd.payload == 1);
                self.region_copy.items[old.index()] = regions[i];
                try self.fillFrom(old);
            }
        }
        const out = try self.make(.{ .op = nd.op, .payload = nd.payload, .args = args, .tys = tys, .regions = regions, .aux = aux });
        self.copy_of.items[n.index()] = out;
        return out;
    }

    /// Close the current region with a copy of region `old`'s end, copying
    /// what the end reads.
    fn fillFrom(self: *Builder, old: RegionId) Allocator.Error!void {
        const end = self.store.region(old).end;
        const old_refs = try self.gpa.dupe(Ref, self.store.refSlice(end.refs));
        defer self.gpa.free(old_refs);
        const refs = try self.gpa.alloc(Ref, old_refs.len);
        defer self.gpa.free(refs);
        for (old_refs, refs) |a, *o| o.* = try self.available(a);
        const spec: EndSpec = switch (end.kind) {
            .open => unreachable, // copyEnd copies closed regions, whose end is never open
            .value => .{ .value = refs },
            .jump => .{ .jump = .{ .join = self.joinCopy(RegionId.of(end.target)), .args = refs } },
            .return_ => .{ .return_ = refs[0] },
            .branch => .{ .branch = (try self.available(Ref.of(NodeId.of(end.target)))).nodeId() },
            .continue_ => .{ .continue_ = refs },
            .break_ => .{ .break_ = refs },
        };
        try self.close(spec);
    }

    // A jump names the copy of its join when the join's switch is being
    // copied around it, and the join itself otherwise.
    fn joinCopy(self: *const Builder, join: RegionId) RegionId {
        const c = self.region_copy.items[join.index()];
        if (c != RegionId.none and self.store.encloses(self.store.region(c).parent, self.current())) return c;
        return join;
    }

    fn inRegions(self: *const Builder, regions: []const RegionId, n: NodeId) bool {
        const at = self.store.nodes.items(.region)[n.index()];
        for (regions) |r| if (self.store.encloses(r, at)) return true;
        return false;
    }

    /// The refs that the live nodes and the ends of `regions` read from
    /// outside them, in increasing node id order. A live node is one an end
    /// reaches.
    fn freeRefs(self: *Builder, regions: []const RegionId, out: *std.ArrayList(Ref)) Allocator.Error!void {
        var seen: collections.DenseMapUnmanaged(NodeId, void) = .empty;
        defer seen.deinit(self.gpa);
        var stack: std.ArrayList(Ref) = .empty;
        defer stack.deinit(self.gpa);
        for (regions) |r| try self.pushEnd(&stack, r);
        while (stack.pop()) |ref| switch (ref.kind) {
            .row_param, .region_param, .input => {},
            .node => {
                const n = ref.nodeId();
                if (!self.inRegions(regions, n)) {
                    for (out.items) |o| {
                        if (o == ref) break;
                    } else try out.append(self.gpa, ref);
                    continue;
                }
                if ((try seen.getOrPut(self.gpa, n)).found_existing) continue;
                const nd = self.store.node(n);
                try stack.appendSlice(self.gpa, self.store.refSlice(nd.args));
                for (self.store.regionSlice(nd.regions)) |sub| try self.pushEnd(&stack, sub);
            },
        };
        std.mem.sort(Ref, out.items, {}, struct {
            fn lt(_: void, a: Ref, b: Ref) bool {
                return a.target < b.target or (a.target == b.target and a.output < b.output);
            }
        }.lt);
    }

    /// Whether dropping or repeating `ref` drops or repeats no failure: the
    /// node and every live node it reads, through its operands and through
    /// the ends of the regions it owns, are speculatable (normal-form 1.1).
    /// A node's own flag covers only the node, so `Field` of a loop output is
    /// flagged speculatable although the loop it reads is not.
    fn coneSpeculatable(self: *Builder, ref: Ref) Allocator.Error!bool {
        var seen: collections.DenseMapUnmanaged(NodeId, void) = .empty;
        defer seen.deinit(self.gpa);
        var stack: std.ArrayList(Ref) = .empty;
        defer stack.deinit(self.gpa);
        try stack.append(self.gpa, ref);
        while (stack.pop()) |r| switch (r.kind) {
            .row_param, .region_param, .input => {},
            .node => {
                const n = r.nodeId();
                if ((try seen.getOrPut(self.gpa, n)).found_existing) continue;
                const nd = self.store.node(n);
                if (!nd.flags.speculatable) return false;
                try stack.appendSlice(self.gpa, self.store.refSlice(nd.args));
                for (self.store.regionSlice(nd.regions)) |sub| try self.pushEnd(&stack, sub);
            },
        };
        return true;
    }

    fn pushEnd(self: *Builder, stack: *std.ArrayList(Ref), r: RegionId) Allocator.Error!void {
        const end = self.store.region(r).end;
        try stack.appendSlice(self.gpa, self.store.refSlice(end.refs));
        if (end.kind == .branch) try stack.append(self.gpa, Ref.of(NodeId.of(end.target)));
    }

    // Whether everything region `r` reads from outside itself is visible
    // here, or is a constant that `available` builds again here.
    fn movable(self: *Builder, r: RegionId) Allocator.Error!bool {
        var free: std.ArrayList(Ref) = .empty;
        defer free.deinit(self.gpa);
        try self.freeRefs(&.{r}, &free);
        for (free.items) |f| if (!self.visible(f) and !self.isConstant(f)) return false;
        return true;
    }

    // A node that reads nothing and computes nothing, such as a literal. A
    // copy of it repeats no work, and its place is not meaning: the rebuild
    // places it late and the number stage hoists it (N5d, N5b).
    fn isConstant(self: *const Builder, ref: Ref) bool {
        const n = self.nodeOf(ref) orelse return false;
        return opSpeculatable(n.op) == .always and n.args.len == 0 and n.regions.len == 0;
    }
};

const testing = std.testing;

// The errors of the test helpers: allocation, and a failed check.
const TestError = std.mem.Allocator.Error || error{ TestUnexpectedResult, TestExpectedEqual };

test "an integer literal reads by its type's signedness" {
    var types = types_mod.Types.init(testing.allocator);
    defer types.deinit();
    const all_ones: u128 = std.math.maxInt(u128);
    try testing.expectEqual(@as(?i256, -1), Builder.litIntValue(&types, .{ .ty = try types.intTy(.i128), .value = .{ .int = all_ones } }));
    try testing.expectEqual(@as(?i256, all_ones), Builder.litIntValue(&types, .{ .ty = try types.intTy(.u128), .value = .{ .int = all_ones } }));
    try testing.expectEqual(@as(?i256, null), Builder.litIntValue(&types, .{ .ty = try types.boolTy(), .value = .{ .bool_ = true } }));
}

const Fixture = struct {
    store: ir.Store,
    types: types_mod.Types,
    b: Builder,

    fn init(self: *Fixture) void {
        self.store = ir.Store.init(testing.allocator);
        self.types = types_mod.Types.init(testing.allocator);
        self.b = Builder.init(testing.allocator, &self.store, &self.types);
    }

    fn deinit(self: *Fixture) void {
        self.b.deinit();
        self.types.deinit();
        self.store.deinit();
    }
};

fn ruleIndex(step: []const u8, root: Op) usize {
    for (table.rules, 0..) |r, i| {
        if (std.mem.eql(u8, r.step, step) and r.root == root) return i;
    }
    unreachable; // every caller names a step and root present in the table
}

test "an if written twice is one node, and one with another arm is not" {
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    const i64_ty = try f.types.intTy(.i64);
    _ = try f.b.beginRow(&.{ i64_ty, i64_ty }, i64_ty);
    const x = Ref.rowParam(0);
    const y = Ref.rowParam(1);
    const c = try f.b.call(.i64, .is_lt, &.{ x, y });
    var ifs: [3]Ref = undefined;
    for (&ifs, [_]i128{ 1, 1, 2 }) |*v, k| {
        const arm0 = try f.b.openArm(c, 0);
        try f.b.close(.{ .value = &.{try f.b.call(.i64, .plus_wrap, &.{ x, try f.b.litInt(i64_ty, k) })} });
        const arm1 = try f.b.openArm(c, 1);
        try f.b.close(.{ .value = &.{y} });
        v.* = try f.b.switchOn(c, &.{ arm0, arm1 }, &.{}, &.{i64_ty}, &.{});
    }
    try testing.expectEqual(ifs[0], ifs[1]);
    try testing.expect(ifs[0] != ifs[2]);
    try f.b.endRow(.{ .value = &.{try f.b.call(.i64, .plus_wrap, &.{ ifs[1], ifs[2] })} });
}

test "matching a literal switch builds no node, so a key literal read in one arm stays there" {
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    const i64_ty = try f.types.intTy(.i64);
    _ = try f.b.beginRow(&.{ i64_ty, i64_ty }, i64_ty);
    const x = Ref.rowParam(0);
    const keys = [_]u32{(try f.b.internLit(i64_ty, .{ .int = 13 })).index()};
    const keyed = try f.b.openLitArm(x, &keys, 0);
    try f.b.close(.{ .value = &.{Ref.rowParam(1)} });
    const default = try f.b.openLitArm(x, &keys, 1);
    try f.b.close(.{ .value = &.{x} });
    const before = f.store.nodeCount();
    const sw = try f.b.switchOn(x, &.{ keyed, default }, &.{}, &.{i64_ty}, &.{keys[0]});
    try testing.expectEqual(before + 1, f.store.nodeCount());
    try f.b.endRow(.{ .value = &.{sw} });
}

test "N13h: not of not is the operand, and the knockout stops it" {
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    const bool_ty = try f.types.boolTy();
    _ = try f.b.beginRow(&.{bool_ty}, bool_ty);
    const x = Ref.rowParam(0);
    const once = try f.b.call(.bool_, .not, &.{x});
    try testing.expectEqual(x, try f.b.call(.bool_, .not, &.{once}));

    f.b.hooks.knocked_out[ruleIndex("N13h", .prim)] = true;
    const twice = try f.b.call(.bool_, .not, &.{once});
    try testing.expect(twice != x);
    try f.b.endRow(.{ .value = &.{twice} });
}

test "N13p: with row And(x) off, And(True) is True by the identity row" {
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    const bool_ty = try f.types.boolTy();
    _ = try f.b.beginRow(&.{}, bool_ty);
    f.b.hooks.knocked_out[ruleIndexArgs("N13p", .and_, 0)] = true;
    const t = try f.b.litBool(true);
    try testing.expectEqual(t, try f.b.andOf(t, &.{}));
    try testing.expectEqual(@as(u32, 1), f.b.hooks.fired[ruleIndexArgs("N13p", .and_, 2)]);
    try f.b.endRow(.{ .value = &.{t} });
}

test "N13p: with row Or(x) off, Or(False) is False by the identity row" {
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    const bool_ty = try f.types.boolTy();
    _ = try f.b.beginRow(&.{}, bool_ty);
    f.b.hooks.knocked_out[ruleIndexArgs("N13p", .or_, 0)] = true;
    const no = try f.b.litBool(false);
    try testing.expectEqual(no, try f.b.orOf(no, &.{}));
    try testing.expectEqual(@as(u32, 1), f.b.hooks.fired[ruleIndexArgs("N13p", .or_, 2)]);
    try f.b.endRow(.{ .value = &.{no} });
}

test "N13j: a builtin over literals is its value, unless it fails there, and the knockout stops it" {
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    const bool_ty = try f.types.boolTy();
    const i64_ty = try f.types.intTy(.i64);
    const u8_ty = try f.types.intTy(.u8);
    const u128_ty = try f.types.intTy(.u128);
    _ = try f.b.beginRow(&.{}, bool_ty);
    try testing.expectEqual(try f.b.litInt(i64_ty, 3), try f.b.call(.i64, .plus, &.{ try f.b.litInt(i64_ty, 1), try f.b.litInt(i64_ty, 2) }));
    try testing.expectEqual(try f.b.litBool(true), try f.b.call(.i64, .is_lt, &.{ try f.b.litInt(i64_ty, -1), try f.b.litInt(i64_ty, 0) }));
    try testing.expectEqual(try f.b.litBool(false), try f.b.call(.bool_, .not, &.{try f.b.litBool(true)}));
    // A result above the highest `I128` keeps its `U128` bits.
    const top = try f.b.litRef(u128_ty, .{ .int = std.math.maxInt(u128) });
    try testing.expectEqual(top, try f.b.call(.u128, .plus_wrap, &.{ top, try f.b.litRef(u128_ty, .{ .int = 0 }) }));
    // Checked arithmetic that fails at the literals stays a call (C2 keeps the crash).
    const overflow = try f.b.call(.u8, .plus, &.{ try f.b.litInt(u8_ty, 255), try f.b.litInt(u8_ty, 1) });
    try testing.expect(f.store.node(overflow.nodeId()).op == .prim);
    const by_zero = try f.b.call(.i64, .div_trunc, &.{ try f.b.litInt(i64_ty, 1), try f.b.litInt(i64_ty, 0) });
    try testing.expect(f.store.node(by_zero.nodeId()).op == .prim);

    f.b.hooks.knocked_out[ruleIndexArgs("N13j", .prim, 1)] = true;
    const kept = try f.b.call(.i64, .is_eq, &.{ try f.b.litInt(i64_ty, 1), try f.b.litInt(i64_ty, 2) });
    try testing.expect(f.store.node(kept.nodeId()).op == .prim);
    try f.b.endRow(.{ .value = &.{kept} });
}

test "F2, F3: a package function is keyed by its definition, never by a builtin's names" {
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    const i64_ty = try f.types.intTy(.i64);
    // Two packages each define a function their owner names `Num.I64.plus`:
    // one definition index in two modules.
    const in_a: ir.Definition = .{ .module = @splat(1), .def = 7 };
    const in_b: ir.Definition = .{ .module = @splat(2), .def = 7 };
    const a = try f.b.declaredPrim(in_a, "Num.I64", "plus", false);
    const b = try f.b.declaredPrim(in_b, "Num.I64", "plus", false);
    try testing.expect(a != b);
    try testing.expectEqual(a, try f.b.declaredPrim(in_a, "Num.I64", "plus", false));
    // The builtin of those names is the table's entry, and neither function is.
    const table_plus = try f.b.namedPrim("Num.I64", "plus");
    try testing.expectEqual(prims.find(.i64, .plus).?, table_plus);
    try testing.expect(a != table_plus and b != table_plus);
    try testing.expectEqual(ir.PrimOrigin{ .declared = in_b }, f.store.primName(b).origin);

    _ = try f.b.beginRow(&.{i64_ty}, i64_ty);
    // F3: the builtin over literals folds (N13j), and the function of the
    // same names stays a call, because no law of the builtin is its law.
    const one = try f.b.litInt(i64_ty, 1);
    const two = try f.b.litInt(i64_ty, 2);
    try testing.expectEqual(try f.b.litInt(i64_ty, 3), try f.b.primOf(table_plus, &.{ one, two }, i64_ty));
    const unfolded = try f.b.primOf(a, &.{ one, two }, i64_ty);
    try testing.expect(f.store.node(unfolded.nodeId()).op == .prim);
    // F2: two calls of one function over one value are one node, and calls of
    // the two functions are two.
    const x = Ref.rowParam(0);
    const first = try f.b.primOf(a, &.{ x, x }, i64_ty);
    try testing.expectEqual(first, try f.b.primOf(a, &.{ x, x }, i64_ty));
    const other = try f.b.primOf(b, &.{ x, x }, i64_ty);
    try testing.expect(first != other);
    try f.b.endRow(.{ .value = &.{try f.b.primOf(table_plus, &.{ first, other }, i64_ty)} });
}

test "N13q flips a negated integer comparison and leaves floats alone" {
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    const i64_ty = try f.types.intTy(.i64);
    const f64_ty = try f.types.floatTy(.f64);
    const bool_ty = try f.types.boolTy();
    _ = try f.b.beginRow(&.{ i64_ty, i64_ty, f64_ty, f64_ty }, bool_ty);
    const a = Ref.rowParam(0);
    const b = Ref.rowParam(1);
    const lt = try f.b.call(.i64, .is_lt, &.{ a, b });
    const flipped = try f.b.call(.bool_, .not, &.{lt});
    try testing.expectEqual(try f.b.call(.i64, .is_lte, &.{ b, a }), flipped);

    const flt = try f.b.call(.f64, .is_lt, &.{ Ref.rowParam(2), Ref.rowParam(3) });
    const fnot = try f.b.call(.bool_, .not, &.{flt});
    try testing.expectEqual(ir.Op.prim, f.store.node(fnot.nodeId()).op);
    try testing.expectEqual(prims.Method.not, prims.get(ir.PrimId.of(f.store.node(fnot.nodeId()).payload)).method);
    try f.b.endRow(.{ .value = &.{fnot} });
}

test "N13a: a field of a record construction is the component" {
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    const i64_ty = try f.types.intTy(.i64);
    const bool_ty = try f.types.boolTy();
    const rec_ty = try f.types.recordTy(&.{ .{ .name = "x", .ty = i64_ty }, .{ .name = "y", .ty = bool_ty } });
    _ = try f.b.beginRow(&.{ i64_ty, bool_ty }, bool_ty);
    const r = try f.b.record(rec_ty, &.{ Ref.rowParam(0), Ref.rowParam(1) });
    try testing.expectEqual(Ref.rowParam(1), try f.b.field(r, 1));
    try f.b.endRow(.{ .value = &.{Ref.rowParam(1)} });
}

test "rules-off mode builds the redex as written" {
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    const bool_ty = try f.types.boolTy();
    _ = try f.b.beginRow(&.{bool_ty}, bool_ty);
    f.b.hooks.rules_off = true;
    const x = Ref.rowParam(0);
    const twice = try f.b.call(.bool_, .not, &.{try f.b.call(.bool_, .not, &.{x})});
    try testing.expect(twice != x);
    try f.b.endRow(.{ .value = &.{twice} });
}

test "hash-consing reuses a node from an enclosing region, not from a sibling" {
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    const i64_ty = try f.types.intTy(.i64);
    const bool_ty = try f.types.boolTy();
    _ = try f.b.beginRow(&.{ bool_ty, i64_ty }, i64_ty);
    const c = Ref.rowParam(0);
    const x = Ref.rowParam(1);
    const outer = try f.b.call(.i64, .plus_wrap, &.{ x, x });

    const arm0 = try f.b.openArm(c, 0);
    _ = try f.b.openRegion(.operand, &.{});
    try testing.expectEqual(outer, try f.b.call(.i64, .plus_wrap, &.{ x, x }));
    const inner0 = try f.b.call(.i64, .times_wrap, &.{ x, x });
    try f.b.close(.{ .value = &.{try f.b.litBool(true)} });
    try f.b.close(.{ .value = &.{inner0} });

    const arm1 = try f.b.openArm(c, 1);
    const inner1 = try f.b.call(.i64, .times_wrap, &.{ x, x });
    try testing.expect(inner1 != inner0);
    try f.b.close(.{ .value = &.{inner1} });

    const sw = try f.b.switchOn(c, &.{ arm0, arm1 }, &.{}, &.{i64_ty}, &.{});
    try f.b.endRow(.{ .value = &.{sw} });
}

test "an arm's fact is known inside it and forgotten after it" {
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    const bool_ty = try f.types.boolTy();
    _ = try f.b.beginRow(&.{bool_ty}, bool_ty);
    const c = Ref.rowParam(0);
    _ = try f.b.openArm(c, 1);
    try testing.expectEqual(@as(?u32, 1), try f.b.knownKey(c));
    try f.b.close(.{ .value = &.{c} });
    try testing.expectEqual(@as(?u32, null), try f.b.knownKey(c));
    try f.b.endRow(.{ .value = &.{c} });
}

test "N13d: a Bool or tag switch that a dominating arm or an earlier And operand decided is that arm" {
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    const bool_ty = try f.types.boolTy();
    const i64_ty = try f.types.intTy(.i64);
    const union_ty = try f.types.tagUnionTy(&.{ .{ .name = "A", .payload = &.{i64_ty} }, .{ .name = "B", .payload = &.{} } });
    _ = try f.b.beginRow(&.{ bool_ty, i64_ty, i64_ty, bool_ty, bool_ty, union_ty }, i64_ty);
    const p = Ref.rowParam;
    // In the True arm of a switch on c, a switch on c is its True arm.
    const Inner = struct {
        fn on(b: *Builder, scrutinee: Ref, values: [2]Ref, ty: TyId) Allocator.Error!Ref {
            var arms: [2]RegionId = undefined;
            for (&arms, values, 0..) |*a, v, key| {
                a.* = try b.openArmAt(scrutinee, &.{}, @intCast(key));
                try b.close(.{ .value = &.{v} });
            }
            return b.switchOn(scrutinee, &arms, &.{}, &.{ty}, &.{});
        }
    };
    _ = try f.b.openArm(p(0), 1);
    try testing.expectEqual(p(1), try Inner.on(&f.b, p(0), .{ p(2), p(1) }, i64_ty));
    try f.b.close(.{ .value = &.{p(1)} });
    // In an And operand after c, c is True.
    _ = try f.b.openOperand(&.{p(0)}, .and_);
    try testing.expectEqual(p(4), try Inner.on(&f.b, p(0), .{ p(3), p(4) }, bool_ty));
    try f.b.close(.{ .value = &.{p(4)} });
    // In tag B's arm of a switch on u, a switch on u is its B arm.
    _ = try f.b.openTagArm(p(5), try f.types.name("B"));
    try testing.expectEqual(p(2), try Inner.on(&f.b, p(5), .{ p(1), p(2) }, i64_ty));
    try f.b.close(.{ .value = &.{p(2)} });
    // Outside the arms nothing is decided.
    const free = try Inner.on(&f.b, p(0), .{ p(2), p(1) }, i64_ty);
    try testing.expect(free.kind == .node);
    try f.b.endRow(.{ .value = &.{free} });
}

test "N13d on operands: an And or Or operand an earlier operand or a dominating arm decided is removed" {
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    const bool_ty = try f.types.boolTy();
    _ = try f.b.beginRow(&.{ bool_ty, bool_ty }, bool_ty);
    const c = Ref.rowParam(0);
    const d = Ref.rowParam(1);
    try testing.expectEqual(c, try connectiveOf(&f, .and_, c, &.{c}));
    try testing.expectEqual(c, try connectiveOf(&f, .or_, c, &.{c}));
    const cd = try connectiveOf(&f, .and_, c, &.{d});
    var cmp: equal.Comparison = .{ .gpa = testing.allocator, .store = &f.store };
    defer cmp.deinit();
    try testing.expect(try cmp.values(cd, try connectiveOf(&f, .and_, c, &.{ d, c })));
    // In the True arm of a switch on c, c goes from an And, and an And of c alone is True.
    _ = try f.b.openArm(c, 1);
    try testing.expectEqual(d, try connectiveOf(&f, .and_, c, &.{d}));
    try testing.expectEqual(d, try connectiveOf(&f, .and_, d, &.{c}));
    try testing.expectEqual(try f.b.litBool(true), try connectiveOf(&f, .and_, c, &.{c}));
    try f.b.close(.{ .value = &.{d} });
    // In its False arm, c goes from an Or.
    _ = try f.b.openArm(c, 0);
    try testing.expectEqual(d, try connectiveOf(&f, .or_, c, &.{d}));
    try f.b.close(.{ .value = &.{d} });
    try f.b.endRow(.{ .value = &.{cd} });
}

fn switchRuleIndex(step: []const u8, first_arm: table.Arm) usize {
    for (table.rules, 0..) |r, i| {
        if (!std.mem.eql(u8, r.step, step) or r.root != .switch_) continue;
        const arm = r.args[0].bool_switch.arms[0];
        if (std.meta.eql(arm, first_arm)) return i;
    }
    unreachable; // every caller names a switch rule present in the table
}

test "N13i: a switch on a negation swaps its arms, and knocking out N13i and N13s, which covers it, stops it" {
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    const bool_ty = try f.types.boolTy();
    const i64_ty = try f.types.intTy(.i64);
    _ = try f.b.beginRow(&.{ bool_ty, i64_ty, i64_ty }, i64_ty);
    const c = Ref.rowParam(0);
    const nc = try f.b.call(.bool_, .not, &.{c});
    const a0 = try f.b.openArm(nc, 0);
    try f.b.close(.{ .value = &.{Ref.rowParam(1)} });
    const a1 = try f.b.openArm(nc, 1);
    try f.b.close(.{ .value = &.{Ref.rowParam(2)} });
    const sw = f.store.node((try f.b.switchOn(nc, &.{ a0, a1 }, &.{}, &.{i64_ty}, &.{})).nodeId());
    try testing.expectEqual(c, f.store.refSlice(sw.args)[0]);
    try testing.expectEqualSlices(RegionId, &.{ a1, a0 }, f.store.regionSlice(sw.regions));

    f.b.hooks.knocked_out[switchRuleIndex("N13i", .{ .region = 0 })] = true;
    f.b.hooks.knocked_out[ruleIndex("N13s", .switch_)] = true;
    const b0 = try f.b.openArm(nc, 0);
    try f.b.close(.{ .value = &.{Ref.rowParam(1)} });
    const b1 = try f.b.openArm(nc, 1);
    try f.b.close(.{ .value = &.{Ref.rowParam(2)} });
    const kept = f.store.node((try f.b.switchOn(nc, &.{ b0, b1 }, &.{}, &.{i64_ty}, &.{})).nodeId());
    try testing.expectEqual(nc, f.store.refSlice(kept.args)[0]);
    try f.b.endRow(.{ .value = &.{Ref.rowParam(1)} });
}

test "the critical pair of N13q and N13i: a switch on the negation of an integer comparison is one switch by either rule, and each knockout stops its rule" {
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    const i64_ty = try f.types.intTy(.i64);
    _ = try f.b.beginRow(&.{ i64_ty, i64_ty, i64_ty, i64_ty }, i64_ty);
    const a = Ref.rowParam(0);
    const b = Ref.rowParam(1);
    const lt = try f.b.call(.i64, .is_lt, &.{ a, b });
    // The negation as written: N13i takes the switch.
    f.b.hooks.rules_off = true;
    const negated = try f.b.call(.bool_, .not, &.{lt});
    f.b.hooks.rules_off = false;
    // The negation rewritten first: N13q takes the prim, then the switch.
    const lte = try f.b.call(.bool_, .not, &.{lt});
    try testing.expectEqual(try f.b.call(.i64, .is_lte, &.{ b, a }), lte);
    const Arms = struct {
        fn on(fx: *Fixture, scrutinee: Ref, ty: TyId) TestError!Ref {
            const a0 = try fx.b.openArm(scrutinee, 0);
            try fx.b.close(.{ .value = &.{Ref.rowParam(2)} });
            const a1 = try fx.b.openArm(scrutinee, 1);
            try fx.b.close(.{ .value = &.{Ref.rowParam(3)} });
            return fx.b.switchOn(scrutinee, &.{ a0, a1 }, &.{}, &.{ty}, &.{});
        }
    };
    const by_i = try Arms.on(&f, negated, i64_ty);
    const by_q = try Arms.on(&f, lte, i64_ty);
    for ([_]Ref{ by_i, by_q }) |sw| {
        const n = f.store.node(sw.nodeId());
        try testing.expectEqual(lt, f.store.refSlice(n.args)[0]);
        try testing.expectEqual(Ref.rowParam(3), armOf(&f.b, sw, 0));
        try testing.expectEqual(Ref.rowParam(2), armOf(&f.b, sw, 1));
    }
    var cmp: equal.Comparison = .{ .gpa = testing.allocator, .store = &f.store };
    defer cmp.deinit();
    try testing.expect(try cmp.values(by_i, by_q));

    // With N13i and N13s knocked out the switch on the negation stays; with
    // the switch half of N13q knocked out the switch on `is_lte` stays.
    f.b.hooks.knocked_out[switchRuleIndex("N13i", .{ .region = 0 })] = true;
    f.b.hooks.knocked_out[ruleIndex("N13s", .switch_)] = true;
    const kept_negated = try Arms.on(&f, negated, i64_ty);
    try testing.expectEqual(negated, f.store.refSlice(f.store.node(kept_negated.nodeId()).args)[0]);
    f.b.hooks.knocked_out[ruleIndex("N13q", .switch_)] = true;
    const kept_lte = try Arms.on(&f, lte, i64_ty);
    try testing.expectEqual(lte, f.store.refSlice(f.store.node(kept_lte.nodeId()).args)[0]);
    try f.b.endRow(.{ .value = &.{by_i} });
}

test "N13c and N13g: a switch on a known tag is that tag's arm, one on any union with equal arms is the arm, and the knockouts stop them" {
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    const i64_ty = try f.types.intTy(.i64);
    const u_ty = try f.types.tagUnionTy(&.{ .{ .name = "A", .payload = &.{i64_ty} }, .{ .name = "B", .payload = &.{} } });
    _ = try f.b.beginRow(&.{ u_ty, i64_ty, i64_ty }, i64_ty);
    const b_tag = try f.b.tag(u_ty, try f.types.name("B"), &.{});
    const u = Ref.rowParam(0);
    const Case = struct { scrutinee: Ref, arms: [2]Ref, want: Ref, step: []const u8 };
    const cases = [_]Case{
        .{ .scrutinee = b_tag, .arms = .{ Ref.rowParam(1), Ref.rowParam(2) }, .want = Ref.rowParam(2), .step = "N13c" },
        .{ .scrutinee = u, .arms = .{ Ref.rowParam(1), Ref.rowParam(1) }, .want = Ref.rowParam(1), .step = "N13g" },
    };
    for (cases) |c| {
        for ([_]bool{ false, true }) |knocked| {
            f.b.hooks.knocked_out[ruleIndex(c.step, .switch_)] = knocked;
            var arms: [2]RegionId = undefined;
            for (&arms, c.arms, 0..) |*arm, v, key| {
                arm.* = try f.b.openArmAt(c.scrutinee, &.{}, @intCast(key));
                try f.b.close(.{ .value = &.{v} });
            }
            const out = try f.b.switchOn(c.scrutinee, &arms, &.{}, &.{i64_ty}, &.{});
            if (knocked) try testing.expect(out != c.want) else try testing.expectEqual(c.want, out);
        }
        f.b.hooks.knocked_out[ruleIndex(c.step, .switch_)] = false;
    }
    try f.b.endRow(.{ .value = &.{Ref.rowParam(1)} });
}

test "T4.1: a Wrap of an Unwrap is the unwrapped value only when both are one nominal" {
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    const i64_ty = try f.types.intTy(.i64);
    const n_ty = try f.types.nominalTy("N", .builtin, &.{}, i64_ty);
    const m_ty = try f.types.nominalTy("M", .builtin, &.{}, i64_ty);
    _ = try f.b.beginRow(&.{n_ty}, n_ty);
    const x = Ref.rowParam(0);
    const inner = try f.b.unwrap(x);
    try testing.expectEqual(x, try f.b.wrap(n_ty, inner));
    try testing.expect(try f.b.wrap(m_ty, inner) != x);
    try f.b.endRow(.{ .value = &.{x} });
}

test "N13o: a switch whose False arm is False is an And over its True arm" {
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    const bool_ty = try f.types.boolTy();
    _ = try f.b.beginRow(&.{ bool_ty, bool_ty }, bool_ty);
    const c = Ref.rowParam(0);
    const a0 = try f.b.openArm(c, 0);
    try f.b.close(.{ .value = &.{try f.b.litBool(false)} });
    const a1 = try f.b.openArm(c, 1);
    try f.b.close(.{ .value = &.{Ref.rowParam(1)} });
    const out = try f.b.switchOn(c, &.{ a0, a1 }, &.{}, &.{bool_ty}, &.{});
    const n = f.store.node(out.nodeId());
    try testing.expectEqual(Op.and_, n.op);
    try testing.expectEqualSlices(RegionId, &.{a1}, f.store.regionSlice(n.regions));
    try testing.expectEqual(ir.RegionKind.operand, f.store.region(a1).kind);
    try f.b.endRow(.{ .value = &.{out} });

    var report = try @import("verify.zig").verifyAll(testing.allocator, &f.store, &f.types);
    defer report.deinit();
    for (report.messages.items) |m| std.debug.print("{s}\n", .{m});
    try testing.expect(report.ok());
}

test "N13e: a switch on a Bool whose arms are False and True is its scrutinee" {
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    const bool_ty = try f.types.boolTy();
    _ = try f.b.beginRow(&.{bool_ty}, bool_ty);
    const c = Ref.rowParam(0);
    const a0 = try f.b.openArm(c, 0);
    try f.b.close(.{ .value = &.{try f.b.litBool(false)} });
    const a1 = try f.b.openArm(c, 1);
    try f.b.close(.{ .value = &.{try f.b.litBool(true)} });
    const out = try f.b.make(.{ .op = .switch_, .payload = 2, .args = &.{c}, .tys = &.{bool_ty}, .regions = &.{ a0, a1 } });
    try testing.expectEqual(c, out);
    try f.b.endRow(.{ .value = &.{out} });
}

fn verifyOk(f: *Fixture) (Allocator.Error || error{TestUnexpectedResult})!void {
    var report = try @import("verify.zig").verifyAll(testing.allocator, &f.store, &f.types);
    defer report.deinit();
    for (report.messages.items) |m| std.debug.print("{s}\n", .{m});
    try testing.expect(report.ok());
}

test "N13p: And(True, b) is b, with b's nodes built where the And was" {
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    const bool_ty = try f.types.boolTy();
    const i64_ty = try f.types.intTy(.i64);
    const row = try f.b.beginRow(&.{ i64_ty, i64_ty }, bool_ty);
    const t = try f.b.litBool(true);
    const operand = try f.b.openOperand(&.{t}, .and_);
    const lt = try f.b.call(.i64, .is_lt, &.{ Ref.rowParam(0), try f.b.call(.i64, .plus_wrap, &.{ Ref.rowParam(1), Ref.rowParam(1) }) });
    try f.b.close(.{ .value = &.{lt} });
    const out = try f.b.andOf(t, &.{operand});
    const n = f.store.node(out.nodeId());
    try testing.expectEqual(prims.Method.is_lt, prims.get(ir.PrimId.of(n.payload)).method);
    try testing.expectEqual(f.store.row(row).body, n.region);
    try f.b.endRow(.{ .value = &.{out} });
    try verifyOk(&f);

    f.b.hooks.knocked_out[ruleIndexResult("N13p", .and_)] = true;
    _ = try f.b.beginRow(&.{bool_ty}, bool_ty);
    const operand2 = try f.b.openOperand(&.{t}, .and_);
    try f.b.close(.{ .value = &.{Ref.rowParam(0)} });
    const kept = try f.b.andOf(try f.b.litBool(true), &.{operand2});
    try testing.expectEqual(Op.and_, f.store.node(kept.nodeId()).op);
    try f.b.endRow(.{ .value = &.{kept} });
}

fn ruleIndexResult(step: []const u8, result: std.meta.Tag(table.Tmpl)) usize {
    for (table.rules, 0..) |r, i| {
        if (std.mem.eql(u8, r.step, step) and r.result == result) return i;
    }
    unreachable; // every caller names a result kind present in the table
}

// `if a { if b { x + 1 } else { y * 2 } } else { y * 2 }`, each arm computing
// its own nodes. `x_reads_t` makes the inner True arm read a node of the
// outer True arm.
fn buildNested(f: *Fixture, x_reads_t: bool) Allocator.Error!struct { row: RowId, out: Ref } {
    const bool_ty = try f.types.boolTy();
    const i64_ty = try f.types.intTy(.i64);
    const row = try f.b.beginRow(&.{ bool_ty, i64_ty, i64_ty, i64_ty }, i64_ty);
    const a = try f.b.call(.i64, .is_lt, &.{ Ref.rowParam(1), Ref.rowParam(3) });
    const y_arm = try f.b.openArm(a, 0);
    try f.b.close(.{ .value = &.{try f.b.call(.i64, .times_wrap, &.{ Ref.rowParam(2), try f.b.litInt(i64_ty, 2) })} });
    const t_arm = try f.b.openArm(a, 1);
    const shared = try f.b.call(.i64, .plus_wrap, &.{ Ref.rowParam(1), Ref.rowParam(3) });
    const b = try f.b.call(.i64, .is_lt, &.{ shared, Ref.rowParam(2) });
    const y2 = try f.b.openArm(b, 0);
    try f.b.close(.{ .value = &.{try f.b.call(.i64, .times_wrap, &.{ Ref.rowParam(2), try f.b.litInt(i64_ty, 2) })} });
    const x_arm = try f.b.openArm(b, 1);
    const base = if (x_reads_t) shared else Ref.rowParam(1);
    // Another builtin than `shared`'s, so N15a does not flatten the read away.
    try f.b.close(.{ .value = &.{try f.b.call(.i64, .bitwise_xor, &.{ base, try f.b.litInt(i64_ty, 1) })} });
    const inner = try f.b.switchOn(b, &.{ y2, x_arm }, &.{}, &.{i64_ty}, &.{});
    try f.b.close(.{ .value = &.{inner} });
    const out = try f.b.switchOn(a, &.{ y_arm, t_arm }, &.{}, &.{i64_ty}, &.{});
    try f.b.endRow(.{ .value = &.{out} });
    return .{ .row = row, .out = out };
}

test "N7d: nested ifs sharing the else arm become one switch on And, and compute what they did" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    const merged = try buildNested(&f, false);
    const sw = f.store.node(merged.out.nodeId());
    try testing.expectEqual(Op.switch_, sw.op);
    try testing.expectEqual(Op.and_, f.store.node(f.store.refSlice(sw.args)[0].nodeId()).op);
    try verifyOk(&f);

    var g: Fixture = undefined;
    g.init();
    defer g.deinit();
    g.b.hooks.rules_off = true;
    const nested = try buildNested(&g, false);

    const eval = @import("eval.zig");
    var e1 = try eval.Evaluator.init(arena.allocator(), &f.store, &f.types, .strict);
    var e2 = try eval.Evaluator.init(arena.allocator(), &g.store, &g.types, .strict);
    for ([_]i256{ -3, 0, 4 }) |x| for ([_]i256{ -1, 2 }) |y| for ([_]i256{ -2, 5 }) |z| {
        const args = [_]eval.Value{ .{ .bool_ = false }, .{ .int = x }, .{ .int = y }, .{ .int = z } };
        try testing.expect((try e1.run(merged.row, &args)).eql(try e2.run(nested.row, &args)));
    };
}

test "N7d leaves the nesting when the inner arm reads what the outer arm computes" {
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    const kept = try buildNested(&f, true);
    const sw = f.store.node(kept.out.nodeId());
    try testing.expectEqual(Op.switch_, sw.op);
    try testing.expectEqual(Op.prim, f.store.node(f.store.refSlice(sw.args)[0].nodeId()).op);
    try verifyOk(&f);
}

// `ab` is the union `[A(I64), B]`.
const ParamTy = enum { bool_, i64, ab, n, pair };

fn tyOf(f: *Fixture, p: ParamTy) Allocator.Error!TyId {
    return switch (p) {
        .bool_ => f.types.boolTy(),
        .i64 => f.types.intTy(.i64),
        .ab => f.types.tagUnionTy(&.{ .{ .name = "A", .payload = &.{try f.types.intTy(.i64)} }, .{ .name = "B", .payload = &.{} } }),
        .n => f.types.nominalTy("N", .builtin, &.{}, try f.types.intTy(.i64)),
        .pair => f.types.recordTy(&.{ .{ .name = "a", .ty = try f.types.intTy(.i64) }, .{ .name = "b", .ty = try f.types.intTy(.i64) } }),
    };
}

// The `d`th test input of a parameter of `p`: `Bool` takes 2, `I64` 3,
// `[A(I64), B]` 3 (`B`, `A(0)`, `A(1)`), the nominal `N` over `I64` 3, and
// the record `{ a : I64, b : I64 }` 3. Each fixture names `A` and `B` first,
// so their names are one id in every fixture.
fn inputOf(f: *Fixture, p: ParamTy, d: usize) Allocator.Error!@import("eval.zig").Value {
    const zero = [_]@import("eval.zig").Value{.{ .int = 0 }};
    const one = [_]@import("eval.zig").Value{.{ .int = 1 }};
    const pairs = [3][2]@import("eval.zig").Value{ .{ .{ .int = 0 }, .{ .int = 1 } }, .{ .{ .int = 1 }, .{ .int = 1 } }, .{ .{ .int = -1 }, .{ .int = 2 } } };
    return switch (p) {
        .bool_ => .{ .bool_ = d == 1 },
        .i64 => .{ .int = @as(i256, @intCast(d)) - 1 },
        .ab => if (d == 0) .{ .tag = .{ .name = try f.types.name("B"), .payload = &.{} } } else .{ .tag = .{ .name = try f.types.name("A"), .payload = if (d == 1) &zero else &one } },
        .n => .{ .int = @as(i256, @intCast(d)) - 1 },
        .pair => .{ .agg = &pairs[d] },
    };
}

fn inputCount(p: ParamTy) usize {
    return if (p == .bool_) 2 else 3;
}

const Build = *const fn (f: *Fixture) Allocator.Error!Ref;

// Build one row with rules on, less `knocked`, and with rules off; the first
// dumps as `want`, and both compute one value on every input.
fn expectRewrite(params: []const ParamTy, result: ParamTy, build: Build, knocked: []const usize, want: []const u8) (@import("eval.zig").Error || std.Io.Writer.Error || error{ TestExpectedEqual, TestUnexpectedResult })!void {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    var g: Fixture = undefined;
    g.init();
    defer g.deinit();
    for (knocked) |k| f.b.hooks.knocked_out[k] = true;
    g.b.hooks.rules_off = true;
    var rows: [2]RowId = undefined;
    for ([_]*Fixture{ &f, &g }, &rows) |x, *row| {
        var tys: [6]TyId = undefined;
        for (params, tys[0..params.len]) |p, *t| t.* = try tyOf(x, p);
        row.* = try x.b.beginRow(tys[0..params.len], try tyOf(x, result));
        try x.b.endRow(.{ .value = &.{try build(x)} });
    }
    try verifyOk(&f);

    var out: std.Io.Writer.Allocating = .init(testing.allocator);
    defer out.deinit();
    try @import("dump.zig").dumpRow(&out.writer, &f.store, &f.types, rows[0]);
    try testing.expectEqualStrings(want, out.written());

    const eval = @import("eval.zig");
    var e1 = try eval.Evaluator.init(arena.allocator(), &f.store, &f.types, .strict);
    var e2 = try eval.Evaluator.init(arena.allocator(), &g.store, &g.types, .strict);
    var args: [6]eval.Value = undefined;
    var digits: [6]usize = @splat(0);
    while (true) {
        for (params, args[0..params.len], digits[0..params.len]) |p, *a, d| a.* = try inputOf(&f, p, d);
        try testing.expect((try e1.run(rows[0], args[0..params.len])).eql(try e2.run(rows[1], args[0..params.len])));
        var i: usize = 0;
        while (i < params.len) : (i += 1) {
            digits[i] += 1;
            if (digits[i] < inputCount(params[i])) break;
            digits[i] = 0;
        }
        if (i == params.len) break;
    }
}

// Build one row with the rules on and N13v on or knocked out (`off`), and
// one with the rules off; `check` reads the first row's result, and both
// compute one value on every input.
fn expectSink(params: []const ParamTy, result: ParamTy, build: Build, off: bool, check: *const fn (*Fixture, Ref, bool) TestError!void) (@import("eval.zig").Error || TestError)!void {
    return expectSinkOff(.sink_op, params, result, build, off, check);
}

// `expectSink` with `algorithm` off where `off` is set.
fn expectSinkOff(algorithm: Algorithm, params: []const ParamTy, result: ParamTy, build: Build, off: bool, check: *const fn (*Fixture, Ref, bool) TestError!void) (@import("eval.zig").Error || TestError)!void {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    var g: Fixture = undefined;
    g.init();
    defer g.deinit();
    if (off) f.b.hooks.algorithms_off.insert(algorithm);
    g.b.hooks.rules_off = true;
    var rows: [2]RowId = undefined;
    var out: Ref = undefined;
    for ([_]*Fixture{ &f, &g }, &rows, 0..) |x, *row, i| {
        var tys: [6]TyId = undefined;
        for (params, tys[0..params.len]) |p, *t| t.* = try tyOf(x, p);
        row.* = try x.b.beginRow(tys[0..params.len], try tyOf(x, result));
        const v = try build(x);
        if (i == 0) out = v;
        try x.b.endRow(.{ .value = &.{v} });
    }
    try verifyOk(&f);
    try check(&f, out, off);
    const eval = @import("eval.zig");
    var e1 = try eval.Evaluator.init(arena.allocator(), &f.store, &f.types, .strict);
    var e2 = try eval.Evaluator.init(arena.allocator(), &g.store, &g.types, .strict);
    var args: [6]eval.Value = undefined;
    var digits: [6]usize = @splat(0);
    while (true) {
        for (params, args[0..params.len], digits[0..params.len]) |p, *a, d| a.* = try inputOf(&f, p, d);
        try testing.expect((try e1.run(rows[0], args[0..params.len])).eql(try e2.run(rows[1], args[0..params.len])));
        var i: usize = 0;
        while (i < params.len) : (i += 1) {
            digits[i] += 1;
            if (digits[i] < inputCount(params[i])) break;
            digits[i] = 0;
        }
        if (i == params.len) break;
    }
}

// `op(s, rest...)` over the switch `s`, which the op reads alone, as the
// rebuild says when nothing else reads `s`.
fn soleCall(f: *Fixture, owner: prims.Owner, method: prims.Method, s: Ref, rest: []const Ref) Allocator.Error!Ref {
    var args: [4]Ref = undefined;
    args[0] = s;
    @memcpy(args[1 .. 1 + rest.len], rest);
    f.b.sole_reads = &.{s};
    defer f.b.sole_reads = &.{};
    return f.b.call(owner, method, args[0 .. 1 + rest.len]);
}

// A switch on the tag of `u`, a `[A(I64), B]`, with arm values `a` and `b`.
fn abSwitchOf(f: *Fixture, u: Ref, a: Ref, b: Ref, ty: TyId) Allocator.Error!Ref {
    const names = [_]NameId{ try f.types.name("A"), try f.types.name("B") };
    var arms: [2]RegionId = undefined;
    for (&arms, names, [_]Ref{ a, b }) |*arm, name, v| {
        arm.* = try f.b.openTagArm(u, name);
        try f.b.close(.{ .value = &.{v} });
    }
    return f.b.tagSwitchOn(u, &names, &arms, &.{}, &.{ty});
}

// Whether `ref` reads, through operands and region ends, a node of `op`
// whose operand `k` is a switch.
fn opOverSwitch(f: *Fixture, ref: Ref, op: Op, k: usize) bool {
    var stack: [64]Ref = undefined;
    var len: usize = 1;
    stack[0] = ref;
    var steps: usize = 0;
    while (len > 0 and steps < 256) : (steps += 1) {
        len -= 1;
        const nd = f.b.nodeOf(stack[len]) orelse continue;
        const args = f.store.refSlice(nd.args);
        if (nd.op == op and args.len > k) if (f.b.nodeOf(args[k])) |a| if (a.op == .switch_) return true;
        for (args) |a| if (len < stack.len) {
            stack[len] = a;
            len += 1;
        };
        for (f.store.regionSlice(nd.regions)) |r| for (f.store.refSlice(f.store.region(r).end.refs)) |a| if (len < stack.len) {
            stack[len] = a;
            len += 1;
        };
    }
    return false;
}

// The rows of N13v's tests. `(if c 1 else 0) == 1`, as `is_eq(switch_(c, 0, 1), 1)`.
fn eqOfBoolSwitch(f: *Fixture) Allocator.Error!Ref {
    const i64_ty = try f.types.intTy(.i64);
    const one = try f.b.litInt(i64_ty, 1);
    return soleCall(f, .i64, .is_eq, try switchOf(f, Ref.rowParam(0), try f.b.litInt(i64_ty, 0), one, i64_ty), &.{one});
}

// `(match u { A(_) => 1, B => 0 }) == 1`.
fn eqOfTagSwitch(f: *Fixture) Allocator.Error!Ref {
    const i64_ty = try f.types.intTy(.i64);
    const one = try f.b.litInt(i64_ty, 1);
    return soleCall(f, .i64, .is_eq, try abSwitchOf(f, Ref.rowParam(0), one, try f.b.litInt(i64_ty, 0), i64_ty), &.{one});
}

// `(match x { 3 => 1, _ => 0 }) == 1`.
fn eqOfLitSwitch(f: *Fixture) Allocator.Error!Ref {
    const i64_ty = try f.types.intTy(.i64);
    const one = try f.b.litInt(i64_ty, 1);
    const sw = litSwitchOf(&f.b, Ref.rowParam(0), &.{3}, &.{ one, try f.b.litInt(i64_ty, 0) }, NoInner{}) catch |e| switch (e) {
        error.OutOfMemory => return error.OutOfMemory,
        error.TestExpectedEqual => unreachable, // NoInner builds no inner arm, so no check runs
    };
    return soleCall(f, .i64, .is_eq, sw, &.{one});
}

// N13v fired: no op over a switch is left; with N13v off, the op stays.
fn sankIsEq(f: *Fixture, out: Ref, off: bool) TestError!void {
    try testing.expectEqual(off, opOverSwitch(f, out, .prim, 0));
}

test "N13v: a comparison over a Bool, a tag or a literal switch whose arms fold goes into the arms, and the knockout stops it" {
    for ([_]bool{ false, true }) |off| {
        try expectSink(&.{.bool_}, .bool_, eqOfBoolSwitch, off, sankIsEq);
        try expectSink(&.{.ab}, .bool_, eqOfTagSwitch, off, sankIsEq);
        try expectSink(&.{.i64}, .bool_, eqOfLitSwitch, off, sankIsEq);
    }
}

// The params of a merge row's nested switches (`nestedOf`): `Bool`
// parameter `k` for variable `k` < 3, `I64` parameters 3 and 4 for arms 0
// and 1, and `I64` parameters from 5 on for the scrutinees of a mirror
// row's literal switches, in the order the pattern reaches them.
const NestedParams = struct {
    f: *Fixture,
    next: u32 = 5,
};

// The switch that pattern `p` of a merge row describes, over `ps`: a `Bool`
// switch on a `Bool` parameter, or a literal switch keyed by 3.
fn nestedOf(ps: *NestedParams, p: table.Pat) Allocator.Error!Ref {
    const f = ps.f;
    const i64_ty = try f.types.intTy(.i64);
    const sp = Builder.switchPat(p);
    const s = if (sp.key == null) Ref.rowParam(sp.scrutinee) else blk: {
        defer ps.next += 1;
        break :blk Ref.rowParam(@intCast(ps.next));
    };
    const key = [_]u32{(try f.b.internLit(i64_ty, .{ .int = 3 })).index()};
    const keys: []const u32 = if (sp.key == null) &.{} else &key;
    var arms: [2]RegionId = undefined;
    for (sp.arms, &arms, 0..) |a, *arm, i| {
        arm.* = try f.b.openPatArm(sp, s, keys, @intCast(i));
        const v = switch (a) {
            .region => |k| Ref.rowParam(3 + @as(u30, k)),
            .value => |inner| try nestedOf(ps, inner.*),
            .lit => unreachable, // merge rows hold no literal arms
        };
        try f.b.close(.{ .value = &.{v} });
    }
    return f.b.switchOn(s, &arms, &.{}, &.{i64_ty}, keys);
}

// The link between N7d and N13v's N7d mirror: for every merge row and every
// literal-switch mirror of one, the nested switches of the row's pattern
// merge, and the merged switch read through a merge row's result builds the
// nested switches again. A new merge row in a form that `readMerge` does not
// read fails here.
test "every N7d merge row reads back to its nested switches" {
    var rows_seen: usize = 0;
    for (table.rules, 0..) |rule, i| {
        if (!table.mergeRow(rule)) continue;
        rows_seen += 1;
        var f: Fixture = undefined;
        f.init();
        defer f.deinit();
        const i64_ty = try f.types.intTy(.i64);
        const bool_ty = try f.types.boolTy();
        _ = try f.b.beginRow(&.{ bool_ty, bool_ty, bool_ty, i64_ty, i64_ty, i64_ty, i64_ty, i64_ty }, i64_ty);
        var ps: NestedParams = .{ .f = &f };
        const merged = try nestedOf(&ps, rule.args[0]);
        try testing.expectEqual(@as(u32, 1), f.b.hooks.fired[i]);
        // The nested switches stay apart with every N7d row knocked out.
        for (table.rules, 0..) |r, k| if (std.mem.startsWith(u8, r.step, "N7d")) {
            f.b.hooks.knocked_out[k] = true;
        };
        ps = .{ .f = &f };
        const nested = try nestedOf(&ps, rule.args[0]);
        try testing.expect(nested != merged);
        // Other rows can rewrite the merged switch, as N13s flips a
        // scrutinee `!a or b` to `a and !b`, so any merge row may read it.
        var read_back = false;
        for (table.rules) |r| if (table.mergeRow(r)) for (1..4) |split| {
            const m = f.b.readMerge(r, merged.nodeId(), @intCast(split)) orelse continue;
            const parts = try f.b.buildNested(m, null);
            const back = try f.b.switchOn(parts.scrutinee, &parts.arms, &.{}, &.{i64_ty}, parts.keys());
            if (back == nested) read_back = true;
        };
        if (!read_back) std.debug.print("merge row {d} ({s}) does not read back\n", .{ i, rule.step });
        try testing.expect(read_back);
        try f.b.endRow(.{ .value = &.{nested} });
    }
    // Rows 1 to 4, 9 and 10, and their mirrors.
    try testing.expect(rows_seen > 6);
}

// `plus_wrap(match x { 1 => a, 2 => b, _ => 0 }, y)`: two arms keep the op.
fn plusOfThreeArms(f: *Fixture) Allocator.Error!Ref {
    const i64_ty = try f.types.intTy(.i64);
    const sw = litSwitchOf(&f.b, Ref.rowParam(0), &.{ 1, 2 }, &.{ Ref.rowParam(1), Ref.rowParam(2), try f.b.litInt(i64_ty, 0) }, NoInner{}) catch |e| switch (e) {
        error.OutOfMemory => return error.OutOfMemory,
        error.TestExpectedEqual => unreachable, // NoInner builds no inner arm, so no check runs
    };
    return soleCall(f, .i64, .plus_wrap, sw, &.{Ref.rowParam(3)});
}

// `plus_wrap(if c x else 0, y)`: arm `False` is `y`, a second read of the
// other operand beside the op arm `True` keeps.
fn plusOfIdentityArm(f: *Fixture) Allocator.Error!Ref {
    const i64_ty = try f.types.intTy(.i64);
    return soleCall(f, .i64, .plus_wrap, try switchOf(f, Ref.rowParam(0), try f.b.litInt(i64_ty, 0), Ref.rowParam(1), i64_ty), &.{Ref.rowParam(2)});
}

// `(if c 1 else 0) == 1` where another node reads the switch.
fn eqOfSharedSwitch(f: *Fixture) Allocator.Error!Ref {
    const i64_ty = try f.types.intTy(.i64);
    const one = try f.b.litInt(i64_ty, 1);
    const sw = try switchOf(f, Ref.rowParam(0), try f.b.litInt(i64_ty, 0), one, i64_ty);
    return f.b.call(.i64, .is_eq, &.{ sw, one });
}

// `if d { (if c 1 else 0) == 1 } else { False }`, the switch built outside
// the arm the comparison stands in.
fn eqOfOuterSwitch(f: *Fixture) Allocator.Error!Ref {
    const i64_ty = try f.types.intTy(.i64);
    const one = try f.b.litInt(i64_ty, 1);
    const sw = try switchOf(f, Ref.rowParam(0), try f.b.litInt(i64_ty, 0), one, i64_ty);
    const a0 = try f.b.openArm(Ref.rowParam(1), 0);
    try f.b.close(.{ .value = &.{try f.b.litBool(false)} });
    const a1 = try f.b.openArm(Ref.rowParam(1), 1);
    try f.b.close(.{ .value = &.{try soleCall(f, .i64, .is_eq, sw, &.{one})} });
    return f.b.switchOn(Ref.rowParam(1), &.{ a0, a1 }, &.{}, &.{try f.types.boolTy()}, &.{});
}

// N13v did not fire: the op over the switch stays.
fn keptPlus(f: *Fixture, out: Ref, _: bool) TestError!void {
    try testing.expect(opOverSwitch(f, out, .prim, 0));
}

fn keptIsEq(f: *Fixture, out: Ref, _: bool) TestError!void {
    try testing.expect(opOverSwitch(f, out, .prim, 0));
}

test "N13v leaves an op that two arms of a three-arm switch keep" {
    try expectSink(&.{ .i64, .i64, .i64, .i64 }, .i64, plusOfThreeArms, false, keptPlus);
}

test "N13v leaves an op whose folded arm reads the other operand again" {
    try expectSink(&.{ .bool_, .i64, .i64 }, .i64, plusOfIdentityArm, false, keptPlus);
}

test "N13v leaves a switch that another node reads" {
    try expectSink(&.{.bool_}, .bool_, eqOfSharedSwitch, false, keptIsEq);
}

test "N13v leaves a switch outside the region the op stands in" {
    try expectSink(&.{ .bool_, .bool_ }, .bool_, eqOfOuterSwitch, false, keptIsEq);
}

// A scrutinee that can crash: `x + y < z` over a checked `plus`.
fn crashingTest(f: *Fixture) Allocator.Error!Ref {
    return f.b.call(.i64, .is_lt, &.{ try f.b.call(.i64, .plus, &.{ Ref.rowParam(0), Ref.rowParam(1) }), Ref.rowParam(2) });
}

// `(if x + y < z 1 else 0) <= 0`: `is_lte` is not injective.
fn lteOnCrashingTest(f: *Fixture) Allocator.Error!Ref {
    const i64_ty = try f.types.intTy(.i64);
    const sw = try switchOf(f, try crashingTest(f), try f.b.litInt(i64_ty, 0), try f.b.litInt(i64_ty, 1), i64_ty);
    return soleCall(f, .i64, .is_lte, sw, &.{try f.b.litInt(i64_ty, 0)});
}

// `(if x + y < z 1 else 0) + 5`: checked `plus` is injective and strict.
fn plusOnCrashingTest(f: *Fixture) Allocator.Error!Ref {
    const i64_ty = try f.types.intTy(.i64);
    const sw = try switchOf(f, try crashingTest(f), try f.b.litInt(i64_ty, 0), try f.b.litInt(i64_ty, 1), i64_ty);
    return soleCall(f, .i64, .plus, sw, &.{try f.b.litInt(i64_ty, 5)});
}

fn sankPlus(f: *Fixture, out: Ref, off: bool) TestError!void {
    try testing.expectEqual(off, opOverSwitch(f, out, .prim, 0));
}

test "N13v on a scrutinee that can crash: an injective op goes into the arms and another op stays, and the knockout stops it" {
    try expectSink(&.{ .i64, .i64, .i64 }, .bool_, lteOnCrashingTest, false, keptIsEq);
    for ([_]bool{ false, true }) |off| try expectSink(&.{ .i64, .i64, .i64 }, .i64, plusOnCrashingTest, off, sankPlus);
}

// `(match u { A(_) => x, B => False }) and x`, the `And` over the switch the
// rebuild says it reads alone. A `Bool` scrutinee would make the switch an
// `And` first (N13o).
fn andOfSwitch(f: *Fixture) Allocator.Error!Ref {
    const sw = try abSwitchOf(f, Ref.rowParam(0), Ref.rowParam(1), try f.b.litBool(false), try f.types.boolTy());
    const r = try f.b.openOperand(&.{sw}, .and_);
    try f.b.close(.{ .value = &.{Ref.rowParam(1)} });
    f.b.sole_reads = &.{sw};
    defer f.b.sole_reads = &.{};
    return f.b.andOf(sw, &.{r});
}

// N13v fired: no `And` reads a switch as its first operand.
fn sankAnd(f: *Fixture, out: Ref, off: bool) TestError!void {
    try testing.expectEqual(off, opOverSwitch(f, out, .and_, 0));
}

test "N13v over And: the operands after the switch go into its arms, and the knockout stops it" {
    for ([_]bool{ false, true }) |off| try expectSink(&.{ .ab, .bool_ }, .bool_, andOfSwitch, off, sankAnd);
}

// `p and (match u { A(_) => x, B => False }) and x`, the switch in operand
// region 1, which only that region's end reads. With `last`, the `x` after
// it is left out, so the switch ends the `And`.
fn andOfLaterSwitchWith(f: *Fixture, last: bool) Allocator.Error!Ref {
    const p = Ref.rowParam;
    var regions: [2]RegionId = undefined;
    regions[0] = try f.b.openOperand(&.{p(2)}, .and_);
    const sw = try abSwitchOf(f, p(0), p(1), try f.b.litBool(false), try f.types.boolTy());
    try f.b.close(.{ .value = &.{sw} });
    if (!last) {
        regions[1] = try f.b.openOperand(&.{p(2)}, .and_);
        try f.b.close(.{ .value = &.{p(1)} });
    }
    f.b.sole_reads = &.{sw};
    defer f.b.sole_reads = &.{};
    return f.b.andOf(p(2), regions[0..if (last) 1 else 2]);
}

fn andOfLaterSwitch(f: *Fixture) Allocator.Error!Ref {
    return andOfLaterSwitchWith(f, false);
}

fn andEndingInSwitch(f: *Fixture) Allocator.Error!Ref {
    return andOfLaterSwitchWith(f, true);
}

// N13v fired: the `And` has one operand region left, which ends in the
// switch, and no `x` follows it.
fn sankLaterOperand(f: *Fixture, out: Ref, off: bool) TestError!void {
    const nd = f.b.nodeOf(out).?;
    try testing.expectEqual(Op.and_, nd.op);
    try testing.expectEqual(@as(usize, if (off) 2 else 1), f.store.regionSlice(nd.regions).len);
}

// The last operand's switch stays as it is: there is nothing to move.
fn keptLastOperand(f: *Fixture, out: Ref, _: bool) TestError!void {
    const nd = f.b.nodeOf(out).?;
    try testing.expectEqual(Op.and_, nd.op);
    const regions = f.store.regionSlice(nd.regions);
    try testing.expectEqual(@as(usize, 1), regions.len);
    try testing.expectEqual(f.store.region(regions[0]).owner, out.nodeId());
    try testing.expectEqual(@as(u32, 0), f.b.hooks.algorithms_fired.get(.sink_op));
}

test "N13v over a later And operand: the operands after it go into its arms in its own region, and the knockout stops it" {
    for ([_]bool{ false, true }) |off| try expectSink(&.{ .ab, .bool_, .bool_ }, .bool_, andOfLaterSwitch, off, sankLaterOperand);
}

test "N13v leaves an And whose last operand is the switch, which has no later operand to move" {
    try expectSink(&.{ .ab, .bool_, .bool_ }, .bool_, andEndingInSwitch, false, keptLastOperand);
}

// `match (if c x else 1) { 1 => a, _ => b }`: the switch's arms are not all
// literals, so case-of-case leaves it, and N13v's mirror takes it.
fn keyTestOfSwitch(f: *Fixture) Allocator.Error!Ref {
    const i64_ty = try f.types.intTy(.i64);
    const sw = try switchOf(f, Ref.rowParam(0), Ref.rowParam(1), try f.b.litInt(i64_ty, 1), i64_ty);
    f.b.sole_reads = &.{sw};
    defer f.b.sole_reads = &.{};
    return litSwitchOf(&f.b, sw, &.{1}, &.{ Ref.rowParam(2), Ref.rowParam(3) }, NoInner{}) catch |e| switch (e) {
        error.OutOfMemory => return error.OutOfMemory,
        error.TestExpectedEqual => unreachable, // NoInner builds no inner arm, so no check runs
    };
}

// The mirror fired: no literal switch on a switch's output is left.
fn sankKeyTest(f: *Fixture, out: Ref, off: bool) TestError!void {
    const nd = f.b.nodeOf(out).?;
    try testing.expectEqual(Op.switch_, nd.op);
    const on_switch = if (f.b.nodeOf(f.store.refSlice(nd.args)[0])) |s| s.op == .switch_ else false;
    try testing.expectEqual(off, nd.aux.len == 1 and on_switch);
}

test "N13v's N13n mirror: a match on one key of a switch's output is a Bool switch on the sunk comparison, and the knockout stops it" {
    for ([_]bool{ false, true }) |off| try expectSink(&.{ .bool_, .i64, .i64, .i64 }, .i64, keyTestOfSwitch, off, sankKeyTest);
}

// `match (match u { A(_) => x, B => 1 }) { 1 => a, _ => b }`: a literal
// switch with one key on a switch that only it reads.
fn keyTestOfTagSwitch(f: *Fixture) Allocator.Error!Ref {
    const i64_ty = try f.types.intTy(.i64);
    const sw = try abSwitchOf(f, Ref.rowParam(0), Ref.rowParam(1), try f.b.litInt(i64_ty, 1), i64_ty);
    f.b.sole_reads = &.{sw};
    defer f.b.sole_reads = &.{};
    return litSwitchOf(&f.b, sw, &.{1}, &.{ Ref.rowParam(2), Ref.rowParam(3) }, NoInner{}) catch |e| switch (e) {
        error.OutOfMemory => return error.OutOfMemory,
        error.TestExpectedEqual => unreachable, // NoInner builds no inner arm, so no check runs
    };
}

test "N13v's N13n mirror lowers key_tests_of_switches and the measure, though it adds nodes" {
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    var g: Fixture = undefined;
    g.init();
    defer g.deinit();
    g.b.hooks.algorithms_off.insert(.sink_op);
    var rows: [2]RowId = undefined;
    for ([_]*Fixture{ &f, &g }, &rows) |x, *row| {
        row.* = try x.b.beginRow(&.{ try tyOf(x, .ab), try x.types.intTy(.i64), try x.types.intTy(.i64), try x.types.intTy(.i64) }, try x.types.intTy(.i64));
        try x.b.endRow(.{ .value = &.{try keyTestOfTagSwitch(x)} });
    }
    try verifyOk(&f);
    try testing.expectEqual(@as(u32, 1), f.b.hooks.algorithms_fired.get(.sink_op));
    var m: [2]measure.Measure = undefined;
    for ([_]*Fixture{ &f, &g }, rows, &m) |x, row, *out| {
        var live = try @import("live.zig").ofStore(testing.allocator, &x.store);
        defer live.deinit(testing.allocator);
        var calls = scalar.Cache.init(testing.allocator, &x.store, &x.types, live);
        defer calls.deinit();
        out.* = try measure.ofRow(testing.allocator, &x.store, &x.types, live, &calls, row, false, .full);
    }
    try testing.expectEqual(@as(u64, 0), m[0].get(.key_tests_of_switches));
    try testing.expectEqual(@as(u64, 1), m[1].get(.key_tests_of_switches));
    try testing.expect(m[0].get(.nodes) > m[1].get(.nodes));
    try testing.expectEqual(std.math.Order.lt, m[0].order(m[1]));
}

// The rows of the tests of N13v's N7d mirror, over `d`, `c`, `y`, `e`: the
// switch `switch_(q, y, 8)` that case 136's `if q 8 else y` builds.
fn yOr8(f: *Fixture, q: Ref) Allocator.Error!Ref {
    const i64_ty = try f.types.intTy(.i64);
    return switchOf(f, q, Ref.rowParam(2), try f.b.litInt(i64_ty, 8), i64_ty);
}

// `is_lt(switch_(q, y, 8), switch_(c, y, 8))`, the op the only reader of
// the switch on `q`.
fn ltOfMerged(f: *Fixture, q: Ref) Allocator.Error!Ref {
    const x = try yOr8(f, Ref.rowParam(1));
    return soleCall(f, .i64, .is_lt, try yOr8(f, q), &.{x});
}

// Case 136, reduced (op-over-switch design 14.1): `q` is `d and c`, as N7d
// row 1 merges `if d (if c 8 else y) else y`.
fn ltOfAnd(f: *Fixture) Allocator.Error!Ref {
    return ltOfMerged(f, try connectiveOf(f, .and_, Ref.rowParam(0), &.{Ref.rowParam(1)}));
}

// `q` is `!d and c` (N7d row 3).
fn ltOfAndNot(f: *Fixture) Allocator.Error!Ref {
    return ltOfMerged(f, try connectiveOf(f, .and_, try f.b.call(.bool_, .not, &.{Ref.rowParam(0)}), &.{Ref.rowParam(1)}));
}

// `q` is `d or c` (N7d row 2).
fn ltOfOr(f: *Fixture) Allocator.Error!Ref {
    return ltOfMerged(f, try connectiveOf(f, .or_, Ref.rowParam(0), &.{Ref.rowParam(1)}));
}

// `q` is `d and e and c`: only split 2 makes the inner switch `switch_(c, y, 8)`.
fn ltOfThreeAnd(f: *Fixture) Allocator.Error!Ref {
    return ltOfMerged(f, try connectiveOf(f, .and_, Ref.rowParam(0), &.{ Ref.rowParam(3), Ref.rowParam(1) }));
}

// N13v's N7d mirror fired: no op reads a switch as its first operand, and
// with the mirror off the op stays over the merged switch.
fn sankMerged(f: *Fixture, out: Ref, off: bool) TestError!void {
    try testing.expectEqual(off, opOverSwitch(f, out, .prim, 0));
    try testing.expectEqual(!off, f.b.hooks.algorithms_fired.get(.sink_merged) > 0);
}

// The mirror did not fire, and the op stays over the merged switch.
fn keptMerged(f: *Fixture, out: Ref, _: bool) TestError!void {
    try testing.expect(opOverSwitch(f, out, .prim, 0));
    try testing.expectEqual(@as(u32, 0), f.b.hooks.algorithms_fired.get(.sink_merged));
}

test "N13v's N7d mirror: an op over a switch on an And, a negated And, an Or and a three-operand And meets the inner switch, and the knockout stops it" {
    for ([_]bool{ false, true }) |off| {
        try expectSinkOff(.sink_merged, &.{ .bool_, .bool_, .i64 }, .bool_, ltOfAnd, off, sankMerged);
        try expectSinkOff(.sink_merged, &.{ .bool_, .bool_, .i64 }, .bool_, ltOfAndNot, off, sankMerged);
        try expectSinkOff(.sink_merged, &.{ .bool_, .bool_, .i64 }, .bool_, ltOfOr, off, sankMerged);
        try expectSinkOff(.sink_merged, &.{ .bool_, .bool_, .i64, .bool_ }, .bool_, ltOfThreeAnd, off, sankMerged);
    }
}

// Case 136's shape gives `!d and is_lt(y, switch_(c, y, 8))` in one round.
test "N13v's N7d mirror on case 136 gives the And of the in-branch print" {
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    _ = try f.b.beginRow(&.{ try f.types.boolTy(), try f.types.boolTy(), try f.types.intTy(.i64) }, try f.types.boolTy());
    const out = try ltOfAnd(&f);
    try f.b.endRow(.{ .value = &.{out} });
    const nd = f.b.nodeOf(out).?;
    try testing.expectEqual(Op.and_, nd.op);
    try testing.expectEqual(@as(?Ref, Ref.rowParam(0)), f.b.negated(f.store.refSlice(nd.args)[0]));
    const second = f.b.armValue(f.store.regionSlice(nd.regions)[0]).?;
    const lt = f.b.nodeOf(second).?;
    try testing.expectEqual(Op.prim, lt.op);
    try testing.expectEqual(Ref.rowParam(2), f.store.refSlice(lt.args)[0]);
}

// `is_lt(switch_(d and c, y, 8), z)`: the inner arm keeps the op.
fn ltOfAndKept(f: *Fixture) Allocator.Error!Ref {
    const q = try connectiveOf(f, .and_, Ref.rowParam(0), &.{Ref.rowParam(1)});
    return soleCall(f, .i64, .is_lt, try yOr8(f, q), &.{Ref.rowParam(3)});
}

test "N13v's N7d mirror leaves an op that the inner switch's arm keeps" {
    try expectSink(&.{ .bool_, .bool_, .i64, .i64 }, .bool_, ltOfAndKept, false, keptMerged);
}

// `is_eq(switch_(d and c, 7, 8), 8)`: in arm `d` the op over the inner
// switch stays, because the op in an arm reads no switch alone, so the
// mirror refuses (M1). Plain N13v then folds the op in both merged arms and
// gives `d and c`.
fn eqOfAndToScrutinee(f: *Fixture) Allocator.Error!Ref {
    const i64_ty = try f.types.intTy(.i64);
    const q = try connectiveOf(f, .and_, Ref.rowParam(0), &.{Ref.rowParam(1)});
    const sw = try switchOf(f, q, try f.b.litInt(i64_ty, 7), try f.b.litInt(i64_ty, 8), i64_ty);
    return soleCall(f, .i64, .is_eq, sw, &.{try f.b.litInt(i64_ty, 8)});
}

fn notMergedButSunk(f: *Fixture, out: Ref, _: bool) TestError!void {
    try testing.expect(!opOverSwitch(f, out, .prim, 0));
    try testing.expectEqual(@as(u32, 0), f.b.hooks.algorithms_fired.get(.sink_merged));
    try testing.expect(f.b.hooks.algorithms_fired.get(.sink_op) > 0);
}

test "N13v's N7d mirror leaves an inner arm that keeps the op, and plain N13v reads the merged switch (M1)" {
    try expectSink(&.{ .bool_, .bool_ }, .bool_, eqOfAndToScrutinee, false, notMergedButSunk);
}

// `switch_(x == w * w and c, y, 8)`: a literal-switch mirror row of N7d
// reads `x == k` as a literal switch keyed by `k`, which needs `k` to be a
// literal, and `w * w` is not. The M7 L4 seed 0x7007 found it: the reading
// took the payload of the `times_wrap` node as a literal and crashed.
test "N13v's N7d mirror reads a literal-switch mirror row only where its key is a literal" {
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    const p = Ref.rowParam;
    const i64_ty = try f.types.intTy(.i64);
    _ = try f.b.beginRow(&.{ i64_ty, i64_ty, try f.types.boolTy(), i64_ty }, i64_ty);
    const t = try f.b.call(.i64, .is_eq, &.{ p(0), try f.b.call(.i64, .times_wrap, &.{ p(1), p(1) }) });
    const sw = try switchOf(&f, try connectiveOf(&f, .and_, t, &.{p(2)}), p(3), try f.b.litInt(i64_ty, 8), i64_ty);
    var mirror_rows: usize = 0;
    for (table.rules) |rule| {
        if (!table.mergeRow(rule) or std.mem.eql(u8, rule.step, "N7d")) continue;
        mirror_rows += 1;
        try testing.expect(f.b.readMerge(rule, sw.nodeId(), 1) == null);
    }
    try testing.expect(mirror_rows > 0);
    try f.b.endRow(.{ .value = &.{sw} });
}

// `switch_((x + y < z) and c, 7, 8) <= switch_(c, 7, 8)` and the same with
// `minus`: the scrutinee's cone can crash, so only an injective op reads the
// merge (M2). `minus(X, X)` is 0.
fn opOfAndOnCrashingTest(f: *Fixture, method: prims.Method) Allocator.Error!Ref {
    const i64_ty = try f.types.intTy(.i64);
    const t = try f.b.call(.i64, .is_lt, &.{ try f.b.call(.i64, .plus, &.{ Ref.rowParam(1), Ref.rowParam(2) }), Ref.rowParam(3) });
    const q = try connectiveOf(f, .and_, t, &.{Ref.rowParam(0)});
    const x = try switchOf(f, Ref.rowParam(0), try f.b.litInt(i64_ty, 7), try f.b.litInt(i64_ty, 8), i64_ty);
    return soleCall(f, .i64, method, try switchOf(f, q, try f.b.litInt(i64_ty, 7), try f.b.litInt(i64_ty, 8), i64_ty), &.{x});
}

fn lteOfAndOnCrashingTest(f: *Fixture) Allocator.Error!Ref {
    return opOfAndOnCrashingTest(f, .is_lte);
}

fn minusOfAndOnCrashingTest(f: *Fixture) Allocator.Error!Ref {
    return opOfAndOnCrashingTest(f, .minus);
}

test "N13v's N7d mirror on a scrutinee that can crash: an injective op reads the merge and another op stays (M2), and the knockout stops it" {
    try expectSink(&.{ .bool_, .i64, .i64, .i64 }, .bool_, lteOfAndOnCrashingTest, false, keptMerged);
    for ([_]bool{ false, true }) |off| try expectSinkOff(.sink_merged, &.{ .bool_, .i64, .i64, .i64 }, .i64, minusOfAndOnCrashingTest, off, sankMerged);
}

// `match u { A(_) => is_lt(switch_(d and c, y, 8), switch_(c, y, 8)), B => False }`
// in the root row: the outer switch on `d` would end arm `A` of `u` in a
// test of `d`, a parameter before `u` (condition 7).
fn ltEndingInvertedArm(f: *Fixture) Allocator.Error!Ref {
    const p = Ref.rowParam;
    f.store.rows.items[f.b.row.index()].fixed_params = true;
    const names = [_]NameId{ try f.types.name("A"), try f.types.name("B") };
    var arms: [2]RegionId = undefined;
    arms[0] = try f.b.openTagArm(p(3), names[0]);
    try f.b.close(.{ .value = &.{try ltOfAnd(f)} });
    arms[1] = try f.b.openTagArm(p(3), names[1]);
    try f.b.close(.{ .value = &.{try f.b.litBool(false)} });
    return f.b.tagSwitchOn(p(3), &names, &arms, &.{}, &.{try f.types.boolTy()});
}

test "N13v's N7d mirror leaves an op whose outer switch would end an arm in a test out of order" {
    try expectSink(&.{ .bool_, .bool_, .i64, .ab }, .bool_, ltEndingInvertedArm, false, keptMerged);
}

test "N13v's N7d mirror lowers the measure" {
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    var g: Fixture = undefined;
    g.init();
    defer g.deinit();
    g.b.hooks.algorithms_off.insert(.sink_merged);
    var rows: [2]RowId = undefined;
    for ([_]*Fixture{ &f, &g }, &rows) |x, *row| {
        row.* = try x.b.beginRow(&.{ try x.types.boolTy(), try x.types.boolTy(), try x.types.intTy(.i64) }, try x.types.boolTy());
        try x.b.endRow(.{ .value = &.{try ltOfAnd(x)} });
    }
    try verifyOk(&f);
    try testing.expectEqual(@as(u32, 1), f.b.hooks.algorithms_fired.get(.sink_merged));
    var m: [2]measure.Measure = undefined;
    for ([_]*Fixture{ &f, &g }, rows, &m) |x, row, *out| {
        var live = try @import("live.zig").ofStore(testing.allocator, &x.store);
        defer live.deinit(testing.allocator);
        var calls = scalar.Cache.init(testing.allocator, &x.store, &x.types, live);
        defer calls.deinit();
        out.* = try measure.ofRow(testing.allocator, &x.store, &x.types, live, &calls, row, false, .full);
    }
    try testing.expectEqual(std.math.Order.lt, m[0].order(m[1]));
}

// The rows of the tests of M1' (opswitch design 17), over `d`, `c`, `p`,
// `q`: `op(switch_(s, q, p), x)`, the connective the only reader of the
// switch.
fn connectiveOverMerged(f: *Fixture, op: Op, s: Ref, x: Ref) Allocator.Error!Ref {
    const sw = try switchOf(f, s, Ref.rowParam(3), Ref.rowParam(2), try f.types.boolTy());
    f.b.sole_reads = &.{sw};
    defer f.b.sole_reads = &.{};
    return connectiveOf(f, op, sw, &.{x});
}

// Case (a): `(if d and c { p } else { q }) and c`.
fn andOverAnd(f: *Fixture) Allocator.Error!Ref {
    const p = Ref.rowParam;
    return connectiveOverMerged(f, .and_, try connectiveOf(f, .and_, p(0), &.{p(1)}), p(1));
}

// The `Or` dual: `(if d or c { p } else { q }) or c`.
fn orOverOr(f: *Fixture) Allocator.Error!Ref {
    const p = Ref.rowParam;
    return connectiveOverMerged(f, .or_, try connectiveOf(f, .or_, p(0), &.{p(1)}), p(1));
}

// The inner arm over the copy of `q` keeps the op: `(if d and c { p } else
// { q }) and w`.
fn andOverAndKept(f: *Fixture) Allocator.Error!Ref {
    const p = Ref.rowParam;
    return connectiveOverMerged(f, .and_, try connectiveOf(f, .and_, p(0), &.{p(1)}), p(4));
}

// N13o would put `Bool.not` over `c`: `(if d or c { p } else { q }) and
// !c` gives `switch_(c, q, False)` in arm `d = False`, which is `!c and q`.
fn andOverOrNegated(f: *Fixture) Allocator.Error!Ref {
    const p = Ref.rowParam;
    return connectiveOverMerged(f, .and_, try connectiveOf(f, .or_, p(0), &.{p(1)}), try f.b.call(.bool_, .not, &.{p(1)}));
}

// The arm of a `Bool` switch `out` on `s` keyed `key`: its value.
fn armOn(f: *Fixture, out: Ref, s: Ref, key: usize) ?Ref {
    const nd = f.b.nodeOf(out) orelse return null;
    if (nd.op != .switch_ or f.store.refSlice(nd.args)[0] != s) return null;
    return f.b.armValue(f.store.regionSlice(nd.regions)[key]);
}

// The connective `out` of `op` over `first` and one operand `second`.
fn isConnective(f: *Fixture, out: ?Ref, op: Op, first: Ref, second: Ref) bool {
    const nd = f.b.nodeOf(out orelse return false) orelse return false;
    if (nd.op != op or f.store.refSlice(nd.args)[0] != first) return false;
    const ops = f.store.regionSlice(nd.regions);
    return ops.len == 1 and f.b.armValue(ops[0]) == second;
}

// M1' fired on case (a): `switch_(d, and_(q, c), and_(c, p))`; with the
// mirror off the And stays over the merged switch.
fn sankAndOverAnd(f: *Fixture, out: Ref, off: bool) TestError!void {
    const p = Ref.rowParam;
    try testing.expectEqual(!off, f.b.hooks.algorithms_fired.get(.sink_merged) > 0);
    if (off) return testing.expect(opOverSwitch(f, out, .and_, 0));
    try testing.expect(isConnective(f, armOn(f, out, p(0), 0), .and_, p(3), p(1)));
    try testing.expect(isConnective(f, armOn(f, out, p(0), 1), .and_, p(1), p(2)));
}

// The `Or` dual: `switch_(d, or_(c, q), or_(p, c))`.
fn sankOrOverOr(f: *Fixture, out: Ref, off: bool) TestError!void {
    const p = Ref.rowParam;
    try testing.expectEqual(!off, f.b.hooks.algorithms_fired.get(.sink_merged) > 0);
    if (off) return testing.expect(opOverSwitch(f, out, .or_, 0));
    try testing.expect(isConnective(f, armOn(f, out, p(0), 0), .or_, p(1), p(3)));
    try testing.expect(isConnective(f, armOn(f, out, p(0), 1), .or_, p(2), p(1)));
}

fn keptConnective(f: *Fixture, out: Ref, _: bool) TestError!void {
    try testing.expect(opOverSwitch(f, out, .and_, 0));
    try testing.expectEqual(@as(u32, 0), f.b.hooks.algorithms_fired.get(.sink_merged));
}

test "N13v's N7d mirror over And and Or (M1'): a connective over a merged switch whose inner switch N13o turns into a connective goes into the outer arms, and the knockout stops it" {
    for ([_]bool{ false, true }) |off| {
        try expectSinkOff(.sink_merged, &.{ .bool_, .bool_, .bool_, .bool_ }, .bool_, andOverAnd, off, sankAndOverAnd);
        try expectSinkOff(.sink_merged, &.{ .bool_, .bool_, .bool_, .bool_ }, .bool_, orOverOr, off, sankOrOverOr);
    }
}

test "N13v's N7d mirror over And and Or (M1') leaves an inner arm over the shared arm that keeps the op, and a connective N13o would build over Bool.not" {
    try expectSink(&.{ .bool_, .bool_, .bool_, .bool_, .bool_ }, .bool_, andOverAndKept, false, keptConnective);
    try expectSink(&.{ .bool_, .bool_, .bool_, .bool_ }, .bool_, andOverOrNegated, false, keptConnective);
}

test "N13v's N7d mirror over And and Or (M1') lowers the measure at sunk_ops with nodes equal" {
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    var g: Fixture = undefined;
    g.init();
    defer g.deinit();
    g.b.hooks.algorithms_off.insert(.sink_merged);
    var rows: [2]RowId = undefined;
    for ([_]*Fixture{ &f, &g }, &rows) |x, *row| {
        const b = try x.types.boolTy();
        row.* = try x.b.beginRow(&.{ b, b, b, b }, b);
        try x.b.endRow(.{ .value = &.{try andOverAnd(x)} });
    }
    try verifyOk(&f);
    try testing.expectEqual(@as(u32, 1), f.b.hooks.algorithms_fired.get(.sink_merged));
    var m: [2]measure.Measure = undefined;
    for ([_]*Fixture{ &f, &g }, rows, &m) |x, row, *out| {
        var live = try @import("live.zig").ofStore(testing.allocator, &x.store);
        defer live.deinit(testing.allocator);
        var calls = scalar.Cache.init(testing.allocator, &x.store, &x.types, live);
        defer calls.deinit();
        out.* = try measure.ofRow(testing.allocator, &x.store, &x.types, live, &calls, row, false, .full);
    }
    try testing.expectEqual(m[1].get(.nodes), m[0].get(.nodes));
    try testing.expect(m[0].get(.sunk_ops) < m[1].get(.sunk_ops));
    try testing.expectEqual(std.math.Order.lt, m[0].order(m[1]));
}

// The rows of the tests of N13v's N13x mirror over And and Or, over `c`,
// `w`, `x`, `y`: `is_lt(w, switch_(c, x, y)) and c`, the form N13x makes of
// `(if c { w < y } else { w < x }) and c`. The And reads the comparison
// alone, and the comparison the switch.
fn andOverHoisted(f: *Fixture) Allocator.Error!Ref {
    const p = Ref.rowParam;
    const sw = try switchOf(f, p(0), p(2), p(3), try f.types.intTy(.i64));
    f.b.sole_reads = &.{sw};
    const lt = try f.b.call(.i64, .is_lt, &.{ p(1), sw });
    f.b.sole_reads = &.{ lt, sw };
    defer f.b.sole_reads = &.{};
    return connectiveOf(f, .and_, lt, &.{p(0)});
}

// The same with the comparison in each arm, N13x off: `switch_(c, w < x, w
// < y) and c`.
fn andOverArmsOfHoisted(f: *Fixture) Allocator.Error!Ref {
    const p = Ref.rowParam;
    const sw = try switchOf(f, p(0), try f.b.call(.i64, .is_lt, &.{ p(1), p(2) }), try f.b.call(.i64, .is_lt, &.{ p(1), p(3) }), try f.types.boolTy());
    f.b.sole_reads = &.{sw};
    defer f.b.sole_reads = &.{};
    return connectiveOf(f, .and_, sw, &.{p(0)});
}

// N13v's N13x mirror over And fired: `c and w < y`; with it off the And
// stays over the comparison over the switch.
fn sankAndOverHoisted(f: *Fixture, out: Ref, off: bool) TestError!void {
    try testing.expectEqual(!off, f.b.hooks.algorithms_fired.get(.sink_hoisted) > 0);
    try testing.expectEqual(off, opOverSwitch(f, out, .prim, 1));
    if (!off) try testing.expect(isAndOfLt(f, out));
}

// Whether `out` is `c and w < y`: an And over `p0` whose one operand ends
// in `is_lt(p1, p3)`.
fn isAndOfLt(f: *Fixture, out: Ref) bool {
    const p = Ref.rowParam;
    const nd = f.b.nodeOf(out) orelse return false;
    if (nd.op != .and_ or f.store.refSlice(nd.args)[0] != p(0)) return false;
    const ops = f.store.regionSlice(nd.regions);
    if (ops.len != 1) return false;
    const lt = f.b.nodeOf(f.b.armValue(ops[0]) orelse return false) orelse return false;
    return lt.op == .prim and std.mem.eql(Ref, f.store.refSlice(lt.args), &.{ p(1), p(3) });
}

test "N13v's N13x mirror over And and Or: a connective over an op N13x took out of a switch goes into the arms with the op, and the knockout stops it" {
    for ([_]bool{ false, true }) |off| try expectSinkOff(.sink_hoisted, &.{ .bool_, .i64, .i64, .i64 }, .bool_, andOverHoisted, off, sankAndOverHoisted);
}

// The link between N13v's N13x mirror over a connective and N13v: the
// mirror builds what plain N13v builds on the switch N13x hoisted the op
// from, read back through the same `hoistForm` and `buildHoisted`.
test "N13v's N13x mirror over And and Or is N13v on the switch of ops" {
    for ([_]Build{ andOverHoisted, andOverArmsOfHoisted }, 0..) |build, i| {
        var f: Fixture = undefined;
        f.init();
        defer f.deinit();
        if (i == 1) f.b.hooks.algorithms_off.insert(.hoist_op);
        const b = try f.types.boolTy();
        const n = try f.types.intTy(.i64);
        _ = try f.b.beginRow(&.{ b, n, n, n }, b);
        const out = try build(&f);
        try f.b.endRow(.{ .value = &.{out} });
        try testing.expect(f.b.hooks.algorithms_fired.get(if (i == 0) .sink_hoisted else .sink_op) > 0);
        try testing.expect(isAndOfLt(&f, out));
    }
}

// F4 (opswitch design 16.2), over `c`: `plus(switch_(c, 1, 2),
// switch_(c, 10, 20))`, the sum the only reader of the first switch.
fn sumOfTwoSwitches(f: *Fixture) Allocator.Error!Ref {
    const i64_ty = try f.types.intTy(.i64);
    const c = Ref.rowParam(0);
    const second = try switchOf(f, c, try f.b.litInt(i64_ty, 10), try f.b.litInt(i64_ty, 20), i64_ty);
    const first = try switchOf(f, c, try f.b.litInt(i64_ty, 1), try f.b.litInt(i64_ty, 2), i64_ty);
    return soleCall(f, .i64, .plus, first, &.{second});
}

// N13v fired with the arm views: `switch_(c, 11, 22)`; with the views off
// the sum stays over the switch.
fn sankWithViews(f: *Fixture, out: Ref, off: bool) TestError!void {
    try testing.expectEqual(off, opOverSwitch(f, out, .prim, 0));
    if (off) return;
    const nd = f.b.nodeOf(out).?;
    try testing.expectEqual(Op.switch_, nd.op);
    for (f.store.regionSlice(nd.regions)) |r| try testing.expectEqual(Op.lit, f.b.nodeOf(f.b.armValue(r).?).?.op);
}

test "N13v's fold test reads the other operands in each arm's view, so a sum of two switches on one test folds in both arms, and the knockout stops it" {
    for ([_]bool{ false, true }) |off| try expectSinkOff(.sink_view, &.{.bool_}, .i64, sumOfTwoSwitches, off, sankWithViews);
}

// `plus(switch_(c, 1, 2), switch_(d, 10, 20))`: the view of the second
// switch in an arm of `c` folds nothing, so the sum keeps the op in both
// arms and stays, and no view is left in an arm.
fn sumOfSwitchesOnTwoTests(f: *Fixture) Allocator.Error!Ref {
    const i64_ty = try f.types.intTy(.i64);
    const p = Ref.rowParam;
    const second = try switchOf(f, p(1), try f.b.litInt(i64_ty, 10), try f.b.litInt(i64_ty, 20), i64_ty);
    const first = try switchOf(f, p(0), try f.b.litInt(i64_ty, 1), try f.b.litInt(i64_ty, 2), i64_ty);
    return soleCall(f, .i64, .plus, first, &.{second});
}

fn keptWithViews(f: *Fixture, out: Ref, _: bool) TestError!void {
    try testing.expect(opOverSwitch(f, out, .prim, 0));
}

// `plus(switch_(c, 1, 2), switch_(c, 10, y))`: arm `c = False` folds to
// 11 in the views. In arm `c = True` the op over the view is `2 + y`, which
// is neither a literal nor a value of `2`, so the arm keeps the op over the
// second switch as it was built, and no view stays.
fn sumWithOneFoldingArm(f: *Fixture) Allocator.Error!Ref {
    const i64_ty = try f.types.intTy(.i64);
    const p = Ref.rowParam;
    const second = try switchOf(f, p(0), try f.b.litInt(i64_ty, 10), p(1), i64_ty);
    const first = try switchOf(f, p(0), try f.b.litInt(i64_ty, 1), try f.b.litInt(i64_ty, 2), i64_ty);
    return soleCall(f, .i64, .plus, first, &.{second});
}

fn keptOverHomeView(f: *Fixture, out: Ref, _: bool) TestError!void {
    const nd = f.b.nodeOf(out).?;
    try testing.expectEqual(Op.switch_, nd.op);
    const arms = f.store.regionSlice(nd.regions);
    try testing.expectEqual(Op.lit, f.b.nodeOf(f.b.armValue(arms[0]).?).?.op);
    const kept = f.b.nodeOf(f.b.armValue(arms[1]).?).?;
    try testing.expectEqual(Op.prim, kept.op);
    // N15c puts the literal last: `plus(switch_(c, 10, y), 2)`.
    const second = f.b.nodeOf(f.store.refSlice(kept.args)[0]).?;
    try testing.expectEqual(Op.switch_, second.op);
}

test "N13v's arm views keep no view: an arm whose op over the views is not folded keeps the op over the operand as built" {
    try expectSink(&.{ .bool_, .i64 }, .i64, sumWithOneFoldingArm, false, keptOverHomeView);
}

test "N13v's arm views leave a sum whose other switch no arm decides" {
    try expectSink(&.{ .bool_, .bool_ }, .i64, sumOfSwitchesOnTwoTests, false, keptWithViews);
}

// The link between N13x and N13v's N13x mirror: for ops N13x hoists, the
// hoisted form read back through `hoistForm` and `buildHoisted` is the
// switch N13x hoisted it from (equal by hash-consing, with N13x off).
test "every form N13x hoists reads back to its switch" {
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    const p = Ref.rowParam;
    const pair = try tyOf(&f, .pair);
    const n_ty = try tyOf(&f, .n);
    const i64_ty = try f.types.intTy(.i64);
    const ab = try tyOf(&f, .ab);
    const a_name = try f.types.name("A");
    _ = try f.b.beginRow(&.{ try f.types.boolTy(), pair, pair, i64_ty, i64_ty, i64_ty, ab, ab }, i64_ty);
    const Case = struct { ty: TyId, arm0: Ref, arm1: Ref };
    var cases: [4]Case = undefined;
    for (&cases, 0..) |*c, k| {
        f.b.hooks.algorithms_off.remove(.hoist_op);
        const arms: [2]Ref = switch (k) {
            0 => .{ try f.b.field(p(1), 0), try f.b.field(p(2), 0) },
            1 => .{ try f.b.wrap(n_ty, p(3)), try f.b.wrap(n_ty, p(4)) },
            2 => .{ try f.b.call(.i64, .plus_wrap, &.{ p(5), p(3) }), try f.b.call(.i64, .plus_wrap, &.{ p(5), p(4) }) },
            else => .{ try f.b.payload(p(6), a_name, 0), try f.b.payload(p(7), a_name, 0) },
        };
        c.* = .{ .ty = f.store.refTy(f.b.row, arms[0]), .arm0 = arms[0], .arm1 = arms[1] };
        const out = try switchOf(&f, p(0), arms[0], arms[1], c.ty);
        try testing.expect(f.b.hooks.algorithms_fired.get(.hoist_op) == k + 1);
        f.b.hooks.algorithms_off.insert(.hoist_op);
        const nested = try switchOf(&f, p(0), arms[0], arms[1], c.ty);
        try testing.expect(nested != out);
        const h = f.b.nodeOf(out).?;
        var read_back = false;
        for (f.store.refSlice(h.args), 0..) |a, j| {
            const sw = f.b.nodeOf(a) orelse continue;
            if (sw.op != .switch_) continue;
            var form = try f.b.hoistForm(out.nodeId(), j);
            defer form.deinit(testing.allocator);
            const s = f.store.refSlice(sw.args)[0];
            var arms_new: [2]RegionId = undefined;
            for (&arms_new, f.store.regionSlice(sw.regions), 0..) |*arm, r, i| {
                const v = f.b.armValue(r).?;
                arm.* = try f.b.openArm(s, @intCast(i));
                try f.b.close(.{ .value = &.{try f.b.buildHoisted(form, v)} });
            }
            if (try f.b.switchOn(s, &arms_new, &.{}, &.{c.ty}, &.{}) == nested) read_back = true;
        }
        try testing.expect(read_back);
    }
    try f.b.endRow(.{ .value = &.{p(3)} });
}

// The rows of the tests of N13v's N13x mirror, over `c`, `r1`, `r2`:
// `field_a(switch_(c, r1, r2))`, the form N13x makes of `if c r2.a else
// r1.a`, compared with `other`. The op reads the field alone, and the field
// the switch, as the rebuild says.
fn eqOfHoistedFieldWith(f: *Fixture, scrutinee: Ref, other: Ref, shared: bool) Allocator.Error!Ref {
    const p = Ref.rowParam;
    const sw = try switchOf(f, scrutinee, p(1), p(2), try tyOf(f, .pair));
    const fa = try f.b.field(sw, 0);
    f.b.sole_reads = if (shared) &.{fa} else &.{ fa, sw };
    defer f.b.sole_reads = &.{};
    return f.b.call(.i64, .is_eq, &.{ fa, if (other == Ref.rowParam(1)) try f.b.field(p(1), 0) else other });
}

// `r2.a == r1.a` when `c`, and `r1.a == r1.a`, which is `True`, when not.
fn eqOfHoistedField(f: *Fixture) Allocator.Error!Ref {
    return eqOfHoistedFieldWith(f, Ref.rowParam(0), Ref.rowParam(1), false);
}

// The switch has another reader.
fn eqOfSharedHoistedField(f: *Fixture) Allocator.Error!Ref {
    return eqOfHoistedFieldWith(f, Ref.rowParam(0), Ref.rowParam(1), true);
}

// The comparison with `z` keeps the op in both arms.
fn eqOfHoistedFieldKept(f: *Fixture) Allocator.Error!Ref {
    return eqOfHoistedFieldWith(f, Ref.rowParam(0), Ref.rowParam(3), false);
}

// The switch is on `x + y < z`, which can crash, and neither `is_eq` at
// `I64` nor `Field` is injective.
fn eqOfHoistedFieldOnCrashingTest(f: *Fixture) Allocator.Error!Ref {
    const t = try f.b.call(.i64, .is_lt, &.{ try f.b.call(.i64, .plus, &.{ Ref.rowParam(3), Ref.rowParam(4) }), Ref.rowParam(5) });
    return eqOfHoistedFieldWith(f, t, Ref.rowParam(1), false);
}

// N13v's N13x mirror fired: no `Field` reads a switch, and with the mirror
// off the field over the switch stays.
fn sankHoisted(f: *Fixture, out: Ref, off: bool) TestError!void {
    try testing.expectEqual(off, opOverSwitch(f, out, .field, 0));
    try testing.expectEqual(!off, f.b.hooks.algorithms_fired.get(.sink_hoisted) > 0);
}

fn keptHoisted(f: *Fixture, out: Ref, _: bool) TestError!void {
    try testing.expect(opOverSwitch(f, out, .field, 0));
    try testing.expectEqual(@as(u32, 0), f.b.hooks.algorithms_fired.get(.sink_hoisted));
}

test "N13v's N13x mirror: an op over a field N13x took out of a switch goes into the arms with the field, and the knockout stops it" {
    for ([_]bool{ false, true }) |off| try expectSinkOff(.sink_hoisted, &.{ .bool_, .pair, .pair }, .bool_, eqOfHoistedField, off, sankHoisted);
}

test "N13v's N13x mirror leaves a switch that another node reads, an op that two arms keep, and a scrutinee that can crash" {
    try expectSink(&.{ .bool_, .pair, .pair }, .bool_, eqOfSharedHoistedField, false, keptHoisted);
    try expectSink(&.{ .bool_, .pair, .pair, .i64 }, .bool_, eqOfHoistedFieldKept, false, keptHoisted);
    try expectSink(&.{ .bool_, .pair, .pair, .i64, .i64, .i64 }, .bool_, eqOfHoistedFieldOnCrashingTest, false, keptHoisted);
}

// `match u { A(_) => field_a(switch_(c, r1, r2)) == r1.a, B => False }` in
// the root row: the switch on `c`, a parameter before `u`, would end arm `A`.
fn eqOfHoistedFieldEndingInvertedArm(f: *Fixture) Allocator.Error!Ref {
    const p = Ref.rowParam;
    f.store.rows.items[f.b.row.index()].fixed_params = true;
    const names = [_]NameId{ try f.types.name("A"), try f.types.name("B") };
    var arms: [2]RegionId = undefined;
    arms[0] = try f.b.openTagArm(p(3), names[0]);
    try f.b.close(.{ .value = &.{try eqOfHoistedField(f)} });
    arms[1] = try f.b.openTagArm(p(3), names[1]);
    try f.b.close(.{ .value = &.{try f.b.litBool(false)} });
    return f.b.tagSwitchOn(p(3), &names, &arms, &.{}, &.{try f.types.boolTy()});
}

test "N13v's N13x mirror leaves an op whose sunk form would end an arm in a test out of order" {
    try expectSink(&.{ .bool_, .pair, .pair, .ab }, .bool_, eqOfHoistedFieldEndingInvertedArm, false, keptHoisted);
}

test "N13v's N13x mirror lowers the measure" {
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    var g: Fixture = undefined;
    g.init();
    defer g.deinit();
    g.b.hooks.algorithms_off.insert(.sink_hoisted);
    var rows: [2]RowId = undefined;
    for ([_]*Fixture{ &f, &g }, &rows) |x, *row| {
        row.* = try x.b.beginRow(&.{ try x.types.boolTy(), try tyOf(x, .pair), try tyOf(x, .pair) }, try x.types.boolTy());
        try x.b.endRow(.{ .value = &.{try eqOfHoistedField(x)} });
    }
    try verifyOk(&f);
    try testing.expectEqual(@as(u32, 1), f.b.hooks.algorithms_fired.get(.sink_hoisted));
    var m: [2]measure.Measure = undefined;
    for ([_]*Fixture{ &f, &g }, rows, &m) |x, row, *out| {
        var live = try @import("live.zig").ofStore(testing.allocator, &x.store);
        defer live.deinit(testing.allocator);
        var calls = scalar.Cache.init(testing.allocator, &x.store, &x.types, live);
        defer calls.deinit();
        out.* = try measure.ofRow(testing.allocator, &x.store, &x.types, live, &calls, row, false, .full);
    }
    try testing.expectEqual(std.math.Order.lt, m[0].order(m[1]));
}

// The rows of N13x's tests, and a check over each. `wrap` with the rules on.
fn wrapIn(f: *Fixture, x: Ref) Allocator.Error!Ref {
    return f.b.wrap(try tyOf(f, .n), x);
}

// `if c Wrap(x) else Wrap(y)`.
fn wrapArms(f: *Fixture) Allocator.Error!Ref {
    const p = Ref.rowParam;
    return switchOf(f, p(0), try wrapIn(f, p(1)), try wrapIn(f, p(2)), try tyOf(f, .n));
}

// `match u { A(n) => Wrap(n), B => Wrap(0) }`.
fn wrapTagArms(f: *Fixture) Allocator.Error!Ref {
    const i64_ty = try f.types.intTy(.i64);
    const u = Ref.rowParam(0);
    const names = [_]NameId{ try f.types.name("A"), try f.types.name("B") };
    var arms: [2]RegionId = undefined;
    arms[0] = try f.b.openTagArm(u, names[0]);
    try f.b.close(.{ .value = &.{try wrapIn(f, try f.b.payload(u, names[0], 0))} });
    arms[1] = try f.b.openTagArm(u, names[1]);
    try f.b.close(.{ .value = &.{try wrapIn(f, try f.b.litInt(i64_ty, 0))} });
    return f.b.tagSwitchOn(u, &names, &arms, &.{}, &.{try tyOf(f, .n)});
}

// `if c x.a else y.a`, on a scrutinee that cannot crash.
fn fieldArms(f: *Fixture) Allocator.Error!Ref {
    const p = Ref.rowParam;
    return switchOf(f, p(0), try f.b.field(p(1), 0), try f.b.field(p(2), 0), try f.types.intTy(.i64));
}

// `if x + y < z p.a else q.a`: the scrutinee can crash, and `Field` is not
// injective.
fn fieldArmsOnCrashingTest(f: *Fixture) Allocator.Error!Ref {
    const p = Ref.rowParam;
    return switchOf(f, try crashingTest(f), try f.b.field(p(3), 0), try f.b.field(p(4), 0), try f.types.intTy(.i64));
}

// `match u { A(_) => A(x), B => A(y) }`.
fn tagArms(f: *Fixture) Allocator.Error!Ref {
    const p = Ref.rowParam;
    const ab = try tyOf(f, .ab);
    const a = try f.types.name("A");
    return abSwitchOf(f, p(0), try f.b.tag(ab, a, &.{p(1)}), try f.b.tag(ab, a, &.{p(2)}), ab);
}

// `match u { A(_) => { a: x, b: y }, B => { a: y, b: x } }`: two positions
// differ.
fn recordArmsTwoPositions(f: *Fixture) Allocator.Error!Ref {
    const p = Ref.rowParam;
    const pair = try tyOf(f, .pair);
    return abSwitchOf(f, p(0), try f.b.record(pair, &.{ p(1), p(2) }), try f.b.record(pair, &.{ p(2), p(1) }), pair);
}

// `match u { A(_) => (match v { A(_) => u.A.0, B => 0 }), B => 0 }` over
// `if c u.A.0 else v.A.0` in the inner `A` arm: the two arms of the `Bool`
// switch read a `Payload` that only their tests make defined.
fn payloadArms(f: *Fixture) Allocator.Error!Ref {
    const p = Ref.rowParam;
    const i64_ty = try f.types.intTy(.i64);
    const names = [_]NameId{ try f.types.name("A"), try f.types.name("B") };
    var outer: [2]RegionId = undefined;
    outer[0] = try f.b.openTagArm(p(0), names[0]);
    var inner: [2]RegionId = undefined;
    inner[0] = try f.b.openTagArm(p(1), names[0]);
    const chosen = try switchOf(f, p(2), try f.b.payload(p(0), names[0], 0), try f.b.payload(p(1), names[0], 0), i64_ty);
    try f.b.close(.{ .value = &.{chosen} });
    inner[1] = try f.b.openTagArm(p(1), names[1]);
    try f.b.close(.{ .value = &.{try f.b.litInt(i64_ty, 0)} });
    try f.b.close(.{ .value = &.{try f.b.tagSwitchOn(p(1), &names, &inner, &.{}, &.{i64_ty})} });
    outer[1] = try f.b.openTagArm(p(0), names[1]);
    try f.b.close(.{ .value = &.{try f.b.litInt(i64_ty, 0)} });
    return f.b.tagSwitchOn(p(0), &names, &outer, &.{}, &.{i64_ty});
}

// `match v { A(_) => Wrap(match u { A(_) => x, B => y }), B => Wrap(x) }`:
// hoisting the `Wrap` would end arm `A` in a switch on `u`, a parameter
// before `v`, which is a test out of order.
fn wrapArmsOverInversion(f: *Fixture) Allocator.Error!Ref {
    const p = Ref.rowParam;
    // Two parameters are in parameter order only in the root row.
    f.store.rows.items[f.b.row.index()].fixed_params = true;
    const i64_ty = try f.types.intTy(.i64);
    const names = [_]NameId{ try f.types.name("A"), try f.types.name("B") };
    var arms: [2]RegionId = undefined;
    arms[0] = try f.b.openTagArm(p(1), names[0]);
    try f.b.close(.{ .value = &.{try wrapIn(f, try abSwitchOf(f, p(0), p(2), p(3), i64_ty))} });
    arms[1] = try f.b.openTagArm(p(1), names[1]);
    try f.b.close(.{ .value = &.{try wrapIn(f, p(2))} });
    return f.b.tagSwitchOn(p(1), &names, &arms, &.{}, &.{try tyOf(f, .n)});
}

// `match u { A(_) => x and z, B => y and z }`.
fn andArms(f: *Fixture) Allocator.Error!Ref {
    const p = Ref.rowParam;
    const names = [_]NameId{ try f.types.name("A"), try f.types.name("B") };
    var arms: [2]RegionId = undefined;
    for (&arms, names, [_]Ref{ p(1), p(2) }) |*arm, name, first| {
        arm.* = try f.b.openTagArm(p(0), name);
        try f.b.close(.{ .value = &.{try connectiveOf(f, .and_, first, &.{p(3)})} });
    }
    return f.b.tagSwitchOn(p(0), &names, &arms, &.{}, &.{try f.types.boolTy()});
}

// Build one row with the rules on and N13x on or knocked out (`off`), and
// one with the rules off; `check` reads the first row's result, and both
// compute one value on every input.
fn expectHoist(params: []const ParamTy, result: ParamTy, build: Build, off: bool, check: *const fn (*Fixture, Ref, bool) TestError!void) (@import("eval.zig").Error || TestError)!void {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    var g: Fixture = undefined;
    g.init();
    defer g.deinit();
    if (off) f.b.hooks.algorithms_off.insert(.hoist_op);
    g.b.hooks.rules_off = true;
    var rows: [2]RowId = undefined;
    var out: Ref = undefined;
    for ([_]*Fixture{ &f, &g }, &rows, 0..) |x, *row, i| {
        // `A` and `B` first, so the inputs name them by one id.
        _ = try tyOf(x, .ab);
        var tys: [6]TyId = undefined;
        for (params, tys[0..params.len]) |p, *t| t.* = try tyOf(x, p);
        row.* = try x.b.beginRow(tys[0..params.len], try tyOf(x, result));
        const v = try build(x);
        if (i == 0) out = v;
        try x.b.endRow(.{ .value = &.{v} });
    }
    try verifyOk(&f);
    try check(&f, out, off);
    const eval = @import("eval.zig");
    var e1 = try eval.Evaluator.init(arena.allocator(), &f.store, &f.types, .strict);
    var e2 = try eval.Evaluator.init(arena.allocator(), &g.store, &g.types, .strict);
    var args: [6]eval.Value = undefined;
    var digits: [6]usize = @splat(0);
    while (true) {
        for (params, args[0..params.len], digits[0..params.len]) |p, *a, d| a.* = try inputOf(&f, p, d);
        try testing.expect((try e1.run(rows[0], args[0..params.len])).eql(try e2.run(rows[1], args[0..params.len])));
        var i: usize = 0;
        while (i < params.len) : (i += 1) {
            digits[i] += 1;
            if (digits[i] < inputCount(params[i])) break;
            digits[i] = 0;
        }
        if (i == params.len) break;
    }
}

// N13x fired: the result is the op over a switch; with N13x off, it is the
// switch.
fn hoisted(f: *Fixture, out: Ref, off: bool) TestError!void {
    const nd = f.b.nodeOf(out).?;
    try testing.expectEqual(off, nd.op == .switch_);
    try testing.expectEqual(@as(u32, if (off) 0 else 1), f.b.hooks.algorithms_fired.get(.hoist_op));
}

// N13x did not fire: the switch stays, each arm ending in the op.
fn notHoisted(f: *Fixture, out: Ref, _: bool) TestError!void {
    try testing.expectEqual(Op.switch_, f.b.nodeOf(out).?.op);
    try testing.expectEqual(@as(u32, 0), f.b.hooks.algorithms_fired.get(.hoist_op));
}

// N13x took the `Payload` out of the `Bool` switch, and its knockout left it in the arms.
fn payloadHoisted(f: *Fixture, out: Ref, off: bool) TestError!void {
    try testing.expectEqual(!off, opOverSwitch(f, out, .payload, 0));
    try testing.expectEqual(@as(u32, if (off) 0 else 1), f.b.hooks.algorithms_fired.get(.hoist_op));
}

test "N13x: a Wrap, a Field on a scrutinee that cannot crash, a Tag and an And in every arm come out of a Bool or a tag switch, and the knockout stops it" {
    for ([_]bool{ false, true }) |off| {
        try expectHoist(&.{ .bool_, .i64, .i64 }, .n, wrapArms, off, hoisted);
        try expectHoist(&.{.ab}, .n, wrapTagArms, off, hoisted);
        try expectHoist(&.{ .bool_, .pair, .pair }, .i64, fieldArms, off, hoisted);
        try expectHoist(&.{ .ab, .i64, .i64 }, .ab, tagArms, off, hoisted);
        try expectHoist(&.{ .ab, .bool_, .bool_, .bool_ }, .bool_, andArms, off, hoisted);
    }
}

test "N13x leaves a Field on a scrutinee that can crash" {
    try expectHoist(&.{ .i64, .i64, .i64, .pair, .pair }, .i64, fieldArmsOnCrashingTest, false, notHoisted);
}

test "N13x leaves an op whose operands differ in two positions" {
    try expectHoist(&.{ .ab, .i64, .i64 }, .pair, recordArmsTwoPositions, false, notHoisted);
}

test "N13x: a Payload in every arm, each under its own tag test, comes out of a switch on a scrutinee that cannot crash, and the knockout stops it" {
    for ([_]bool{ false, true }) |off| try expectHoist(&.{ .ab, .ab, .bool_ }, .i64, payloadArms, off, payloadHoisted);
}

// `if c (x == k) else (y == k)` over `c`, `x`, `y` and `z`: with `k` the
// parameter `z`, or with `k` the literal `key` in both arms.
fn eqArmsOf(f: *Fixture, key: ?i64) Allocator.Error!Ref {
    const p = Ref.rowParam;
    const i64_ty = try f.types.intTy(.i64);
    // One literal node for both arms, as placement leaves it.
    const k = if (key) |n| try f.b.litInt(i64_ty, n) else p(3);
    var arms: [2]RegionId = undefined;
    for (&arms, [_]Ref{ p(1), p(2) }, 0..) |*arm, x, i| {
        arm.* = try f.b.openArm(p(0), @intCast(i));
        try f.b.close(.{ .value = &.{try f.b.call(.i64, .is_eq, &.{ x, k })} });
    }
    return f.b.switchOn(p(0), &arms, &.{}, &.{try f.types.boolTy()}, &.{});
}

fn eqArmsOnParam(f: *Fixture) Allocator.Error!Ref {
    return eqArmsOf(f, null);
}

fn eqArmsOnKeyZero(f: *Fixture) Allocator.Error!Ref {
    return eqArmsOf(f, 0);
}

fn eqArmsOnKeyMinusOne(f: *Fixture) Allocator.Error!Ref {
    return eqArmsOf(f, -1);
}

test "N13x: a comparison with one value in every arm comes out of the switch, and the knockout stops it" {
    for ([_]bool{ false, true }) |off| try expectHoist(&.{ .bool_, .i64, .i64, .i64 }, .bool_, eqArmsOnParam, off, hoisted);
}

test "N13x leaves a key test, a comparison with one literal in every arm, to N13v's N13n mirror, with N13x on or off" {
    for ([_]bool{ false, true }) |off| {
        try expectHoist(&.{ .bool_, .i64, .i64, .i64 }, .bool_, eqArmsOnKeyZero, off, notHoisted);
        try expectHoist(&.{ .bool_, .i64, .i64, .i64 }, .bool_, eqArmsOnKeyMinusOne, off, notHoisted);
    }
}

test "N13x leaves an op whose hoist would end an arm in a test out of order" {
    try expectHoist(&.{ .ab, .ab, .i64, .i64 }, .n, wrapArmsOverInversion, false, notHoisted);
}

// `match v { A(_) => plus_wrap(match u { A(_) => 1, B => 2 }, 3), B => 0 }`
// in the root row: sunk, the op would end arm `A` of `v` in a test of `u`, a
// parameter before `v`.
fn plusEndingInvertedArm(f: *Fixture) Allocator.Error!Ref {
    const p = Ref.rowParam;
    f.store.rows.items[f.b.row.index()].fixed_params = true;
    const i64_ty = try f.types.intTy(.i64);
    const names = [_]NameId{ try f.types.name("A"), try f.types.name("B") };
    var arms: [2]RegionId = undefined;
    arms[0] = try f.b.openTagArm(p(1), names[0]);
    const sw = try abSwitchOf(f, p(0), try f.b.litInt(i64_ty, 1), try f.b.litInt(i64_ty, 2), i64_ty);
    try f.b.close(.{ .value = &.{try soleCall(f, .i64, .plus_wrap, sw, &.{try f.b.litInt(i64_ty, 3)})} });
    arms[1] = try f.b.openTagArm(p(1), names[1]);
    try f.b.close(.{ .value = &.{try f.b.litInt(i64_ty, 0)} });
    return f.b.tagSwitchOn(p(1), &names, &arms, &.{}, &.{i64_ty});
}

test "N13v leaves an op whose sunk form would end an arm in a test out of order" {
    try expectSink(&.{ .ab, .ab }, .i64, plusEndingInvertedArm, false, keptPlus);
}

test "N13v terminates with N13o, N13g and N15c knocked out, and lowers the measure" {
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    var g: Fixture = undefined;
    g.init();
    defer g.deinit();
    for (table.rules, 0..) |r, i| {
        for ([_][]const u8{ "N13o", "N13g", "N15c" }) |step| if (std.mem.eql(u8, r.step, step)) {
            f.b.hooks.knocked_out[i] = true;
            g.b.hooks.knocked_out[i] = true;
        };
    }
    g.b.hooks.algorithms_off.insert(.sink_op);
    var rows: [2]RowId = undefined;
    for ([_]*Fixture{ &f, &g }, &rows) |x, *row| {
        row.* = try x.b.beginRow(&.{try x.types.boolTy()}, try x.types.boolTy());
        try x.b.endRow(.{ .value = &.{try eqOfBoolSwitch(x)} });
    }
    try verifyOk(&f);
    var m: [2]measure.Measure = undefined;
    for ([_]*Fixture{ &f, &g }, rows, &m) |x, row, *out| {
        var live = try @import("live.zig").ofStore(testing.allocator, &x.store);
        defer live.deinit(testing.allocator);
        var calls = scalar.Cache.init(testing.allocator, &x.store, &x.types, live);
        defer calls.deinit();
        out.* = try measure.ofRow(testing.allocator, &x.store, &x.types, live, &calls, row, false, .full);
    }
    try testing.expectEqual(std.math.Order.lt, m[0].order(m[1]));
}

// `op(first, rest...)`, each later operand a region whose value is computed outside it.
fn connectiveOf(f: *Fixture, op: Op, first: Ref, rest: []const Ref) Allocator.Error!Ref {
    var regions: [4]RegionId = undefined;
    var earlier: [5]Ref = undefined;
    earlier[0] = first;
    for (rest, 0..) |r, i| {
        regions[i] = try f.b.openOperand(earlier[0 .. i + 1], op);
        try f.b.close(.{ .value = &.{r} });
        earlier[i + 1] = r;
    }
    return f.b.make(.{ .op = op, .args = &.{first}, .tys = &.{try f.types.boolTy()}, .regions = regions[0..rest.len] });
}

// `switch scrutinee { F: arm0, T: arm1 }` over values computed outside it.
fn switchOf(f: *Fixture, scrutinee: Ref, arm0: Ref, arm1: Ref, ty: TyId) Allocator.Error!Ref {
    const a0 = try f.b.openArm(scrutinee, 0);
    try f.b.close(.{ .value = &.{arm0} });
    const a1 = try f.b.openArm(scrutinee, 1);
    try f.b.close(.{ .value = &.{arm1} });
    return f.b.switchOn(scrutinee, &.{ a0, a1 }, &.{}, &.{ty}, &.{});
}

fn ruleIndexArgs(step: []const u8, root: Op, nth: usize) usize {
    var seen: usize = 0;
    for (table.rules, 0..) |r, i| {
        if (!std.mem.eql(u8, r.step, step) or r.root != root) continue;
        if (seen == nth) return i;
        seen += 1;
    }
    unreachable; // every caller names a step, root and nth that exist in the table
}

fn nestedAnd(f: *Fixture) Allocator.Error!Ref {
    const r = try f.b.openOperand(&.{Ref.rowParam(0)}, .and_);
    try f.b.close(.{ .value = &.{try connectiveOf(f, .and_, Ref.rowParam(1), &.{Ref.rowParam(2)})} });
    return f.b.andOf(Ref.rowParam(0), &.{r});
}

test "N15b: an And in an And's operand flattens into it, and the knockout stops it" {
    try expectRewrite(&.{ .bool_, .bool_, .bool_ }, .bool_, nestedAnd, &.{},
        \\row r0 (Bool, Bool, Bool) -> Bool
        \\  n1 = and(p0) : Bool
        \\    operand
        \\      value p1
        \\    operand
        \\      value p2
        \\  value n1
        \\
    );
    try expectRewrite(&.{ .bool_, .bool_, .bool_ }, .bool_, nestedAnd, &.{ruleIndex("N15b", .and_)},
        \\row r0 (Bool, Bool, Bool) -> Bool
        \\  n1 = and(p0) : Bool
        \\    operand
        \\      n0 = and(p1) : Bool
        \\        operand
        \\          value p2
        \\      value n0
        \\  value n1
        \\
    );
}

// `And(p0 < p1, { s = p1 + p2; And(s < p0, { p0 < s }) })`, and with
// `rest_reads_s` false `p0 < p2` for `p0 < s`: only the inner And's later
// operand decides whether it can leave the outer operand.
fn nestedAndOver(f: *Fixture, rest_reads_s: bool) Allocator.Error!Ref {
    const first = try f.b.call(.i64, .is_lt, &.{ Ref.rowParam(0), Ref.rowParam(1) });
    const r = try f.b.openOperand(&.{first}, .and_);
    const s = try f.b.call(.i64, .plus_wrap, &.{ Ref.rowParam(1), Ref.rowParam(2) });
    const inner_first = try f.b.call(.i64, .is_lt, &.{ s, Ref.rowParam(0) });
    const inner = try f.b.openOperand(&.{inner_first}, .and_);
    try f.b.close(.{ .value = &.{try f.b.call(.i64, .is_lt, &.{ Ref.rowParam(0), if (rest_reads_s) s else Ref.rowParam(2) })} });
    try f.b.close(.{ .value = &.{try f.b.andOf(inner_first, &.{inner})} });
    return f.b.andOf(first, &.{r});
}

fn nestedAndReadingOuter(f: *Fixture) Allocator.Error!Ref {
    return nestedAndOver(f, true);
}

fn nestedAndFirstReadingOuter(f: *Fixture) Allocator.Error!Ref {
    return nestedAndOver(f, false);
}

test "N15b leaves an inner And whose later operands read the enclosing operand's nodes, and flattens one whose first does" {
    try expectRewrite(&.{ .i64, .i64, .i64 }, .bool_, nestedAndFirstReadingOuter, &.{},
        \\row r0 (I64, I64, I64) -> Bool
        \\  n0 = Num.I64.is_lt(p0, p1) : Bool
        \\  n8 = and(n0) : Bool
        \\    operand
        \\      n5 = Num.I64.plus_wrap(p1, p2) : I64
        \\      n6 = Num.I64.is_lt(n5, p0) : Bool
        \\      value n6
        \\    operand
        \\      n7 = Num.I64.is_lt(p0, p2) : Bool
        \\      value n7
        \\  value n8
        \\
    );
    try expectRewrite(&.{ .i64, .i64, .i64 }, .bool_, nestedAndReadingOuter, &.{},
        \\row r0 (I64, I64, I64) -> Bool
        \\  n0 = Num.I64.is_lt(p0, p1) : Bool
        \\  n5 = and(n0) : Bool
        \\    operand
        \\      n1 = Num.I64.plus_wrap(p1, p2) : I64
        \\      n2 = Num.I64.is_lt(n1, p0) : Bool
        \\      n4 = and(n2) : Bool
        \\        operand
        \\          n3 = Num.I64.is_lt(p0, n1) : Bool
        \\          value n3
        \\      value n4
        \\  value n5
        \\
    );
}

// `And(p0, { And(p1 == 2, { p2 == 2 }) })`: the inner And's later operand
// reads the literal its first operand built in the outer operand region.
fn nestedAndSharingLiteral(f: *Fixture) Allocator.Error!Ref {
    const i64_ty = try f.types.intTy(.i64);
    const r = try f.b.openOperand(&.{Ref.rowParam(0)}, .and_);
    const two = try f.b.litInt(i64_ty, 2);
    const inner_first = try f.b.call(.i64, .is_eq, &.{ Ref.rowParam(1), two });
    const inner = try f.b.openOperand(&.{inner_first}, .and_);
    try f.b.close(.{ .value = &.{try f.b.call(.i64, .is_eq, &.{ Ref.rowParam(2), two })} });
    try f.b.close(.{ .value = &.{try f.b.andOf(inner_first, &.{inner})} });
    return f.b.andOf(Ref.rowParam(0), &.{r});
}

test "N15b flattens an inner And whose later operands read only a literal of the enclosing operand" {
    try expectRewrite(&.{ .bool_, .i64, .i64 }, .bool_, nestedAndSharingLiteral, &.{},
        \\row r0 (Bool, I64, I64) -> Bool
        \\  n8 = and(p0) : Bool
        \\    operand
        \\      n4 = 2 : I64
        \\      n5 = Num.I64.is_eq(p1, n4) : Bool
        \\      value n5
        \\    operand
        \\      n6 = 2 : I64
        \\      n7 = Num.I64.is_eq(p2, n6) : Bool
        \\      value n7
        \\  value n8
        \\
    );
}

fn andDropsTrue(f: *Fixture) Allocator.Error!Ref {
    return connectiveOf(f, .and_, Ref.rowParam(0), &.{ try f.b.litBool(true), Ref.rowParam(1) });
}

fn orDropsFalse(f: *Fixture) Allocator.Error!Ref {
    return connectiveOf(f, .or_, Ref.rowParam(0), &.{ try f.b.litBool(false), Ref.rowParam(1) });
}

fn andAbsorbsFalse(f: *Fixture) Allocator.Error!Ref {
    return connectiveOf(f, .and_, Ref.rowParam(0), &.{ try f.b.litBool(false), Ref.rowParam(1) });
}

fn orAbsorbsTrue(f: *Fixture) Allocator.Error!Ref {
    return connectiveOf(f, .or_, Ref.rowParam(0), &.{ Ref.rowParam(1), try f.b.litBool(true) });
}

test "N13p: an identity operand drops out of an And or an Or at any position" {
    try expectRewrite(&.{ .bool_, .bool_ }, .bool_, andDropsTrue, &.{},
        \\row r0 (Bool, Bool) -> Bool
        \\  n0 = True : Bool
        \\  n1 = and(p0) : Bool
        \\    operand
        \\      value p1
        \\  value n1
        \\
    );
    try expectRewrite(&.{ .bool_, .bool_ }, .bool_, orDropsFalse, &.{},
        \\row r0 (Bool, Bool) -> Bool
        \\  n0 = False : Bool
        \\  n1 = or(p0) : Bool
        \\    operand
        \\      value p1
        \\  value n1
        \\
    );
    try expectRewrite(&.{ .bool_, .bool_ }, .bool_, andDropsTrue, &.{ruleIndexResult("N13p", .and_)},
        \\row r0 (Bool, Bool) -> Bool
        \\  n0 = True : Bool
        \\  n1 = and(p0) : Bool
        \\    operand
        \\      value n0
        \\    operand
        \\      value p1
        \\  value n1
        \\
    );
}

test "N13p: an absorbing operand is the value of an And or an Or at any position" {
    try expectRewrite(&.{ .bool_, .bool_ }, .bool_, andAbsorbsFalse, &.{},
        \\row r0 (Bool, Bool) -> Bool
        \\  n0 = False : Bool
        \\  value n0
        \\
    );
    try expectRewrite(&.{ .bool_, .bool_ }, .bool_, orAbsorbsTrue, &.{},
        \\row r0 (Bool, Bool) -> Bool
        \\  n0 = True : Bool
        \\  value n0
        \\
    );
}

fn notOfAnd(f: *Fixture) Allocator.Error!Ref {
    return f.b.call(.bool_, .not, &.{try connectiveOf(f, .and_, Ref.rowParam(0), &.{Ref.rowParam(1)})});
}

fn notOfOr(f: *Fixture) Allocator.Error!Ref {
    return f.b.call(.bool_, .not, &.{try connectiveOf(f, .or_, Ref.rowParam(0), &.{Ref.rowParam(1)})});
}

fn notOfSwitch(f: *Fixture) Allocator.Error!Ref {
    return f.b.call(.bool_, .not, &.{try switchOf(f, Ref.rowParam(0), Ref.rowParam(1), Ref.rowParam(2), try f.types.boolTy())});
}

test "N13t: a negated And, Or, or Bool switch is its dual over negated operands or arms" {
    try expectRewrite(&.{ .bool_, .bool_ }, .bool_, notOfAnd, &.{},
        \\row r0 (Bool, Bool) -> Bool
        \\  n0 = and(p0) : Bool
        \\    operand
        \\      value p1
        \\  n1 = Bool.not(p0) : Bool
        \\  n3 = or(n1) : Bool
        \\    operand
        \\      n2 = Bool.not(p1) : Bool
        \\      value n2
        \\  value n3
        \\
    );
    try expectRewrite(&.{ .bool_, .bool_ }, .bool_, notOfOr, &.{},
        \\row r0 (Bool, Bool) -> Bool
        \\  n0 = or(p0) : Bool
        \\    operand
        \\      value p1
        \\  n1 = Bool.not(p0) : Bool
        \\  n3 = and(n1) : Bool
        \\    operand
        \\      n2 = Bool.not(p1) : Bool
        \\      value n2
        \\  value n3
        \\
    );
    try expectRewrite(&.{ .bool_, .bool_, .bool_ }, .bool_, notOfSwitch, &.{},
        \\row r0 (Bool, Bool, Bool) -> Bool
        \\  n0 = switch p0 : Bool
        \\    arm 0
        \\      value p1
        \\    arm 1
        \\      value p2
        \\  n3 = switch p0 : Bool
        \\    arm 0
        \\      n1 = Bool.not(p1) : Bool
        \\      value n1
        \\    arm 1
        \\      n2 = Bool.not(p2) : Bool
        \\      value n2
        \\  value n3
        \\
    );
    try expectRewrite(&.{ .bool_, .bool_ }, .bool_, notOfAnd, &.{ruleIndexArgs("N13t", .prim, 0)},
        \\row r0 (Bool, Bool) -> Bool
        \\  n0 = and(p0) : Bool
        \\    operand
        \\      value p1
        \\  n1 = Bool.not(n0) : Bool
        \\  value n1
        \\
    );
}

fn switchOnNegatedOr(f: *Fixture) Allocator.Error!Ref {
    const a = try f.b.call(.bool_, .not, &.{Ref.rowParam(0)});
    const b = try f.b.call(.bool_, .not, &.{Ref.rowParam(1)});
    return switchOf(f, try connectiveOf(f, .or_, a, &.{b}), Ref.rowParam(2), Ref.rowParam(3), try f.types.intTy(.i64));
}

fn switchOnMixedOr(f: *Fixture) Allocator.Error!Ref {
    const a = try f.b.call(.bool_, .not, &.{Ref.rowParam(0)});
    return switchOf(f, try connectiveOf(f, .or_, a, &.{Ref.rowParam(1)}), Ref.rowParam(2), Ref.rowParam(3), try f.types.intTy(.i64));
}

// `And(not p0, p1, p2 <= p3)`: one negated leaf and one plain, so the `is_lte` decides.
fn switchOnAndWithLte(f: *Fixture) Allocator.Error!Ref {
    const a = try f.b.call(.bool_, .not, &.{Ref.rowParam(0)});
    const lte = try f.b.call(.i64, .is_lte, &.{ Ref.rowParam(2), Ref.rowParam(3) });
    return switchOf(f, try connectiveOf(f, .and_, a, &.{ Ref.rowParam(1), lte }), Ref.rowParam(2), Ref.rowParam(3), try f.types.intTy(.i64));
}

fn switchOnNotOfAnd(f: *Fixture) Allocator.Error!Ref {
    const n = try f.b.call(.bool_, .not, &.{try connectiveOf(f, .and_, Ref.rowParam(0), &.{Ref.rowParam(1)})});
    return switchOf(f, n, Ref.rowParam(2), Ref.rowParam(3), try f.types.intTy(.i64));
}

test "N13s: a switch flips to the scrutinee whose negation has fewer negated leaves, then fewer is_lte leaves, and an Or ties to an And" {
    try expectRewrite(&.{ .bool_, .bool_, .i64, .i64 }, .i64, switchOnNegatedOr, &.{},
        \\row r0 (Bool, Bool, I64, I64) -> I64
        \\  n0 = Bool.not(p0) : Bool
        \\  n1 = Bool.not(p1) : Bool
        \\  n2 = or(n0) : Bool
        \\    operand
        \\      value n1
        \\  n3 = and(p0) : Bool
        \\    operand
        \\      value p1
        \\  n4 = switch n3 : I64
        \\    arm 0
        \\      value p3
        \\    arm 1
        \\      value p2
        \\  value n4
        \\
    );
    try expectRewrite(&.{ .bool_, .bool_, .i64, .i64 }, .i64, switchOnMixedOr, &.{},
        \\row r0 (Bool, Bool, I64, I64) -> I64
        \\  n0 = Bool.not(p0) : Bool
        \\  n1 = or(n0) : Bool
        \\    operand
        \\      value p1
        \\  n3 = and(p0) : Bool
        \\    operand
        \\      n2 = Bool.not(p1) : Bool
        \\      value n2
        \\  n4 = switch n3 : I64
        \\    arm 0
        \\      value p3
        \\    arm 1
        \\      value p2
        \\  value n4
        \\
    );
    try expectRewrite(&.{ .bool_, .bool_, .i64, .i64 }, .i64, switchOnAndWithLte, &.{},
        \\row r0 (Bool, Bool, I64, I64) -> I64
        \\  n0 = Bool.not(p0) : Bool
        \\  n1 = Num.I64.is_lte(p2, p3) : Bool
        \\  n2 = and(n0) : Bool
        \\    operand
        \\      value p1
        \\    operand
        \\      value n1
        \\  n5 = or(p0) : Bool
        \\    operand
        \\      n3 = Bool.not(p1) : Bool
        \\      value n3
        \\    operand
        \\      n4 = Num.I64.is_lt(p3, p2) : Bool
        \\      value n4
        \\  n6 = switch n5 : I64
        \\    arm 0
        \\      value p3
        \\    arm 1
        \\      value p2
        \\  value n6
        \\
    );
    try expectRewrite(&.{ .bool_, .bool_, .i64, .i64 }, .i64, switchOnNegatedOr, &.{ruleIndex("N13s", .switch_)},
        \\row r0 (Bool, Bool, I64, I64) -> I64
        \\  n0 = Bool.not(p0) : Bool
        \\  n1 = Bool.not(p1) : Bool
        \\  n2 = or(n0) : Bool
        \\    operand
        \\      value n1
        \\  n3 = switch n2 : I64
        \\    arm 0
        \\      value p2
        \\    arm 1
        \\      value p3
        \\  value n3
        \\
    );
}

test "N13s terminates on a negated And with N13t, N13q, and N13i knocked out" {
    try expectRewrite(&.{ .bool_, .bool_, .i64, .i64 }, .i64, switchOnNotOfAnd, &.{
        ruleIndexArgs("N13t", .prim, 0),
        ruleIndexArgs("N13t", .prim, 1),
        ruleIndexArgs("N13t", .prim, 2),
        ruleIndex("N13q", .switch_),
        ruleIndex("N13i", .switch_),
    },
        \\row r0 (Bool, Bool, I64, I64) -> I64
        \\  n0 = and(p0) : Bool
        \\    operand
        \\      value p1
        \\  n1 = Bool.not(n0) : Bool
        \\  n2 = switch n0 : I64
        \\    arm 0
        \\      value p3
        \\    arm 1
        \\      value p2
        \\  value n2
        \\
    );
}

// `if p0 { p1 or p2 } else { p2 }`.
fn switchOverOr(f: *Fixture) Allocator.Error!Ref {
    const t = try connectiveOf(f, .or_, Ref.rowParam(1), &.{Ref.rowParam(2)});
    return switchOf(f, Ref.rowParam(0), Ref.rowParam(2), t, try f.types.boolTy());
}

// `if p0 { p1 and p3 } else { p2 and p3 }`.
fn switchOverAnds(f: *Fixture) Allocator.Error!Ref {
    const e = try connectiveOf(f, .and_, Ref.rowParam(2), &.{Ref.rowParam(3)});
    const t = try connectiveOf(f, .and_, Ref.rowParam(1), &.{Ref.rowParam(3)});
    return switchOf(f, Ref.rowParam(0), e, t, try f.types.boolTy());
}

test "N7d: a switch whose arm is an Or or And ending in the other arm is a connective" {
    try expectRewrite(&.{ .bool_, .bool_, .bool_ }, .bool_, switchOverOr, &.{},
        \\row r0 (Bool, Bool, Bool) -> Bool
        \\  n0 = or(p1) : Bool
        \\    operand
        \\      value p2
        \\  n1 = and(p0) : Bool
        \\    operand
        \\      value p1
        \\  n2 = or(n1) : Bool
        \\    operand
        \\      value p2
        \\  value n2
        \\
    );
    try expectRewrite(&.{ .bool_, .bool_, .bool_, .bool_ }, .bool_, switchOverAnds, &.{},
        \\row r0 (Bool, Bool, Bool, Bool) -> Bool
        \\  n0 = and(p2) : Bool
        \\    operand
        \\      value p3
        \\  n1 = and(p1) : Bool
        \\    operand
        \\      value p3
        \\  n2 = switch p0 : Bool
        \\    arm 0
        \\      value p2
        \\    arm 1
        \\      value p1
        \\  n3 = and(n2) : Bool
        \\    operand
        \\      value p3
        \\  value n3
        \\
    );
}

// `if p0 { if p2 { p3 } else { p4 } } else { if p1 { p3 } else { p4 } }`, and
// with `mirror` the True arm's arms swapped.
fn mergeOf(f: *Fixture, mirror: bool) Allocator.Error!Ref {
    const i64_ty = try f.types.intTy(.i64);
    const a0 = try f.b.openArm(Ref.rowParam(0), 0);
    try f.b.close(.{ .value = &.{try switchOf(f, Ref.rowParam(1), Ref.rowParam(3), Ref.rowParam(4), i64_ty)} });
    const a1 = try f.b.openArm(Ref.rowParam(0), 1);
    const t = if (mirror)
        try switchOf(f, Ref.rowParam(2), Ref.rowParam(4), Ref.rowParam(3), i64_ty)
    else
        try switchOf(f, Ref.rowParam(2), Ref.rowParam(3), Ref.rowParam(4), i64_ty);
    try f.b.close(.{ .value = &.{t} });
    return f.b.switchOn(Ref.rowParam(0), &.{ a0, a1 }, &.{}, &.{i64_ty}, &.{});
}

fn merge(f: *Fixture) Allocator.Error!Ref {
    return mergeOf(f, false);
}

fn mirrorMerge(f: *Fixture) Allocator.Error!Ref {
    return mergeOf(f, true);
}

test "N7d: two switches on the arms of a switch over the same arms merge into one switch on a switch" {
    try expectRewrite(&.{ .bool_, .bool_, .bool_, .i64, .i64 }, .i64, merge, &.{},
        \\row r0 (Bool, Bool, Bool, I64, I64) -> I64
        \\  n2 = switch p0 : Bool
        \\    arm 0
        \\      value p1
        \\    arm 1
        \\      value p2
        \\  n3 = switch n2 : I64
        \\    arm 0
        \\      value p3
        \\    arm 1
        \\      value p4
        \\  value n3
        \\
    );
    try expectRewrite(&.{ .bool_, .bool_, .bool_, .i64, .i64 }, .i64, mirrorMerge, &.{},
        \\row r0 (Bool, Bool, Bool, I64, I64) -> I64
        \\  n3 = switch p0 : Bool
        \\    arm 0
        \\      n2 = Bool.not(p1) : Bool
        \\      value n2
        \\    arm 1
        \\      value p2
        \\  n6 = switch p0 : Bool
        \\    arm 0
        \\      n4 = Bool.not(p1) : Bool
        \\      value p1
        \\    arm 1
        \\      n5 = Bool.not(p2) : Bool
        \\      value n5
        \\  n7 = switch n6 : I64
        \\    arm 0
        \\      value p3
        \\    arm 1
        \\      value p4
        \\  value n7
        \\
    );
}

// The N15a row of `method` whose second argument pattern is `kind`: `prim`
// for the flattening row, `identity` or `absorbing` for the others.
fn n15aIndex(method: prims.Method, kind: std.meta.Tag(table.Pat)) usize {
    for (table.rules, 0..) |r, i| {
        if (!std.mem.eql(u8, r.step, "N15a") or r.root_prim.?.method != method) continue;
        if (r.args[1] == kind) return i;
    }
    unreachable; // the table holds an N15a row for every method and kind asked
}

test "N15a: a chain is one Prim over its operands in order, whatever its grouping, and the knockout stops it" {
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    const i64_ty = try f.types.intTy(.i64);
    _ = try f.b.beginRow(&.{ i64_ty, i64_ty, i64_ty, i64_ty }, i64_ty);
    const p = [_]Ref{ Ref.rowParam(0), Ref.rowParam(1), Ref.rowParam(2), Ref.rowParam(3) };
    // (a ^ b) ^ (c ^ d) and a ^ ((b ^ c) ^ d) are one node over a, b, c, d.
    const left = try f.b.call(.i64, .bitwise_xor, &.{ try f.b.call(.i64, .bitwise_xor, &.{ p[0], p[1] }), try f.b.call(.i64, .bitwise_xor, &.{ p[2], p[3] }) });
    const right = try f.b.call(.i64, .bitwise_xor, &.{ p[0], try f.b.call(.i64, .bitwise_xor, &.{ try f.b.call(.i64, .bitwise_xor, &.{ p[1], p[2] }), p[3] }) });
    try testing.expectEqual(left, right);
    try testing.expectEqualSlices(Ref, &p, f.store.refSlice(f.store.node(left.nodeId()).args));
    // A chain of another builtin stays an operand.
    const mixed = try f.b.call(.i64, .bitwise_xor, &.{ p[0], try f.b.call(.i64, .bitwise_and, &.{ p[1], p[2] }) });
    try testing.expectEqual(@as(usize, 2), f.store.refSlice(f.store.node(mixed.nodeId()).args).len);
    try f.b.endRow(.{ .value = &.{left} });
    try verifyOk(&f);

    var g: Fixture = undefined;
    g.init();
    defer g.deinit();
    g.b.hooks.knocked_out[n15aIndex(.bitwise_xor, .prim)] = true;
    const g_ty = try g.types.intTy(.i64);
    _ = try g.b.beginRow(&.{ g_ty, g_ty, g_ty }, g_ty);
    const nested = try g.b.call(.i64, .bitwise_xor, &.{ Ref.rowParam(0), try g.b.call(.i64, .bitwise_xor, &.{ Ref.rowParam(1), Ref.rowParam(2) }) });
    try testing.expectEqual(@as(usize, 2), g.store.refSlice(g.store.node(nested.nodeId()).args).len);
    try g.b.endRow(.{ .value = &.{nested} });
}

test "N15a: an identity drops out of a chain, a chain of one operand is it, and all ones is the identity of bitwise_and at its own type" {
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    const u8_ty = try f.types.intTy(.u8);
    const i8_ty = try f.types.intTy(.i8);
    _ = try f.b.beginRow(&.{ u8_ty, u8_ty, i8_ty }, u8_ty);
    const x = Ref.rowParam(0);
    const y = Ref.rowParam(1);
    // 255 is all ones in `U8`, -1 in `I8`; 127 is neither.
    try testing.expectEqual(x, try f.b.call(.u8, .bitwise_and, &.{ x, try f.b.litInt(u8_ty, 255) }));
    try testing.expectEqual(Ref.rowParam(2), try f.b.call(.i8, .bitwise_and, &.{ try f.b.litInt(i8_ty, -1), Ref.rowParam(2) }));
    try testing.expect(try f.b.call(.u8, .bitwise_and, &.{ x, try f.b.litInt(u8_ty, 127) }) != x);
    // x + 0 + y is x + y.
    const chain = try f.b.call(.u8, .plus_wrap, &.{ x, try f.b.call(.u8, .plus_wrap, &.{ try f.b.litInt(u8_ty, 0), y }) });
    try testing.expectEqualSlices(Ref, &.{ x, y }, f.store.refSlice(f.store.node(chain.nodeId()).args));
    try f.b.endRow(.{ .value = &.{chain} });
    try verifyOk(&f);

    var g: Fixture = undefined;
    g.init();
    defer g.deinit();
    g.b.hooks.knocked_out[n15aIndex(.times_wrap, .identity)] = true;
    const g_ty = try g.types.intTy(.i64);
    _ = try g.b.beginRow(&.{g_ty}, g_ty);
    const kept = try g.b.call(.i64, .times_wrap, &.{ Ref.rowParam(0), try g.b.litInt(g_ty, 1) });
    try testing.expect(kept != Ref.rowParam(0));
    try g.b.endRow(.{ .value = &.{kept} });
}

test "N15a: an absorbing operand is the chain at any position, all ones absorbs bitwise_or at its own type, and a dropped operand that can fail keeps it" {
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    const u8_ty = try f.types.intTy(.u8);
    _ = try f.b.beginRow(&.{ u8_ty, u8_ty, u8_ty }, u8_ty);
    const x = Ref.rowParam(0);
    const y = Ref.rowParam(1);
    const zero = try f.b.litInt(u8_ty, 0);
    const ones = try f.b.litInt(u8_ty, 255);
    try testing.expectEqual(zero, try f.b.call(.u8, .bitwise_and, &.{ x, zero, y }));
    try testing.expectEqual(zero, try f.b.call(.u8, .times_wrap, &.{ x, try f.b.call(.u8, .times_wrap, &.{ y, zero }) }));
    try testing.expectEqual(ones, try f.b.call(.u8, .bitwise_or, &.{ ones, x }));
    // 127 is not all ones in `U8`.
    try testing.expect(try f.b.call(.u8, .bitwise_or, &.{ try f.b.litInt(u8_ty, 127), x }) != try f.b.litInt(u8_ty, 127));
    // `div_trunc` fails on a zero divisor, so dropping it would drop the failure.
    const fails = try f.b.call(.u8, .div_trunc, &.{ x, Ref.rowParam(2) });
    const kept = try f.b.call(.u8, .bitwise_and, &.{ y, fails, zero });
    try testing.expect(kept != zero);
    try f.b.endRow(.{ .value = &.{kept} });
    try verifyOk(&f);

    var g: Fixture = undefined;
    g.init();
    defer g.deinit();
    g.b.hooks.knocked_out[n15aIndex(.bitwise_and, .absorbing)] = true;
    const g_ty = try g.types.intTy(.i64);
    _ = try g.b.beginRow(&.{g_ty}, g_ty);
    const g_zero = try g.b.litInt(g_ty, 0);
    const stays = try g.b.call(.i64, .bitwise_and, &.{ Ref.rowParam(0), g_zero });
    try testing.expect(stays != g_zero);
    try g.b.endRow(.{ .value = &.{stays} });
}

// A literal switch on `x` over the `I64` literals `keys`, whose arm `i` ends
// in `values[i]` and whose default arm ends in `values[keys.len]`; an arm
// value of null is built by `inner`, which reads the arm's index.
// The errors of the test helpers that build switches: allocation, and a
// check an inner arm makes.
const HelperError = Allocator.Error || error{TestExpectedEqual};

fn litSwitchOf(b: *Builder, x: Ref, keys: []const i128, values: []const ?Ref, inner: anytype) HelperError!Ref {
    const i64_ty = try b.types.intTy(.i64);
    var ids: [8]u32 = undefined;
    for (keys, ids[0..keys.len]) |k, *id| id.* = (try b.internLit(i64_ty, .{ .int = @bitCast(k) })).index();
    var arms: [9]RegionId = undefined;
    for (values, 0..) |v, i| {
        arms[i] = try b.openLitArm(x, ids[0..keys.len], @intCast(i));
        const value = v orelse try inner.build(b, i);
        try b.close(.{ .value = &.{value} });
    }
    const out_ty = if (values[0]) |v| b.store.refTy(b.row, v) else i64_ty;
    return b.switchOn(x, arms[0..values.len], &.{}, &.{out_ty}, ids[0..keys.len]);
}

const NoInner = struct {
    fn build(_: NoInner, _: *Builder, _: usize) HelperError!Ref {
        unreachable; // NoInner is only used where no inner builder is ever invoked
    }
};

// The keys of the literal switch `ref`, as integers.
fn litKeys(b: *const Builder, ref: Ref, out: []i128) []i128 {
    const keys = b.store.wordSlice(b.store.node(ref.nodeId()).aux);
    for (keys, out[0..keys.len]) |k, *o| o.* = @intCast(Builder.litIntValue(b.types, b.store.lit(LitId.of(k))).?);
    return out[0..keys.len];
}

fn armOf(b: *const Builder, ref: Ref, i: usize) Ref {
    return b.armValue(b.store.regionSlice(b.store.node(ref.nodeId()).regions)[i]).?;
}

test "N7: a literal switch has its keyed arms in ascending order and keeps the first arm of a repeated key" {
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    const i64_ty = try f.types.intTy(.i64);
    _ = try f.b.beginRow(&.{ i64_ty, i64_ty, i64_ty, i64_ty, i64_ty }, i64_ty);
    const p = Ref.rowParam;
    const sw = try litSwitchOf(&f.b, p(0), &.{ 2, 1, 2 }, &.{ p(1), p(2), p(3), p(4) }, NoInner{});
    var buf: [8]i128 = undefined;
    try testing.expectEqualSlices(i128, &.{ 1, 2 }, litKeys(&f.b, sw, &buf));
    try testing.expectEqual(p(2), armOf(&f.b, sw, 0));
    try testing.expectEqual(p(1), armOf(&f.b, sw, 1));
    try testing.expectEqual(p(4), armOf(&f.b, sw, 2));
    try f.b.endRow(.{ .value = &.{sw} });
    var report = try @import("verify.zig").verifyAll(testing.allocator, &f.store, &f.types);
    defer report.deinit();
    try testing.expect(report.ok());
}

test "N13c and N13d on literals: a known literal takes its arm, an arm's key decides a nested switch, and a default arm drops the keys it excludes" {
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    const i64_ty = try f.types.intTy(.i64);
    _ = try f.b.beginRow(&.{ i64_ty, i64_ty, i64_ty, i64_ty }, i64_ty);
    const p = Ref.rowParam;
    const three = try f.b.litInt(i64_ty, 3);
    try testing.expectEqual(p(2), try litSwitchOf(&f.b, three, &.{ 1, 3 }, &.{ p(1), p(2), p(3) }, NoInner{}));
    try testing.expectEqual(p(3), try litSwitchOf(&f.b, three, &.{ 1, 2 }, &.{ p(1), p(2), p(3) }, NoInner{}));

    // switch x { 1: switch x { 1: p1, _: p2 }, _: switch x { 1: p1, 2: p2, _: p3 } }
    const Inner = struct {
        fn build(_: @This(), b: *Builder, arm: usize) HelperError!Ref {
            if (arm == 0) return litSwitchOf(b, p(0), &.{1}, &.{ p(1), p(2) }, NoInner{});
            const sw = try litSwitchOf(b, p(0), &.{ 1, 2 }, &.{ p(1), p(2), p(3) }, NoInner{});
            var buf: [8]i128 = undefined;
            try testing.expectEqualSlices(i128, &.{2}, litKeys(b, sw, &buf));
            return sw;
        }
    };
    const outer = try litSwitchOf(&f.b, p(0), &.{1}, &.{ null, null }, Inner{});
    try testing.expectEqual(p(1), armOf(&f.b, outer, 0));
    try f.b.endRow(.{ .value = &.{outer} });
}

test "N7c: nested literal switches on one scrutinee are one switch, in whichever order they were written" {
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    const i64_ty = try f.types.intTy(.i64);
    _ = try f.b.beginRow(&.{ i64_ty, i64_ty, i64_ty, i64_ty }, i64_ty);
    const p = Ref.rowParam;
    // if x == 1 a else if x == 2 b else c, as the walk writes it, and with the tests swapped.
    const Chain = struct {
        first: i128,
        second: i128,
        values: [3]Ref,
        fn build(self: @This(), b: *Builder, _: usize) HelperError!Ref {
            return litSwitchOf(b, p(0), &.{self.second}, &.{ self.values[1], self.values[2] }, NoInner{});
        }
    };
    const one: Chain = .{ .first = 1, .second = 2, .values = .{ p(1), p(2), p(3) } };
    const two: Chain = .{ .first = 2, .second = 1, .values = .{ p(2), p(1), p(3) } };
    const a = try litSwitchOf(&f.b, p(0), &.{one.first}, &.{ one.values[0], null }, one);
    const b = try litSwitchOf(&f.b, p(0), &.{two.first}, &.{ two.values[0], null }, two);
    var buf: [8]i128 = undefined;
    try testing.expectEqualSlices(i128, &.{ 1, 2 }, litKeys(&f.b, a, &buf));
    var cmp: equal.Comparison = .{ .gpa = testing.allocator, .store = &f.store };
    defer cmp.deinit();
    try testing.expect(try cmp.values(a, b));
    // Other arms for the keys are another switch.
    const other: Chain = .{ .first = 1, .second = 2, .values = .{ p(2), p(1), p(3) } };
    const c = try litSwitchOf(&f.b, p(0), &.{other.first}, &.{ other.values[0], null }, other);
    try testing.expect(!try cmp.values(a, c));
    try f.b.endRow(.{ .value = &.{a} });
    var report = try @import("verify.zig").verifyAll(testing.allocator, &f.store, &f.types);
    defer report.deinit();
    try testing.expect(report.ok());
}

test "N15c: a literal operand of integer is_eq, plus and times goes last, and two literals stay as written" {
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    const i64_ty = try f.types.intTy(.i64);
    _ = try f.b.beginRow(&.{i64_ty}, i64_ty);
    const p = Ref.rowParam;
    const three = try f.b.litInt(i64_ty, 3);
    for ([_]prims.Method{ .is_eq, .plus, .times }) |m| {
        const swapped = try f.b.call(.i64, m, &.{ three, p(0) });
        const n = f.store.node(swapped.nodeId());
        try testing.expectEqualSlices(Ref, &.{ p(0), three }, f.store.refSlice(n.args));
    }
    // Over two literals `not_lit` fails; `minus` is not commutative.
    for (table.rules, 0..) |r, i| f.b.hooks.knocked_out[i] = r.tier == .evaluation;
    const four = try f.b.litInt(i64_ty, 4);
    const both = f.store.node((try f.b.call(.i64, .plus, &.{ three, four })).nodeId());
    try testing.expectEqualSlices(Ref, &.{ three, four }, f.store.refSlice(both.args));
    const minus = f.store.node((try f.b.call(.i64, .minus, &.{ three, p(0) })).nodeId());
    try testing.expectEqualSlices(Ref, &.{ three, p(0) }, f.store.refSlice(minus.args));
    for (table.rules, 0..) |r, i| f.b.hooks.knocked_out[i] = std.mem.eql(u8, r.step, "N15c");
    const off = f.store.node((try f.b.call(.i64, .plus, &.{ three, p(0) })).nodeId());
    try testing.expectEqualSlices(Ref, &.{ three, p(0) }, f.store.refSlice(off.args));
    try f.b.endRow(.{ .value = &.{p(0)} });
}

test "N15c, parameter half: two root parameters of integer plus, times and is_eq, and of Str is_eq, go in parameter order; other operands and other rows stay, and the knockout stops it" {
    for ([_]bool{ false, true }) |knocked| {
        var f: Fixture = undefined;
        f.init();
        defer f.deinit();
        if (knocked) f.b.hooks.algorithms_off.insert(.param_order);
        const i64_ty = try f.types.intTy(.i64);
        const str_ty = try f.types.strTy();
        const row = try f.b.beginRow(&.{ i64_ty, i64_ty, str_ty, str_ty }, i64_ty);
        f.store.rows.items[row.index()].fixed_params = true;
        const p = Ref.rowParam;
        const args = struct {
            fn of(fx: *Fixture, r: Ref) []const Ref {
                return fx.store.refSlice(fx.store.node(r.nodeId()).args);
            }
        }.of;
        const want: [2]Ref = if (knocked) .{ p(1), p(0) } else .{ p(0), p(1) };
        for ([_]prims.Method{ .plus, .times, .is_eq }) |m| try testing.expectEqualSlices(Ref, &want, args(&f, try f.b.call(.i64, m, &.{ p(1), p(0) })));
        const str_want: [2]Ref = if (knocked) .{ p(3), p(2) } else .{ p(2), p(3) };
        try testing.expectEqualSlices(Ref, &str_want, args(&f, try f.b.call(.str, .is_eq, &.{ p(3), p(2) })));
        // `minus` is not commutative, and a parameter beside a node keeps its place.
        try testing.expectEqualSlices(Ref, &.{ p(1), p(0) }, args(&f, try f.b.call(.i64, .minus, &.{ p(1), p(0) })));
        const node = try f.b.call(.i64, .minus, &.{ p(0), p(1) });
        try testing.expectEqualSlices(Ref, &.{ node, p(0) }, args(&f, try f.b.call(.i64, .plus, &.{ node, p(0) })));
        // A region parameter is no root parameter.
        const lb = try f.b.openRegion(.loop_body, &.{ i64_ty, i64_ty });
        const s1 = Ref.regionParam(lb, 1);
        try testing.expectEqualSlices(Ref, &.{ s1, p(0) }, args(&f, try f.b.call(.i64, .plus, &.{ s1, p(0) })));
        try f.b.close(.{ .continue_ = &.{s1} });
        try f.b.endRow(.{ .value = &.{p(0)} });
        // A row whose parameters are numbered in first-read order keeps them as written.
        _ = try f.b.beginRow(&.{ i64_ty, i64_ty }, i64_ty);
        try testing.expectEqualSlices(Ref, &.{ p(1), p(0) }, args(&f, try f.b.call(.i64, .plus, &.{ p(1), p(0) })));
        try f.b.endRow(.{ .value = &.{p(0)} });
    }
}

test "T1.11 and the other speculatable conditions read the operand cone: a field of a loop output keeps x - x and x * 0" {
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    const i64_ty = try f.types.intTy(.i64);
    const rec_ty = try f.types.recordTy(&.{ .{ .name = "spare", .ty = i64_ty }, .{ .name = "total", .ty = i64_ty } });
    _ = try f.b.beginRow(&.{i64_ty}, i64_ty);
    const zero = try f.b.litInt(i64_ty, 0);
    const lb = try f.b.openRegion(.loop_body, &.{ i64_ty, rec_ty });
    const acc = Ref.regionParam(lb, 1);
    const next = try f.b.record(rec_ty, &.{
        try f.b.field(acc, 0),
        try f.b.call(.i64, .plus, &.{ try f.b.field(acc, 1), Ref.regionParam(lb, 0) }),
    });
    try f.b.close(.{ .continue_ = &.{next} });
    const init = try f.b.record(rec_ty, &.{ zero, zero });
    const loop = try f.b.loopOf(.for_range, &.{ zero, Ref.rowParam(0), init }, lb, &.{rec_ty});
    // The Field node is flagged speculatable, the loop it reads is not.
    const total = try f.b.field(loop, 1);
    try testing.expect(f.store.node(total.nodeId()).flags.speculatable);
    try testing.expect(!f.store.node(loop.nodeId()).flags.speculatable);
    const minus = try f.b.call(.i64, .minus, &.{ total, total });
    try testing.expectEqual(Op.prim, f.store.node(minus.nodeId()).op);
    const times = try f.b.call(.i64, .times, &.{ total, zero });
    try testing.expectEqual(Op.prim, f.store.node(times.nodeId()).op);
    // The same rules still fire over an operand whose cone is speculatable.
    try testing.expectEqual(zero, try f.b.call(.i64, .minus, &.{ Ref.rowParam(0), Ref.rowParam(0) }));
    try testing.expectEqual(zero, try f.b.call(.i64, .times, &.{ Ref.rowParam(0), zero }));
    try f.b.endRow(.{ .value = &.{try f.b.call(.i64, .plus, &.{ minus, times })} });
    try verifyOk(&f);
}

test "N13j over floats: a fold is the IEEE result of the type, with Roc's one NaN and the bits of a negative zero" {
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    const f64_ty = try f.types.floatTy(.f64);
    const f32_ty = try f.types.floatTy(.f32);
    const bool_ty = try f.types.boolTy();
    _ = try f.b.beginRow(&.{}, bool_ty);
    const lit = struct {
        fn at(x: *Fixture, ty: TyId, bits: u64) Allocator.Error!Ref {
            return x.b.litFloatBits(ty, bits);
        }
    }.at;
    // 1.5 + 2.25 = 3.75
    try testing.expectEqual(try lit(&f, f64_ty, 0x400e000000000000), try f.b.call(.f64, .plus, &.{ try lit(&f, f64_ty, 0x3ff8000000000000), try lit(&f, f64_ty, 0x4002000000000000) }));
    // 0.1 + 0.2 is not 0.3 in F64, and is 0.3 rounded in F32.
    try testing.expectEqual(try lit(&f, f64_ty, 0x3fd3333333333334), try f.b.call(.f64, .plus, &.{ try lit(&f, f64_ty, 0x3fb999999999999a), try lit(&f, f64_ty, 0x3fc999999999999a) }));
    try testing.expectEqual(try lit(&f, f32_ty, 0x3e99999a), try f.b.call(.f32, .plus, &.{ try lit(&f, f32_ty, 0x3dcccccd), try lit(&f, f32_ty, 0x3e4ccccd) }));
    // inf - inf is the canonical NaN of the type.
    try testing.expectEqual(try lit(&f, f64_ty, 0x7ff8000000000000), try f.b.call(.f64, .minus, &.{ try lit(&f, f64_ty, 0x7ff0000000000000), try lit(&f, f64_ty, 0x7ff0000000000000) }));
    try testing.expectEqual(try lit(&f, f32_ty, 0x7fc00000), try f.b.call(.f32, .minus, &.{ try lit(&f, f32_ty, 0x7f800000), try lit(&f, f32_ty, 0x7f800000) }));
    // -0.0 * 1.0 keeps the sign bit.
    try testing.expectEqual(try lit(&f, f64_ty, 0x8000000000000000), try f.b.call(.f64, .times, &.{ try lit(&f, f64_ty, 0x8000000000000000), try lit(&f, f64_ty, 0x3ff0000000000000) }));
    // Comparisons follow IEEE: NaN equals nothing, and -0.0 equals 0.0.
    const nan = try lit(&f, f64_ty, 0x7ff8000000000000);
    try testing.expectEqual(try f.b.litBool(false), try f.b.call(.f64, .is_eq, &.{ nan, nan }));
    try testing.expectEqual(try f.b.litBool(false), try f.b.call(.f64, .is_lt, &.{ nan, try lit(&f, f64_ty, 0) }));
    try testing.expectEqual(try f.b.litBool(true), try f.b.call(.f64, .is_eq, &.{ try lit(&f, f64_ty, 0x8000000000000000), try lit(&f, f64_ty, 0) }));
    try f.b.endRow(.{ .value = &.{try f.b.litBool(true)} });
}

test "N13j over Str: equality and concatenation of literals fold, and the knockout stops them" {
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    const bool_ty = try f.types.boolTy();
    _ = try f.b.beginRow(&.{}, bool_ty);
    try testing.expectEqual(try f.b.litBool(true), try f.b.call(.str, .is_eq, &.{ try f.b.litStr("ab"), try f.b.litStr("ab") }));
    try testing.expectEqual(try f.b.litBool(false), try f.b.call(.str, .is_eq, &.{ try f.b.litStr("ab"), try f.b.litStr("abc") }));
    try testing.expectEqual(try f.b.litStr("abc"), try f.b.call(.str, .concat, &.{ try f.b.litStr("ab"), try f.b.litStr("c") }));
    f.b.hooks.knocked_out[ruleIndexArgs("N13j", .prim, 0)] = true;
    f.b.hooks.knocked_out[ruleIndexArgs("N13j", .prim, 1)] = true;
    const kept = try f.b.call(.str, .is_eq, &.{ try f.b.litStr("x"), try f.b.litStr("x") });
    try testing.expect(f.store.node(kept.nodeId()).op == .prim);
    try f.b.endRow(.{ .value = &.{try f.b.litBool(true)} });
}

test "N13j in a chain: two adjacent literals fold into one, and a Str literal goes last in an equality" {
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    const u64_ty = try f.types.intTy(.u64);
    const str_ty = try f.types.strTy();
    _ = try f.b.beginRow(&.{ u64_ty, str_ty }, u64_ty);
    const p = Ref.rowParam;
    // p0 +% 1 +% 2 is p0 +% 3, in either grouping.
    const left = try f.b.call(.u64, .plus_wrap, &.{ try f.b.call(.u64, .plus_wrap, &.{ p(0), try f.b.litInt(u64_ty, 1) }), try f.b.litInt(u64_ty, 2) });
    const right = try f.b.call(.u64, .plus_wrap, &.{ p(0), try f.b.litInt(u64_ty, 3) });
    try testing.expectEqual(right, left);
    // "a" == p1 is p1 == "a".
    const lit = try f.b.litStr("a");
    const swapped = try f.b.call(.str, .is_eq, &.{ lit, p(1) });
    try testing.expectEqualSlices(Ref, &.{ p(1), lit }, f.store.refSlice(f.store.node(swapped.nodeId()).args));
    try f.b.endRow(.{ .value = &.{left} });
    try verifyOk(&f);
}

test "N13d on Bool.not: a negation of a Bool an earlier And operand decided is the opposite literal, and the knockout stops it" {
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    const bool_ty = try f.types.boolTy();
    _ = try f.b.beginRow(&.{bool_ty}, bool_ty);
    const p = Ref.rowParam(0);
    // p and !p: the second operand sees p true, so it is False, and False absorbs.
    const r = try f.b.openOperand(&.{p}, .and_);
    const negated = try f.b.call(.bool_, .not, &.{p});
    try testing.expectEqual(try f.b.litBool(false), negated);
    try testing.expectEqual(@as(u32, 1), f.b.hooks.algorithms_fired.get(.decided_not));
    try f.b.close(.{ .value = &.{negated} });
    try f.b.endRow(.{ .value = &.{try f.b.andOf(p, &.{r})} });

    var g: Fixture = undefined;
    g.init();
    defer g.deinit();
    g.b.hooks.algorithms_off.insert(.decided_not);
    const g_bool = try g.types.boolTy();
    _ = try g.b.beginRow(&.{g_bool}, g_bool);
    _ = try g.b.openOperand(&.{Ref.rowParam(0)}, .and_);
    const kept = try g.b.call(.bool_, .not, &.{Ref.rowParam(0)});
    try testing.expect(g.store.node(kept.nodeId()).op == .prim);
    try g.b.close(.{ .value = &.{kept} });
    try g.b.endRow(.{ .value = &.{Ref.rowParam(0)} });
}

// `!p and p` or `!p or p`, built with the operand `p` after `!p`.
fn negatedFirst(f: *Fixture, op: Op) Allocator.Error!Ref {
    const p = Ref.rowParam(0);
    const not_p = try f.b.call(.bool_, .not, &.{p});
    const r = try f.b.openOperand(&.{not_p}, op);
    try f.b.close(.{ .value = &.{p} });
    return if (op == .and_) f.b.andOf(not_p, &.{r}) else f.b.orOf(not_p, &.{r});
}

test "N13d through a negation: an operand after its negation is decided, so `!p and p` is False and `!p or p` is True, and the knockout stops it" {
    inline for (.{ .{ Op.and_, false }, .{ Op.or_, true } }) |case| {
        var f: Fixture = undefined;
        f.init();
        defer f.deinit();
        const bool_ty = try f.types.boolTy();
        _ = try f.b.beginRow(&.{bool_ty}, bool_ty);
        const out = try negatedFirst(&f, case[0]);
        try testing.expectEqual(try f.b.litBool(case[1]), out);
        try f.b.endRow(.{ .value = &.{out} });
        try verifyOk(&f);

        var g: Fixture = undefined;
        g.init();
        defer g.deinit();
        g.b.hooks.algorithms_off.insert(.negated_operand);
        const g_bool = try g.types.boolTy();
        _ = try g.b.beginRow(&.{g_bool}, g_bool);
        const kept = try negatedFirst(&g, case[0]);
        try testing.expect(g.store.node(kept.nodeId()).op == case[0]);
        try g.b.endRow(.{ .value = &.{kept} });
    }
}

test "N13d through a negation: an arm of a switch on `Bool.not(p)` does not decide `p`" {
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    const bool_ty = try f.types.boolTy();
    _ = try f.b.beginRow(&.{bool_ty}, bool_ty);
    const p = Ref.rowParam(0);
    const not_p = try f.b.call(.bool_, .not, &.{p});
    _ = try f.b.openArm(not_p, 1);
    try testing.expectEqual(@as(?u32, null), try f.b.knownKey(p));
    try testing.expectEqual(@as(?u32, 1), try f.b.knownKey(not_p));
    try f.b.close(.{ .value = &.{p} });
    try f.b.endRow(.{ .value = &.{p} });
}

// `switch s { Err => crash, Ok(v) => v }` over the `Try` that the chain
// `if p0 Err else if p1 Err else Ok(p2)` gives: N13w's case, with the crash
// built by `crashOf`. The rebuild sets `sole_reads`; the test does it here.
fn rejectedChain(f: *Fixture, comptime crashOf: fn (*Builder, TyId, Ref) Allocator.Error!Ref) Allocator.Error!Ref {
    const i64_ty = try f.types.intTy(.i64);
    const try_ty = try f.types.tagUnionTy(&.{ .{ .name = "Err", .payload = &.{} }, .{ .name = "Ok", .payload = &.{i64_ty} } });
    const err = try f.types.name("Err");
    const ok = try f.types.name("Ok");
    const p = Ref.rowParam;
    var outer: [2]RegionId = undefined;
    outer[0] = try f.b.openArm(p(0), 0);
    var inner: [2]RegionId = undefined;
    inner[0] = try f.b.openArm(p(1), 0);
    try f.b.close(.{ .value = &.{try f.b.tag(try_ty, ok, &.{p(2)})} });
    inner[1] = try f.b.openArm(p(1), 1);
    try f.b.close(.{ .value = &.{try f.b.tag(try_ty, err, &.{})} });
    try f.b.close(.{ .value = &.{try f.b.switchOn(p(1), &inner, &.{}, &.{try_ty}, &.{})} });
    outer[1] = try f.b.openArm(p(0), 1);
    try f.b.close(.{ .value = &.{try f.b.tag(try_ty, err, &.{})} });
    const s = try f.b.switchOn(p(0), &outer, &.{}, &.{try_ty}, &.{});
    var arms: [2]RegionId = undefined;
    arms[0] = try f.b.openTagArm(s, err);
    try f.b.close(.{ .value = &.{try crashOf(&f.b, i64_ty, try f.b.litStr("rejected"))} });
    arms[1] = try f.b.openTagArm(s, ok);
    try f.b.close(.{ .value = &.{try f.b.payload(s, ok, 0)} });
    f.b.sole_reads = &.{s};
    defer f.b.sole_reads = &.{};
    return f.b.tagSwitchOn(s, &.{ err, ok }, &arms, &.{}, &.{i64_ty});
}

test "N13w: a switch on a chain of tests whose every other value reaches a rejected literal is the one value, and the knockout and an author's crash stop it" {
    const Case = enum { fires, knocked, written };
    inline for (comptime std.enums.values(Case)) |case| {
        var f: Fixture = undefined;
        f.init();
        defer f.deinit();
        if (case == .knocked) f.b.hooks.algorithms_off.insert(.rejected_arm);
        const bool_ty = try f.types.boolTy();
        const i64_ty = try f.types.intTy(.i64);
        const row = try f.b.beginRow(&.{ bool_ty, bool_ty, i64_ty }, i64_ty);
        const out = try rejectedChain(&f, if (case == .written) Builder.crash else Builder.rejectedLiteral);
        try f.b.endRow(.{ .value = &.{out} });
        try verifyOk(&f);
        switch (case) {
            // Both tests go: the value is the `Ok` payload.
            .fires => {
                try testing.expectEqual(Ref.rowParam(2), out);
                try testing.expectEqual(@as(u32, 1), f.b.hooks.algorithms_fired.get(.rejected_arm));
            },
            .knocked, .written => try testing.expectEqual(Op.switch_, f.store.node(out.nodeId()).op),
        }
        // Where the chain reaches no crash, the result is the payload.
        var arena = std.heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const eval = @import("eval.zig");
        var e = try eval.Evaluator.init(arena.allocator(), &f.store, &f.types, .strict);
        try testing.expect((try e.run(row, &.{ .{ .bool_ = false }, .{ .bool_ = false }, .{ .int = 7 } })).eql(.{ .int = 7 }));
    }
}

test "N13n mirrors: a match on x == k meets the And an if on x == k is, and the nested if N7d merges, and their knockout stops them" {
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    const i64_ty = try f.types.intTy(.i64);
    const bool_ty = try f.types.boolTy();
    _ = try f.b.beginRow(&.{ i64_ty, bool_ty, i64_ty, i64_ty }, bool_ty);
    const p = Ref.rowParam;
    var cmp: equal.Comparison = .{ .gpa = testing.allocator, .store = &f.store };
    defer cmp.deinit();
    // `x == 3 and b`, as `and_` builds it.
    const Conj = struct {
        fn build(b: *Builder, x: Ref, y: Ref) HelperError!Ref {
            const first = try b.call(.i64, .is_eq, &.{ x, try b.litInt(try b.types.intTy(.i64), 3) });
            const r = try b.openOperand(&.{first}, .and_);
            try b.close(.{ .value = &.{y} });
            return b.andOf(first, &.{r});
        }
    };
    // match x { 3 => b, _ => False } is N13o's `x == 3 and b`.
    const conj = try Conj.build(&f.b, p(0), p(1));
    try testing.expect(try cmp.values(conj, try litSwitchOf(&f.b, p(0), &.{3}, &.{ p(1), try f.b.litBool(false) }, NoInner{})));
    // match x { 3 => if b y else z, _ => z } is N7d's `if x == 3 and b y else z`.
    const Inner = struct {
        fn build(_: @This(), b: *Builder, i: usize) HelperError!Ref {
            std.debug.assert(i == 0);
            var arms: [2]RegionId = undefined;
            arms[0] = try b.openArm(Ref.rowParam(1), 0);
            try b.close(.{ .value = &.{Ref.rowParam(3)} });
            arms[1] = try b.openArm(Ref.rowParam(1), 1);
            try b.close(.{ .value = &.{Ref.rowParam(2)} });
            return b.switchOn(Ref.rowParam(1), &arms, &.{}, &.{try b.types.intTy(.i64)}, &.{});
        }
    };
    const nested = try litSwitchOf(&f.b, p(0), &.{3}, &.{ null, p(3) }, Inner{});
    var merged_arms: [2]RegionId = undefined;
    const c = try Conj.build(&f.b, p(0), p(1));
    merged_arms[0] = try f.b.openArm(c, 0);
    try f.b.close(.{ .value = &.{p(3)} });
    merged_arms[1] = try f.b.openArm(c, 1);
    try f.b.close(.{ .value = &.{p(2)} });
    const merged = try f.b.switchOn(c, &merged_arms, &.{}, &.{i64_ty}, &.{});
    try testing.expect(try cmp.values(nested, merged));
    for (table.rules, 0..) |r, i| f.b.hooks.knocked_out[i] = std.mem.endsWith(u8, r.step, "/N13n");
    try testing.expect(!try cmp.values(conj, try litSwitchOf(&f.b, p(0), &.{3}, &.{ p(1), try f.b.litBool(false) }, NoInner{})));
    try testing.expect(!try cmp.values(merged, try litSwitchOf(&f.b, p(0), &.{3}, &.{ null, p(3) }, Inner{})));
    try f.b.endRow(.{ .value = &.{conj} });
}

// `if x == first a else if second == x b else c`, as the walk builds it.
fn ifChain(b: *Builder, x: Ref, first: i128, second: i128, values: [3]Ref) HelperError!Ref {
    const i64_ty = try b.types.intTy(.i64);
    const t1 = try b.call(.i64, .is_eq, &.{ x, try b.litInt(i64_ty, first) });
    const else1 = try b.openArm(t1, 0);
    const t2 = try b.call(.i64, .is_eq, &.{ try b.litInt(i64_ty, second), x });
    var inner: [2]RegionId = undefined;
    inner[0] = try b.openArm(t2, 0);
    try b.close(.{ .value = &.{values[2]} });
    inner[1] = try b.openArm(t2, 1);
    try b.close(.{ .value = &.{values[1]} });
    const v2 = try b.switchOn(t2, &inner, &.{}, &.{i64_ty}, &.{});
    try b.close(.{ .value = &.{v2} });
    const then1 = try b.openArm(t1, 1);
    try b.close(.{ .value = &.{values[0]} });
    return b.switchOn(t1, &.{ else1, then1 }, &.{}, &.{i64_ty}, &.{});
}

test "N13n with N7c: an if chain of integer equality tests is the literal switch, with the literal on either side, and the knockout stops it" {
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    const i64_ty = try f.types.intTy(.i64);
    _ = try f.b.beginRow(&.{ i64_ty, i64_ty, i64_ty, i64_ty }, i64_ty);
    const p = Ref.rowParam;
    var cmp: equal.Comparison = .{ .gpa = testing.allocator, .store = &f.store };
    defer cmp.deinit();
    const match_ = try litSwitchOf(&f.b, p(0), &.{ 2, 1 }, &.{ p(2), p(1), p(3) }, NoInner{});
    const chain = try ifChain(&f.b, p(0), 1, 2, .{ p(1), p(2), p(3) });
    try testing.expect(try cmp.values(match_, chain));
    const swapped = try ifChain(&f.b, p(0), 2, 1, .{ p(2), p(1), p(3) });
    try testing.expect(try cmp.values(match_, swapped));
    for (table.rules, 0..) |r, i| f.b.hooks.knocked_out[i] = std.mem.eql(u8, r.step, "N13n");
    const off = try ifChain(&f.b, p(0), 1, 2, .{ p(1), p(2), p(3) });
    try testing.expect(!try cmp.values(match_, off));
    try f.b.endRow(.{ .value = &.{chain} });
}

test "N13e, N13f and N13t over literal switches: a match on x == k is the comparison, and a negation passes into the arms" {
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    const i64_ty = try f.types.intTy(.i64);
    const bool_ty = try f.types.boolTy();
    _ = try f.b.beginRow(&.{ i64_ty, bool_ty, bool_ty }, bool_ty);
    const p = Ref.rowParam;
    const t = try f.b.litBool(true);
    const fl = try f.b.litBool(false);
    const eq = try f.b.call(.i64, .is_eq, &.{ p(0), try f.b.litInt(i64_ty, 3) });
    // match x { 3 => True, _ => False } and its mirror.
    try testing.expectEqual(eq, try litSwitchOf(&f.b, p(0), &.{3}, &.{ t, fl }, NoInner{}));
    try testing.expectEqual(try f.b.call(.bool_, .not, &.{eq}), try litSwitchOf(&f.b, p(0), &.{3}, &.{ fl, t }, NoInner{}));
    // not(match x { 1 => a, 2 => b, _ => a }) is the match of the negations.
    const sw = try litSwitchOf(&f.b, p(0), &.{ 1, 2 }, &.{ p(1), p(2), p(1) }, NoInner{});
    const neg = try f.b.call(.bool_, .not, &.{sw});
    const na = try f.b.call(.bool_, .not, &.{p(1)});
    const nb = try f.b.call(.bool_, .not, &.{p(2)});
    const direct = try litSwitchOf(&f.b, p(0), &.{ 1, 2 }, &.{ na, nb, na }, NoInner{});
    var cmp: equal.Comparison = .{ .gpa = testing.allocator, .store = &f.store };
    defer cmp.deinit();
    try testing.expect(try cmp.values(neg, direct));
    try f.b.endRow(.{ .value = &.{neg} });
}

test "N13t over a tag switch: a negation passes into the arms of a match with Bool arms, and the knockout stops it" {
    for ([_]bool{ false, true }) |off| {
        var f: Fixture = undefined;
        f.init();
        defer f.deinit();
        if (off) f.b.hooks.knocked_out[ruleIndexArgs("N13t", .prim, 3)] = true;
        const i64_ty = try f.types.intTy(.i64);
        const bool_ty = try f.types.boolTy();
        const union_ty = try f.types.tagUnionTy(&.{ .{ .name = "A", .payload = &.{i64_ty} }, .{ .name = "B", .payload = &.{} } });
        _ = try f.b.beginRow(&.{ union_ty, bool_ty, bool_ty }, bool_ty);
        const p = Ref.rowParam;
        const names = [_]NameId{ try f.types.name("A"), try f.types.name("B") };
        // !(match u { A(_) => a, B => b }).
        var arms: [2]RegionId = undefined;
        for (&arms, names, [_]Ref{ p(1), p(2) }) |*a, name, v| {
            a.* = try f.b.openTagArm(p(0), name);
            try f.b.close(.{ .value = &.{v} });
        }
        const sw = try f.b.tagSwitchOn(p(0), &names, &arms, &.{}, &.{bool_ty});
        const neg = try f.b.call(.bool_, .not, &.{sw});
        const neg_node = f.store.node(neg.nodeId());
        if (off) {
            try testing.expectEqual(Op.prim, neg_node.op);
        } else {
            // The match of the negations.
            try testing.expectEqual(Op.switch_, neg_node.op);
            for (f.store.regionSlice(neg_node.regions), [_]Ref{ p(1), p(2) }) |r, v| {
                const arm = f.store.node(f.b.armValue(r).?.nodeId());
                try testing.expectEqual(Op.prim, arm.op);
                try testing.expectEqual(v, f.store.refSlice(arm.args)[0]);
            }
        }
        try f.b.endRow(.{ .value = &.{neg} });
        try verifyOk(&f);
    }
}

// Build one exit shape with `off` knocked out, verify it, and check that it
// computes `want` on each argument list.
const ExitCase = struct {
    f: Fixture = undefined,
    row: RowId = RowId.of(0),

    fn start(self: *ExitCase, off: ?ExitRule) void {
        self.f.init();
        if (off) |rule| self.f.b.hooks.exits_off.insert(rule);
    }

    fn body(self: *ExitCase) ir.Region {
        return self.f.store.region(self.f.store.row(self.row).body);
    }

    fn fired(self: *ExitCase, rule: ExitRule) u32 {
        return self.f.b.hooks.exits_fired.get(rule);
    }

    // The switch the body's `Value` end reads, whose arms all end in `Value`.
    fn valueSwitch(self: *ExitCase, end: ir.End) ?ir.Node {
        if (end.refs.len != 1) return null;
        const r = self.f.store.refSlice(end.refs)[0];
        if (r.kind != .node) return null;
        const nd = self.f.store.node(r.nodeId());
        if (nd.op != .switch_) return null;
        for (self.f.store.regionSlice(nd.regions)) |a| {
            if (self.f.store.region(a).end.kind != .value) return null;
        }
        return nd;
    }

    fn check(self: *ExitCase, cases: []const []const @import("eval.zig").Value, want: []const @import("eval.zig").Value) (@import("eval.zig").Error || error{TestUnexpectedResult})!void {
        try verifyOk(&self.f);
        const eval = @import("eval.zig");
        var arena = std.heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        var e = try eval.Evaluator.init(arena.allocator(), &self.f.store, &self.f.types, .strict);
        for (cases, want) |args, w| try testing.expect((try e.run(self.row, args)).eql(w));
    }
};

test "T6: a row body that ends in Return ends in Value, and the knockout stops it" {
    for ([_]?ExitRule{ null, .t6 }) |off| {
        var x: ExitCase = .{};
        x.start(off);
        defer x.f.deinit();
        const i64_ty = try x.f.types.intTy(.i64);
        x.row = try x.f.b.beginRow(&.{i64_ty}, i64_ty);
        try x.f.b.endRow(.{ .return_ = Ref.rowParam(0) });
        try testing.expectEqual(if (off == null) ir.EndKind.value else .return_, x.body().end.kind);
        try x.check(&.{&.{.{ .int = 4 }}}, &.{.{ .int = 4 }});
    }
}

test "T3: an exiting switch whose arms all return is a value switch the row returns, and the knockout stops it" {
    for ([_]?ExitRule{ null, .t3 }) |off| {
        var x: ExitCase = .{};
        x.start(off);
        defer x.f.deinit();
        const bool_ty = try x.f.types.boolTy();
        const i64_ty = try x.f.types.intTy(.i64);
        x.row = try x.f.b.beginRow(&.{ bool_ty, i64_ty, i64_ty }, i64_ty);
        const p = Ref.rowParam;
        const arm0 = try x.f.b.openArm(p(0), 0);
        try x.f.b.close(.{ .return_ = p(1) });
        const arm1 = try x.f.b.openArm(p(0), 1);
        try x.f.b.close(.{ .return_ = p(2) });
        const sw = try x.f.b.exitingSwitch(p(0), &.{ arm0, arm1 }, &.{}, &.{});
        try x.f.b.endRow(.{ .branch = sw });
        if (off == null) {
            try testing.expect(x.valueSwitch(x.body().end) != null);
            try testing.expectEqual(@as(u32, 1), x.fired(.t6));
        } else try testing.expectEqual(ir.EndKind.branch, x.body().end.kind);
        try x.check(&.{ &.{ .{ .bool_ = false }, .{ .int = 1 }, .{ .int = 2 } }, &.{ .{ .bool_ = true }, .{ .int = 1 }, .{ .int = 2 } } }, &.{ .{ .int = 1 }, .{ .int = 2 } });
    }
}

test "T4: a join with no nodes is substituted into its jumps, so the arms return, and the knockout stops it" {
    for ([_]?ExitRule{ null, .t4 }) |off| {
        var x: ExitCase = .{};
        x.start(off);
        defer x.f.deinit();
        const i64_ty = try x.f.types.intTy(.i64);
        const union_ty = try x.f.types.tagUnionTy(&.{ .{ .name = "A", .payload = &.{} }, .{ .name = "B", .payload = &.{} }, .{ .name = "C", .payload = &.{} } });
        x.row = try x.f.b.beginRow(&.{ union_ty, i64_ty, i64_ty, i64_ty }, i64_ty);
        const p = Ref.rowParam;
        // match u { A => a, B => b, C => return z } then return what the match gave.
        const join = try x.f.b.reserveJoin(&.{i64_ty});
        const arm_a = try x.f.b.openTagArm(p(0), try x.f.types.name("A"));
        try x.f.b.close(.{ .jump = .{ .join = join, .args = &.{p(1)} } });
        const arm_b = try x.f.b.openTagArm(p(0), try x.f.types.name("B"));
        try x.f.b.close(.{ .jump = .{ .join = join, .args = &.{p(2)} } });
        const arm_c = try x.f.b.openTagArm(p(0), try x.f.types.name("C"));
        try x.f.b.close(.{ .return_ = p(3) });
        const sw = try x.f.b.exitingSwitch(p(0), &.{ arm_a, arm_b, arm_c }, &.{join}, &.{});
        try x.f.b.continueIn(sw, join);
        try x.f.b.endRow(.{ .return_ = Ref.regionParam(join, 0) });
        if (off == null) {
            try testing.expectEqual(@as(u32, 1), x.fired(.t4));
            try testing.expectEqual(@as(u32, 1), x.fired(.t3));
            const v = x.valueSwitch(x.body().end).?;
            try testing.expectEqual(@as(usize, 3), v.regions.len);
        } else try testing.expectEqual(ir.EndKind.branch, x.body().end.kind);
        var cases: [3][4]@import("eval.zig").Value = undefined;
        const tag_names = [_][]const u8{ "A", "B", "C" };
        for (&cases, tag_names) |*c, text| c.* = .{ .{ .tag = .{ .name = try x.f.types.name(text), .payload = &.{} } }, .{ .int = 1 }, .{ .int = 2 }, .{ .int = 3 } };
        try x.check(&.{ &cases[0], &cases[1], &cases[2] }, &.{ .{ .int = 1 }, .{ .int = 2 }, .{ .int = 3 } });
    }
}

test "T2: a join one path jumps to is inlined at the jump, and the knockout stops it" {
    for ([_]?ExitRule{ null, .t2 }) |off| {
        var x: ExitCase = .{};
        x.start(off);
        defer x.f.deinit();
        const bool_ty = try x.f.types.boolTy();
        const i64_ty = try x.f.types.intTy(.i64);
        x.row = try x.f.b.beginRow(&.{ bool_ty, i64_ty, i64_ty }, i64_ty);
        const p = Ref.rowParam;
        // if c { y = a } else { return b }; return y * y
        const join = try x.f.b.reserveJoin(&.{i64_ty});
        const arm0 = try x.f.b.openArm(p(0), 0);
        try x.f.b.close(.{ .return_ = p(2) });
        const arm1 = try x.f.b.openArm(p(0), 1);
        try x.f.b.close(.{ .jump = .{ .join = join, .args = &.{p(1)} } });
        const sw = try x.f.b.exitingSwitch(p(0), &.{ arm0, arm1 }, &.{join}, &.{});
        try x.f.b.continueIn(sw, join);
        const y = Ref.regionParam(join, 0);
        try x.f.b.endRow(.{ .return_ = try x.f.b.call(.i64, .times, &.{ y, y }) });
        if (off == null) {
            try testing.expectEqual(@as(u32, 1), x.fired(.t2));
            try testing.expect(x.valueSwitch(x.body().end) != null);
        } else try testing.expectEqual(ir.EndKind.branch, x.body().end.kind);
        try x.check(&.{ &.{ .{ .bool_ = false }, .{ .int = 3 }, .{ .int = 5 } }, &.{ .{ .bool_ = true }, .{ .int = 3 }, .{ .int = 5 } } }, &.{ .{ .int = 5 }, .{ .int = 9 } });
    }
}

test "a row value after an exiting switch leaves from its join, so the arms end in terminators" {
    var x: ExitCase = .{};
    x.start(null);
    defer x.f.deinit();
    const bool_ty = try x.f.types.boolTy();
    const i64_ty = try x.f.types.intTy(.i64);
    x.row = try x.f.b.beginRow(&.{ bool_ty, i64_ty, i64_ty }, i64_ty);
    const p = Ref.rowParam;
    // if c { return b }; a * a, with the row's value given as a value.
    const join = try x.f.b.reserveJoin(&.{});
    const arm0 = try x.f.b.openArm(p(0), 0);
    try x.f.b.close(.{ .jump = .{ .join = join, .args = &.{} } });
    const arm1 = try x.f.b.openArm(p(0), 1);
    try x.f.b.close(.{ .return_ = p(2) });
    const sw = try x.f.b.exitingSwitch(p(0), &.{ arm0, arm1 }, &.{join}, &.{});
    try x.f.b.continueIn(sw, join);
    try x.f.b.endRow(.{ .value = &.{try x.f.b.call(.i64, .times, &.{ p(1), p(1) })} });
    try verifyOk(&x.f);
    try testing.expectEqual(ir.EndKind.value, x.body().end.kind);
    try x.check(&.{ &.{ .{ .bool_ = false }, .{ .int = 3 }, .{ .int = 5 } }, &.{ .{ .bool_ = true }, .{ .int = 3 }, .{ .int = 5 } } }, &.{ .{ .int = 9 }, .{ .int = 5 } });
}

test "T5: a switch every arm of which jumps to its join is a value switch the join's code follows, and the knockout stops it" {
    for ([_]?ExitRule{ null, .t5 }) |off| {
        var x: ExitCase = .{};
        x.start(off);
        defer x.f.deinit();
        const bool_ty = try x.f.types.boolTy();
        const i64_ty = try x.f.types.intTy(.i64);
        x.row = try x.f.b.beginRow(&.{ bool_ty, i64_ty, i64_ty }, i64_ty);
        const p = Ref.rowParam;
        // y = if c { a } else { b }, written with jumps; return y * y
        const join = try x.f.b.reserveJoin(&.{i64_ty});
        const arm0 = try x.f.b.openArm(p(0), 0);
        try x.f.b.close(.{ .jump = .{ .join = join, .args = &.{p(2)} } });
        const arm1 = try x.f.b.openArm(p(0), 1);
        try x.f.b.close(.{ .jump = .{ .join = join, .args = &.{p(1)} } });
        const sw = try x.f.b.exitingSwitch(p(0), &.{ arm0, arm1 }, &.{join}, &.{});
        try x.f.b.continueIn(sw, join);
        const y = Ref.regionParam(join, 0);
        try x.f.b.endRow(.{ .return_ = try x.f.b.call(.i64, .times, &.{ y, y }) });
        if (off == null) {
            try testing.expectEqual(@as(u32, 1), x.fired(.t5));
            const end = x.body().end;
            try testing.expectEqual(ir.EndKind.value, end.kind);
            const product = x.f.store.node(x.f.store.refSlice(end.refs)[0].nodeId());
            try testing.expectEqual(Op.prim, product.op);
            const factor = x.f.store.refSlice(product.args)[0];
            try testing.expectEqual(Op.switch_, x.f.store.node(factor.nodeId()).op);
        } else try testing.expectEqual(ir.EndKind.branch, x.body().end.kind);
        try x.check(&.{ &.{ .{ .bool_ = false }, .{ .int = 3 }, .{ .int = 5 } }, &.{ .{ .bool_ = true }, .{ .int = 3 }, .{ .int = 5 } } }, &.{ .{ .int = 25 }, .{ .int = 9 } });
    }
}

test "T2 and T3: if c { continue(a) }; continue(b) is Continue(Switch c) whichever arm exits, as the written else is" {
    // Sums, over i in 0..n, i where i < k and 1 otherwise.
    const Shape = enum { joined_true, joined_false, written_else };
    const eval = @import("eval.zig");
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    var outs: [3][4]eval.Value = undefined;
    for (std.enums.values(Shape), &outs) |shape, *out| {
        var x: ExitCase = .{};
        x.start(null);
        defer x.f.deinit();
        // N13x would take the `plus` both arms continue with out of the
        // switch; this test reads what T2 and T3 give.
        x.f.b.hooks.algorithms_off.insert(.hoist_op);
        const i64_ty = try x.f.types.intTy(.i64);
        x.row = try x.f.b.beginRow(&.{ i64_ty, i64_ty }, i64_ty);
        const zero = try x.f.b.litInt(i64_ty, 0);
        const lb = try x.f.b.openRegion(.loop_body, &.{ i64_ty, i64_ty });
        const i = Ref.regionParam(lb, 0);
        const acc = Ref.regionParam(lb, 1);
        const lt = try x.f.b.call(.i64, .is_lt, &.{ i, Ref.rowParam(1) });
        // The test either way round: c is i < k, or its negation i >= k.
        const c = if (shape == .joined_false) try x.f.b.call(.i64, .is_gte, &.{ i, Ref.rowParam(1) }) else lt;
        const exit_key: u32 = if (shape == .joined_false) 0 else 1;
        var arms: [2]RegionId = undefined;
        const join = if (shape == .written_else) RegionId.none else try x.f.b.reserveJoin(&.{});
        for (&arms, 0..) |*a, key| {
            a.* = try x.f.b.openArm(c, @intCast(key));
            if (key == exit_key) {
                try x.f.b.close(.{ .continue_ = &.{try x.f.b.call(.i64, .plus, &.{ acc, i })} });
            } else if (shape == .written_else) {
                try x.f.b.close(.{ .continue_ = &.{try x.f.b.call(.i64, .plus, &.{ acc, try x.f.b.litInt(i64_ty, 1) })} });
            } else try x.f.b.close(.{ .jump = .{ .join = join, .args = &.{} } });
        }
        if (shape == .written_else) {
            const sw = try x.f.b.exitingSwitch(c, &arms, &.{}, &.{});
            try x.f.b.close(.{ .branch = sw });
        } else {
            const sw = try x.f.b.exitingSwitch(c, &arms, &.{join}, &.{});
            try x.f.b.continueIn(sw, join);
            try x.f.b.close(.{ .continue_ = &.{try x.f.b.call(.i64, .plus, &.{ acc, try x.f.b.litInt(i64_ty, 1) })} });
            try testing.expectEqual(@as(u32, 1), x.fired(.t2));
        }
        try testing.expectEqual(@as(u32, 1), x.fired(.t3));
        const end = x.f.store.region(lb).end;
        try testing.expectEqual(ir.EndKind.continue_, end.kind);
        try testing.expect(x.valueSwitch(end) != null);
        const loop = try x.f.b.loopOf(.for_range, &.{ zero, Ref.rowParam(0), zero }, lb, &.{i64_ty});
        try x.f.b.endRow(.{ .value = &.{loop} });
        try verifyOk(&x.f);
        var e = try eval.Evaluator.init(arena.allocator(), &x.f.store, &x.f.types, .strict);
        for (out, [_]i256{ 0, 2, 5, 9 }) |*o, k| o.* = try e.run(x.row, &.{ .{ .int = 6 }, .{ .int = k } });
    }
    for (outs[1..]) |o| for (o, outs[0]) |a, b| try testing.expect(a.eql(b));
    try testing.expect(outs[0][1].eql(.{ .int = 0 + 1 + 4 }));
}

test "a row built while another is suspended is callable from it, and the suspended row's facts come back" {
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    const bool_ty = try f.types.boolTy();
    const i64_ty = try f.types.intTy(.i64);
    const outer = try f.b.beginRow(&.{ bool_ty, i64_ty }, i64_ty);
    const arm0 = try f.b.openArm(Ref.rowParam(0), 0);
    try f.b.close(.{ .value = &.{Ref.rowParam(1)} });
    const arm1 = try f.b.openArm(Ref.rowParam(0), 1);
    const s = f.b.suspendRow();
    const inner = try f.b.beginRow(&.{i64_ty}, i64_ty);
    try testing.expectEqual(@as(?u32, null), try f.b.knownKey(Ref.rowParam(0)));
    try f.b.endRow(.{ .value = &.{try f.b.call(.i64, .times, &.{ Ref.rowParam(0), Ref.rowParam(0) })} });
    f.b.resumeRow(s);
    try testing.expectEqual(@as(?u32, 1), try f.b.knownKey(Ref.rowParam(0)));
    const sq = try f.b.callRow(inner, &.{Ref.rowParam(1)});
    try f.b.close(.{ .value = &.{sq} });
    const sw = try f.b.switchOn(Ref.rowParam(0), &.{ arm0, arm1 }, &.{}, &.{i64_ty}, &.{});
    try f.b.endRow(.{ .value = &.{sw} });
    try testing.expectEqual(outer, f.b.row);
    try verifyOk(&f);
    const eval = @import("eval.zig");
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    var e = try eval.Evaluator.init(arena.allocator(), &f.store, &f.types, .strict);
    try testing.expect((try e.run(outer, &.{ .{ .bool_ = true }, .{ .int = 7 } })).eql(.{ .int = 49 }));
    try testing.expect((try e.run(outer, &.{ .{ .bool_ = false }, .{ .int = 7 } })).eql(.{ .int = 7 }));
}

test "N8c: a closure of a row that only calls another with its parameters is a closure of that one, and rules off keep it" {
    for ([_]bool{ false, true }) |off| {
        var f: Fixture = undefined;
        f.init();
        defer f.deinit();
        f.b.hooks.rules_off = off;
        const i64_ty = try f.types.intTy(.i64);
        const fn_ty = try f.types.funcTy(&.{ i64_ty, i64_ty }, i64_ty);
        const g = try f.b.beginRow(&.{ i64_ty, i64_ty }, i64_ty);
        try f.b.endRow(.{ .value = &.{try f.b.call(.i64, .minus, &.{ Ref.rowParam(0), Ref.rowParam(1) })} });
        // |a, b| g(a, b)
        const eta = try f.b.beginRow(&.{ i64_ty, i64_ty }, i64_ty);
        try f.b.endRow(.{ .value = &.{try f.b.callRow(g, &.{ Ref.rowParam(0), Ref.rowParam(1) })} });
        // |a, b| g(b, a) calls g with its parameters out of order.
        const swapped = try f.b.beginRow(&.{ i64_ty, i64_ty }, i64_ty);
        try f.b.endRow(.{ .value = &.{try f.b.callRow(g, &.{ Ref.rowParam(1), Ref.rowParam(0) })} });
        _ = try f.b.beginRow(&.{}, fn_ty);
        const c = try f.b.closure(eta, &.{}, fn_ty);
        const d = try f.b.closure(swapped, &.{}, fn_ty);
        try f.b.endRow(.{ .value = &.{c} });
        const want = if (off) eta else g;
        try testing.expectEqual(want.index(), f.store.node(c.nodeId()).payload);
        try testing.expectEqual(swapped.index(), f.store.node(d.nodeId()).payload);
        try verifyOk(&f);
    }
}

test "N18b: a field of an input slot is a slot, and one projection written twice is one slot" {
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    const i64_ty = try f.types.intTy(.i64);
    const bool_ty = try f.types.boolTy();
    const rec_ty = try f.types.recordTy(&.{ .{ .name = "x", .ty = i64_ty }, .{ .name = "y", .ty = bool_ty } });
    _ = try f.b.beginRow(&.{}, i64_ty);
    const whole = try f.b.input(rec_ty, 0);
    const x = try f.b.field(whole, 0);
    const x_again = try f.b.field(try f.b.input(rec_ty, 0), 0);
    try testing.expectEqual(Ref.Kind.input, x.kind);
    try testing.expectEqual(x, x_again);
    try testing.expect(x != whole);
    // The whole record and its field `x`: no node reads either.
    try testing.expectEqual(@as(usize, 2), f.store.slots.items.len);
    try testing.expectEqual(i64_ty, f.store.slots.items[x.slotId().index()].ty);
    try f.b.endRow(.{ .value = &.{x} });
}

// N15d test helpers: a root row of `n` `Bool` parameters, and the
// operands of a chain.
fn parityRow(f: *Fixture, params: []const TyId, off: bool) Allocator.Error!void {
    if (off) f.b.hooks.algorithms_off.insert(.parity_chain);
    const row = try f.b.beginRow(params, try f.types.boolTy());
    f.store.rows.items[row.index()].fixed_params = true;
}

fn chainArgs(f: *Fixture, r: Ref) []const Ref {
    const n = f.store.node(r.nodeId());
    std.debug.assert(n.op == .prim and parity.isChainPrim(n.payload)); // the callers pass a chain
    return f.store.refSlice(n.args);
}

fn isEq(f: *Fixture, a: Ref, b: Ref) Allocator.Error!Ref {
    return f.b.call(.bool_, .is_eq, &.{ a, b });
}

fn notOf(f: *Fixture, a: Ref) Allocator.Error!Ref {
    return f.b.call(.bool_, .not, &.{a});
}

test "N15d flatten: nested Bool.is_eq is one chain whatever its grouping, and the knockout keeps the grouping" {
    for ([_]bool{ false, true }) |off| {
        var f: Fixture = undefined;
        f.init();
        defer f.deinit();
        const bool_ty = try f.types.boolTy();
        try parityRow(&f, &.{ bool_ty, bool_ty, bool_ty }, off);
        const p = Ref.rowParam;
        const left = try isEq(&f, try isEq(&f, p(0), p(1)), p(2));
        const right = try isEq(&f, p(0), try isEq(&f, p(1), p(2)));
        if (off) {
            try testing.expect(left != right);
        } else {
            try testing.expectEqual(left, right);
            try testing.expectEqualSlices(Ref, &.{ p(0), p(1), p(2) }, chainArgs(&f, left));
        }
        try f.b.endRow(.{ .value = &.{left} });
        try verifyOk(&f);
    }
}

test "N15d literals: True drops, False drops with a negation, and the knockout leaves both" {
    for ([_]bool{ false, true }) |off| {
        var f: Fixture = undefined;
        f.init();
        defer f.deinit();
        const bool_ty = try f.types.boolTy();
        try parityRow(&f, &.{ bool_ty, bool_ty }, off);
        const p = Ref.rowParam;
        const t = try f.b.litBool(true);
        const fl = try f.b.litBool(false);
        const with_true = try isEq(&f, p(0), t);
        const with_false = try isEq(&f, fl, p(0));
        if (off) {
            try testing.expect(with_true != p(0));
            try testing.expect(with_false != try notOf(&f, p(0)));
        } else {
            try testing.expectEqual(p(0), with_true);
            try testing.expectEqual(try notOf(&f, p(0)), with_false);
            // Every operand a literal: the parity.
            try testing.expectEqual(fl, try isEq(&f, t, fl));
        }
        try f.b.endRow(.{ .value = &.{with_false} });
    }
}

test "N15d decided operands: an operand a dominating arm decided is its literal, and the knockout keeps it" {
    for ([_]bool{ false, true }) |off| {
        var f: Fixture = undefined;
        f.init();
        defer f.deinit();
        const bool_ty = try f.types.boolTy();
        try parityRow(&f, &.{ bool_ty, bool_ty }, off);
        const p = Ref.rowParam;
        // if p0 { p0 == p1 } else { p0 == p1 }: p1 in the True arm, !p1 in the False arm.
        const a0 = try f.b.openArm(p(0), 0);
        const in0 = try isEq(&f, p(0), p(1));
        try f.b.close(.{ .value = &.{in0} });
        const a1 = try f.b.openArm(p(0), 1);
        const in1 = try isEq(&f, p(0), p(1));
        try f.b.close(.{ .value = &.{in1} });
        if (off) {
            try testing.expectEqual(Op.prim, f.store.node(in0.nodeId()).op);
            try testing.expectEqual(Op.prim, f.store.node(in1.nodeId()).op);
        } else {
            try testing.expectEqual(p(1), in1);
            try testing.expectEqualSlices(Ref, &.{p(1)}, f.store.refSlice(f.store.node(in0.nodeId()).args));
        }
        const sw = try f.b.switchOn(p(0), &.{ a0, a1 }, &.{}, &.{bool_ty}, &.{});
        try f.b.endRow(.{ .value = &.{sw} });
    }
}

test "N15d polarity: a negated operand and an operand N13s flips leave one Bool.not over the chain, and the knockout keeps them" {
    for ([_]bool{ false, true }) |off| {
        var f: Fixture = undefined;
        f.init();
        defer f.deinit();
        const bool_ty = try f.types.boolTy();
        const i64_ty = try f.types.intTy(.i64);
        try parityRow(&f, &.{ bool_ty, bool_ty, i64_ty, i64_ty }, off);
        const p = Ref.rowParam;
        // a == !b, !a == b and !(a == b) are one value.
        const forms = [_]Ref{
            try isEq(&f, p(0), try notOf(&f, p(1))),
            try isEq(&f, try notOf(&f, p(0)), p(1)),
            try notOf(&f, try isEq(&f, p(0), p(1))),
        };
        // (x <= y) == a holds is_lt(y, x), the polarity N13s keeps.
        const lte = try isEq(&f, try f.b.call(.i64, .is_lte, &.{ p(2), p(3) }), p(0));
        const lt = try notOf(&f, try isEq(&f, try f.b.call(.i64, .is_lt, &.{ p(3), p(2) }), p(0)));
        if (off) {
            try testing.expect(forms[0] != forms[1] and forms[1] != forms[2]);
            try testing.expect(lte != lt);
        } else {
            try testing.expectEqual(forms[0], forms[1]);
            try testing.expectEqual(forms[1], forms[2]);
            try testing.expectEqual(lte, lt);
            const inner = f.store.refSlice(f.store.node(forms[0].nodeId()).args)[0];
            try testing.expectEqualSlices(Ref, &.{ p(0), p(1) }, chainArgs(&f, inner));
        }
        try f.b.endRow(.{ .value = &.{forms[0]} });
    }
}

test "N15d order: root parameters in parameter order, other rows' parameters as written, and the knockout keeps the written order" {
    for ([_]bool{ false, true }) |off| {
        var f: Fixture = undefined;
        f.init();
        defer f.deinit();
        const bool_ty = try f.types.boolTy();
        try parityRow(&f, &.{ bool_ty, bool_ty, bool_ty }, off);
        const p = Ref.rowParam;
        const chain = try isEq(&f, p(2), try isEq(&f, p(0), p(1)));
        if (off) {
            try testing.expectEqualSlices(Ref, &.{ p(2), f.store.refSlice(f.store.node(chain.nodeId()).args)[1] }, chainArgs(&f, chain));
        } else {
            try testing.expectEqualSlices(Ref, &.{ p(0), p(1), p(2) }, chainArgs(&f, chain));
            // Two orders of non-parameter operands meet.
            const x = try f.b.andOf(p(0), &.{try andOperand(&f, p(0), p(1))});
            const y = try f.b.orOf(p(1), &.{try orOperand(&f, p(1), p(2))});
            try testing.expectEqual(try isEq(&f, x, y), try isEq(&f, y, x));
        }
        try f.b.endRow(.{ .value = &.{chain} });
        // Parameters of a row other than the root tie and keep their order.
        _ = try f.b.beginRow(&.{ bool_ty, bool_ty }, bool_ty);
        const other = try isEq(&f, p(1), p(0));
        try testing.expectEqualSlices(Ref, &.{ p(1), p(0) }, chainArgs(&f, other));
        try f.b.endRow(.{ .value = &.{other} });
    }
}

fn andOperand(f: *Fixture, first: Ref, v: Ref) Allocator.Error!RegionId {
    const r = try f.b.openOperand(&.{first}, .and_);
    try f.b.close(.{ .value = &.{v} });
    return r;
}

fn orOperand(f: *Fixture, first: Ref, v: Ref) Allocator.Error!RegionId {
    const r = try f.b.openOperand(&.{first}, .or_);
    try f.b.close(.{ .value = &.{v} });
    return r;
}

test "N15d cancel: two equal speculatable operands cancel, two that can crash stay side by side, and the knockout keeps both" {
    for ([_]bool{ false, true }) |off| {
        var f: Fixture = undefined;
        f.init();
        defer f.deinit();
        const bool_ty = try f.types.boolTy();
        const i64_ty = try f.types.intTy(.i64);
        try parityRow(&f, &.{ bool_ty, bool_ty, i64_ty }, off);
        const p = Ref.rowParam;
        // x0 == !(x1 == x0) is !x1 (group 73 of the design).
        const cancelled = try isEq(&f, p(0), try notOf(&f, try isEq(&f, p(1), p(0))));
        // A checked `plus` can overflow, so its cone is not speculatable.
        const risky = try f.b.call(.i64, .is_eq, &.{ try f.b.call(.i64, .plus, &.{ p(2), try f.b.litInt(i64_ty, 1) }), try f.b.litInt(i64_ty, 0) });
        const kept = try isEq(&f, risky, try isEq(&f, p(0), risky));
        if (off) {
            try testing.expect(cancelled != try notOf(&f, p(1)));
        } else {
            try testing.expectEqual(try notOf(&f, p(1)), cancelled);
            const ops = chainArgs(&f, kept);
            try testing.expectEqual(@as(usize, 3), ops.len);
            try testing.expectEqual(p(0), ops[0]);
            try testing.expectEqual(risky, ops[1]);
            try testing.expectEqual(risky, ops[2]);
        }
        try f.b.endRow(.{ .value = &.{kept} });
        try verifyOk(&f);
    }
}

test "N15d: the chain is a leaf for N13t, and N15d on a canonical chain changes nothing" {
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    const bool_ty = try f.types.boolTy();
    try parityRow(&f, &.{ bool_ty, bool_ty, bool_ty }, false);
    const p = Ref.rowParam;
    const chain = try f.b.call(.bool_, .is_eq, &.{ p(0), p(1), p(2) });
    try testing.expectEqualSlices(Ref, &.{ p(0), p(1), p(2) }, chainArgs(&f, chain));
    const fired = f.b.hooks.algorithms_fired.get(.parity_chain);
    try testing.expectEqual(chain, try f.b.call(.bool_, .is_eq, &.{ p(0), p(1), p(2) }));
    try testing.expectEqual(fired, f.b.hooks.algorithms_fired.get(.parity_chain));
    const neg = try notOf(&f, chain);
    try testing.expectEqual(Op.prim, f.store.node(neg.nodeId()).op);
    try testing.expectEqual(chain, f.store.refSlice(f.store.node(neg.nodeId()).args)[0]);
    try f.b.endRow(.{ .value = &.{neg} });
}

test "N13s tie-break: a switch whose arms are all Bool literals flips when its first arm is True, so a chain holds one of the two" {
    for ([_]bool{ false, true }) |off| {
        var f: Fixture = undefined;
        f.init();
        defer f.deinit();
        const bool_ty = try f.types.boolTy();
        const i64_ty = try f.types.intTy(.i64);
        const union_ty = try f.types.tagUnionTy(&.{ .{ .name = "A", .payload = &.{i64_ty} }, .{ .name = "B", .payload = &.{} } });
        try parityRow(&f, &.{ union_ty, bool_ty }, off);
        const p = Ref.rowParam;
        const tf = try abSwitchOf(&f, p(0), try f.b.litBool(true), try f.b.litBool(false), bool_ty);
        const ft = try abSwitchOf(&f, p(0), try f.b.litBool(false), try f.b.litBool(true), bool_ty);
        try testing.expect(polarity.flips(&f.store, &f.types, tf));
        try testing.expect(!polarity.flips(&f.store, &f.types, ft));
        const left = try isEq(&f, tf, p(1));
        const right = try notOf(&f, try isEq(&f, ft, p(1)));
        if (off) try testing.expect(left != right) else try testing.expectEqual(left, right);
        try f.b.endRow(.{ .value = &.{left} });
    }
}

test "N13s tie-break: a chain operand with literal and other leaves takes the polarity whose first leaf that is not a literal is plain" {
    for ([_]bool{ false, true }) |off| {
        var f: Fixture = undefined;
        f.init();
        defer f.deinit();
        const bool_ty = try f.types.boolTy();
        const i64_ty = try f.types.intTy(.i64);
        const union_ty = try f.types.tagUnionTy(&.{ .{ .name = "A", .payload = &.{i64_ty} }, .{ .name = "B", .payload = &.{} } });
        try parityRow(&f, &.{ union_ty, bool_ty, bool_ty }, off);
        const p = Ref.rowParam;
        // S = match u { A => True, B => z } and S' = match u { A => False, B => !z }.
        const s = try abSwitchOf(&f, p(0), try f.b.litBool(true), p(1), bool_ty);
        const s_neg = try abSwitchOf(&f, p(0), try f.b.litBool(false), try notOf(&f, p(1)), bool_ty);
        // A literal leaf counts as neither kind, so S' has one negated leaf
        // and no plain one.
        try testing.expect(!polarity.flips(&f.store, &f.types, s));
        try testing.expect(polarity.flips(&f.store, &f.types, s_neg));
        // c == S' is !(c == S).
        const left = try isEq(&f, p(2), s_neg);
        const right = try notOf(&f, try isEq(&f, p(2), s));
        if (off) {
            try testing.expect(left != right);
        } else {
            try testing.expectEqual(left, right);
            const inner = f.store.refSlice(f.store.node(left.nodeId()).args)[0];
            try testing.expectEqualSlices(Ref, &.{ p(2), s }, chainArgs(&f, inner));
        }
        try f.b.endRow(.{ .value = &.{left} });
        try verifyOk(&f);
    }
}

// A random `Bool` term of depth at most `depth` over the parameters `u`, a
// `[A(I64), B]`, `b0`, `b1` and the integers `in0_arm`, `in1_arm`: a parameter, a
// literal, a comparison, a negation, an `And` or `Or`, or a tag or `Bool`
// switch. Each construct is built through the builder, so the term is in
// negation normal form.
fn randomBool(f: *Fixture, rng: std.Random, depth: u32) Allocator.Error!Ref {
    const p = Ref.rowParam;
    const bool_ty = try f.types.boolTy();
    const choice = rng.uintLessThan(u8, if (depth == 0) 4 else 8);
    switch (choice) {
        0 => return p(1 + rng.uintLessThan(u30, 2)),
        1 => return f.b.litBool(rng.boolean()),
        2 => {
            const swap = rng.boolean();
            const args = [_]Ref{ p(if (swap) 4 else 3), p(if (swap) 3 else 4) };
            return f.b.call(.i64, if (rng.boolean()) .is_lt else .is_lte, &args);
        },
        3 => return notOf(f, p(1 + rng.uintLessThan(u30, 2))),
        4 => return notOf(f, try randomBool(f, rng, depth - 1)),
        5 => {
            const op: Op = if (rng.boolean()) .and_ else .or_;
            const first = try randomBool(f, rng, depth - 1);
            const r = try f.b.openOperand(&.{first}, op);
            try f.b.close(.{ .value = &.{try randomBool(f, rng, depth - 1)} });
            return if (op == .and_) f.b.andOf(first, &.{r}) else f.b.orOf(first, &.{r});
        },
        6 => {
            const names = [_]NameId{ try f.types.name("A"), try f.types.name("B") };
            var arms: [2]RegionId = undefined;
            for (&arms, names) |*arm, name| {
                arm.* = try f.b.openTagArm(p(0), name);
                try f.b.close(.{ .value = &.{try randomBool(f, rng, depth - 1)} });
            }
            return f.b.tagSwitchOn(p(0), &names, &arms, &.{}, &.{bool_ty});
        },
        else => {
            const c = try randomBool(f, rng, depth - 1);
            if (f.b.boolLit(c) != null) return c;
            var arms: [2]RegionId = undefined;
            for (&arms, 0..) |*arm, key| {
                arm.* = try f.b.openArm(c, @intCast(key));
                try f.b.close(.{ .value = &.{try randomBool(f, rng, depth - 1)} });
            }
            return f.b.switchOn(c, &arms, &.{}, &.{bool_ty}, &.{});
        },
    }
}

test "N13s is total: of a Bool term that is not a literal and its negation, exactly one flips (fixed-seed fuzz over composed terms)" {
    var prng = std.Random.DefaultPrng.init(0x13a5);
    const rng = prng.random();
    var checked: usize = 0;
    for (0..400) |_| {
        var f: Fixture = undefined;
        f.init();
        defer f.deinit();
        const bool_ty = try f.types.boolTy();
        const i64_ty = try f.types.intTy(.i64);
        const union_ty = try f.types.tagUnionTy(&.{ .{ .name = "A", .payload = &.{i64_ty} }, .{ .name = "B", .payload = &.{} } });
        try parityRow(&f, &.{ union_ty, bool_ty, bool_ty, i64_ty, i64_ty }, false);
        const t = try randomBool(&f, rng, 3);
        if (f.b.boolLit(t) == null) {
            const neg = try f.b.negationOf(t);
            // A raw parameter in an operand or arm does not take the fact of
            // its region, but its negation is built through the builder and
            // does. A negation that folds to a literal shows a decided term,
            // whose normal form is a literal.
            if (f.b.boolLit(neg) != null) {
                try f.b.endRow(.{ .value = &.{t} });
                continue;
            }
            const a = polarity.flips(&f.store, &f.types, t);
            const b = polarity.flips(&f.store, &f.types, neg);
            if (a == b) {
                std.debug.print("term and its negation both {s}\n", .{if (a) "flip" else "keep"});
                return error.TestUnexpectedResult;
            }
            checked += 1;
        }
        try f.b.endRow(.{ .value = &.{t} });
    }
    // Most terms are not literals.
    try testing.expect(checked > 200);
}

// x = a <= b or c <= d or e < f, built at the root over the parameters
// 0 to 5: two is_lte leaves and one is_lt, so N13s flips it.
fn r1Operand(f: *Fixture) Allocator.Error!Ref {
    const p = Ref.rowParam;
    const first = try f.b.call(.i64, .is_lte, &.{ p(0), p(1) });
    const r1 = try f.b.openOperand(&.{first}, .or_);
    try f.b.close(.{ .value = &.{try f.b.call(.i64, .is_lte, &.{ p(2), p(3) })} });
    const r2 = try f.b.openOperand(&.{first}, .or_);
    try f.b.close(.{ .value = &.{try f.b.call(.i64, .is_lt, &.{ p(4), p(5) })} });
    return f.b.orOf(first, &.{ r1, r2 });
}

test "N15d flips a chain operand again when its negation folded under the region's facts, so the chain holds no operand N15d would flip (R1)" {
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    const bool_ty = try f.types.boolTy();
    const i64_ty = try f.types.intTy(.i64);
    try parityRow(&f, &.{ i64_ty, i64_ty, i64_ty, i64_ty, i64_ty, i64_ty, bool_ty }, false);
    const p = Ref.rowParam;
    const x = try r1Operand(&f);
    try testing.expect(polarity.flips(&f.store, &f.types, x));
    // if b < a { d < c and x == z } else { z }: the negation of x built in
    // the operand folds b < a and d < c, which leaves f <= e. That flips
    // again, to e < f.
    const t0 = try f.b.call(.i64, .is_lt, &.{ p(1), p(0) });
    const o0 = try f.b.openArm(t0, 0);
    try f.b.close(.{ .value = &.{p(6)} });
    const o1 = try f.b.openArm(t0, 1);
    const t1 = try f.b.call(.i64, .is_lt, &.{ p(3), p(2) });
    const r = try f.b.openOperand(&.{t1}, .and_);
    const chain = try isEq(&f, x, p(6));
    try testing.expectEqualSlices(Ref, &.{ p(6), try f.b.call(.i64, .is_lt, &.{ p(4), p(5) }) }, chainArgs(&f, chain));
    try f.b.close(.{ .value = &.{chain} });
    try f.b.close(.{ .value = &.{try f.b.andOf(t1, &.{r})} });
    const outer = try f.b.switchOn(t0, &.{ o0, o1 }, &.{}, &.{bool_ty}, &.{});
    try f.b.endRow(.{ .value = &.{outer} });
    try verifyOk(&f);
    var live = try @import("live.zig").ofStore(testing.allocator, &f.store);
    defer live.deinit(testing.allocator);
    var calls = scalar.Cache.init(testing.allocator, &f.store, &f.types, live);
    defer calls.deinit();
    const m = try measure.ofRow(testing.allocator, &f.store, &f.types, live, &calls, RowId.of(0), false, .full);
    try testing.expectEqual(@as(u64, 0), m.get(.negated_parity_operands));
}

test "N13d through N13t: a test fact decides the flipped comparison, the dual connective and the negated Bool switch of its ref, and the knockout stops it" {
    for ([_]bool{ false, true }) |off| {
        var f: Fixture = undefined;
        f.init();
        defer f.deinit();
        if (off) f.b.hooks.algorithms_off.insert(.fact_polarity);
        const bool_ty = try f.types.boolTy();
        const i64_ty = try f.types.intTy(.i64);
        _ = try f.b.beginRow(&.{ i64_ty, i64_ty, bool_ty, bool_ty, bool_ty }, bool_ty);
        const p = Ref.rowParam;
        // if b < a { a <= b or z } else { a <= b and z }: in each arm the
        // fact on b < a decides a <= b, so both arms are z.
        const t = try f.b.call(.i64, .is_lt, &.{ p(1), p(0) });
        const lte = try f.b.call(.i64, .is_lte, &.{ p(0), p(1) });
        var arms: [2]RegionId = undefined;
        var values: [2]Ref = undefined;
        for (&arms, &values, [_]Op{ .and_, .or_ }, 0..) |*arm, *v, op, key| {
            arm.* = try f.b.openArm(t, @intCast(key));
            const r = try f.b.openOperand(&.{lte}, op);
            try f.b.close(.{ .value = &.{p(4)} });
            v.* = if (op == .and_) try f.b.andOf(lte, &.{r}) else try f.b.orOf(lte, &.{r});
            try f.b.close(.{ .value = &.{v.*} });
        }
        for (values) |v| if (off)
            try testing.expect(f.store.node(v.nodeId()).op != .prim)
        else
            try testing.expectEqual(p(4), v);
        _ = try f.b.switchOn(t, &arms, &.{}, &.{bool_ty}, &.{});
        // if p and q { !p or !q } else { z }: the fact on p and q decides
        // its dual, so the arm ends in False.
        const first = p(2);
        const ro = try f.b.openOperand(&.{first}, .and_);
        try f.b.close(.{ .value = &.{p(3)} });
        const both = try f.b.andOf(first, &.{ro});
        const arm1 = try f.b.openArm(both, 1);
        const not_p = try notOf(&f, p(2));
        const rd = try f.b.openOperand(&.{not_p}, .or_);
        try f.b.close(.{ .value = &.{try notOf(&f, p(3))} });
        const dual = try f.b.orOf(not_p, &.{rd});
        try f.b.close(.{ .value = &.{dual} });
        const end = f.b.armValue(arm1).?;
        if (off) try testing.expectEqual(dual, end) else try testing.expectEqual(@as(?bool, false), f.b.boolLit(end));
        const arm0 = try f.b.openArm(both, 0);
        try f.b.close(.{ .value = &.{p(4)} });
        _ = try f.b.switchOn(both, &.{ arm0, arm1 }, &.{}, &.{bool_ty}, &.{});
        // A Bool switch fact decides the switch with every arm negated.
        const sw = try switchOf(&f, p(2), try f.b.call(.i64, .is_lt, &.{ p(0), p(1) }), p(3), bool_ty);
        const arm_sw = try f.b.openArm(sw, 0);
        const neg = try switchOf(&f, p(2), try f.b.call(.i64, .is_lte, &.{ p(1), p(0) }), try notOf(&f, p(3)), bool_ty);
        try testing.expectEqual(Op.switch_, f.store.node(neg.nodeId()).op);
        try f.b.close(.{ .value = &.{neg} });
        const end_sw = f.b.armValue(arm_sw).?;
        if (off) try testing.expectEqual(neg, end_sw) else try testing.expectEqual(@as(?bool, true), f.b.boolLit(end_sw));
        const arm_sw1 = try f.b.openArm(sw, 1);
        try f.b.close(.{ .value = &.{p(4)} });
        _ = try f.b.switchOn(sw, &.{ arm_sw, arm_sw1 }, &.{}, &.{bool_ty}, &.{});
        try f.b.endRow(.{ .value = &.{p(4)} });
    }
}

// `if s { <inner> } else { z }` for `levels` random tests `s`, each in a
// random arm, with `t == z` innermost. Checks that the chain holds no
// operand that flips; counts the chains N15d changed.
fn chainUnder(f: *Fixture, rng: std.Random, t: Ref, levels: u32, changed: *usize) (Allocator.Error || error{TestUnexpectedResult})!Ref {
    const z = Ref.rowParam(5);
    if (levels > 0) {
        const s = try randomBool(f, rng, 2);
        if (f.b.boolLit(s) == null) {
            const key = rng.uintLessThan(u32, 2);
            var arms: [2]RegionId = undefined;
            for (&arms, 0..) |*arm, k| {
                arm.* = try f.b.openArm(s, @intCast(k));
                const v = if (k == key) try chainUnder(f, rng, t, levels - 1, changed) else z;
                try f.b.close(.{ .value = &.{v} });
            }
            return f.b.switchOn(s, &arms, &.{}, &.{try f.types.boolTy()}, &.{});
        }
    }
    const before = f.b.hooks.algorithms_fired.get(.parity_chain);
    const chain = try isEq(f, t, z);
    if (f.b.hooks.algorithms_fired.get(.parity_chain) > before) changed.* += 1;
    var x = chain;
    if (parity.isNot(&f.store, x)) x = f.store.refSlice(f.store.node(x.nodeId()).args)[0];
    const ops: []const Ref = if (parity.isChain(&f.store, x)) chainArgs(f, x) else &.{x};
    for (ops) |o| if (f.b.boolLit(o) == null and parity.operandFlips(&f.store, &f.types, o)) {
        std.debug.print("a chain operand flips\n", .{});
        return error.TestUnexpectedResult;
    };
    return chain;
}

test "N15d flips an operand until it does not flip, at most twice: under random tests, a chain over a term from the root holds no operand that flips (fixed-seed fuzz over composed terms)" {
    var prng = std.Random.DefaultPrng.init(0x16a3);
    const rng = prng.random();
    var changed: usize = 0;
    for (0..400) |_| {
        var f: Fixture = undefined;
        f.init();
        defer f.deinit();
        const bool_ty = try f.types.boolTy();
        const i64_ty = try f.types.intTy(.i64);
        const union_ty = try f.types.tagUnionTy(&.{ .{ .name = "A", .payload = &.{i64_ty} }, .{ .name = "B", .payload = &.{} } });
        try parityRow(&f, &.{ union_ty, bool_ty, bool_ty, i64_ty, i64_ty, bool_ty }, false);
        const t = try randomBool(&f, rng, 3);
        const out = try chainUnder(&f, rng, t, 1 + rng.uintLessThan(u32, 2), &changed);
        try f.b.endRow(.{ .value = &.{out} });
    }
    try testing.expect(changed > 100);
}

// One composed term (`randomBool`, under a chain with `p5` half of the
// time) through the driver with the table row `knocked` off, or with every
// row on where it is null. True when a round did not lower the measure.
fn knockoutCase(rng: std.Random, knocked: ?usize) (Allocator.Error || error{TestUnexpectedResult})!bool {
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    if (knocked) |k| f.b.hooks.knocked_out[k] = true;
    const bool_ty = try f.types.boolTy();
    const i64_ty = try f.types.intTy(.i64);
    const union_ty = try f.types.tagUnionTy(&.{ .{ .name = "A", .payload = &.{i64_ty} }, .{ .name = "B", .payload = &.{} } });
    const row = try f.b.beginRow(&.{ union_ty, bool_ty, bool_ty, i64_ty, i64_ty, bool_ty }, bool_ty);
    const t = try randomBool(&f, rng, 3);
    const out = if (rng.boolean()) try isEq(&f, t, Ref.rowParam(5)) else t;
    try f.b.endRow(.{ .value = &.{out} });
    _ = @import("driver.zig").run(testing.allocator, &f.b, row, &.{}) catch |err| switch (err) {
        error.MeasureDidNotFall => return true,
        error.OutOfMemory => return error.OutOfMemory,
        error.RoundBoundExceeded, error.InvariantBroken, error.UnresolvedApply => return error.TestUnexpectedResult,
    };
    return false;
}

test "knockout fuzz: with one random first-order row off, composed terms lower the measure in every round (fixed seed)" {
    var prng = std.Random.DefaultPrng.init(0x19a7);
    const rng = prng.random();
    var rows: std.ArrayList(usize) = .empty;
    defer rows.deinit(testing.allocator);
    for (table.rules, 0..) |r, i| if (r.tier == .first_order) try rows.append(testing.allocator, i);
    var broken: usize = 0;
    for (0..2000) |case| {
        const k = rows.items[rng.uintLessThan(usize, rows.items.len)];
        const seed = rng.int(u64);
        var case_rng = std.Random.DefaultPrng.init(seed);
        if (!try knockoutCase(case_rng.random(), k)) continue;
        broken += 1;
        // The same term with every row on.
        var full_rng = std.Random.DefaultPrng.init(seed);
        const gap = try knockoutCase(full_rng.random(), null);
        std.debug.print("case {d}: row {d} {s} off: {s}\n", .{ case, k, table.rules[k].step, if (gap) "compiler measure gap" else "knockout dependency" });
    }
    try testing.expectEqual(@as(usize, 0), broken);
}

test "N13y: a Bool switch whose arms are a value and its negation is a parity chain, in both arm orders, and the knockout keeps the switch" {
    for ([_]bool{ false, true }) |off| {
        var f: Fixture = undefined;
        f.init();
        defer f.deinit();
        if (off) f.b.hooks.algorithms_off.insert(.parity_switch);
        const bool_ty = try f.types.boolTy();
        const i64_ty = try f.types.intTy(.i64);
        const row = try f.b.beginRow(&.{ bool_ty, i64_ty, i64_ty }, bool_ty);
        f.store.rows.items[row.index()].fixed_params = true;
        const p = Ref.rowParam;
        const y = try f.b.call(.i64, .is_lt, &.{ p(1), p(2) });
        // if c { y } else { !y }, with !y as N13t gives it.
        const same = try switchOf(&f, p(0), try f.b.call(.i64, .is_lte, &.{ p(2), p(1) }), y, bool_ty);
        // if c { !y } else { y }.
        const swapped = try switchOf(&f, p(0), y, try f.b.call(.i64, .is_lte, &.{ p(2), p(1) }), bool_ty);
        if (off) {
            try testing.expectEqual(Op.switch_, f.store.node(same.nodeId()).op);
            try testing.expectEqual(Op.switch_, f.store.node(swapped.nodeId()).op);
        } else {
            try testing.expectEqualSlices(Ref, &.{ p(0), y }, chainArgs(&f, same));
            try testing.expectEqual(try notOf(&f, same), swapped);
        }
        // An arm that is not the negation of the other stays a switch.
        const other = try switchOf(&f, p(0), y, try f.b.call(.i64, .is_lt, &.{ p(2), p(1) }), bool_ty);
        try testing.expectEqual(Op.switch_, f.store.node(other.nodeId()).op);
        try f.b.endRow(.{ .value = &.{same} });
        try verifyOk(&f);
    }
}

test "N13y's N13n mirror: a literal switch with one key whose arms are a value and its negation is the chain of the key test, and the knockout keeps the switch" {
    for ([_]bool{ false, true }) |off| {
        var f: Fixture = undefined;
        f.init();
        defer f.deinit();
        if (off) f.b.hooks.algorithms_off.insert(.parity_switch);
        const bool_ty = try f.types.boolTy();
        const i64_ty = try f.types.intTy(.i64);
        const row = try f.b.beginRow(&.{ i64_ty, bool_ty }, bool_ty);
        f.store.rows.items[row.index()].fixed_params = true;
        const p = Ref.rowParam;
        const k = try f.b.litInt(i64_ty, 3);
        const key = [_]u32{f.store.node(k.nodeId()).payload};
        // match x { 3 => !y, _ => y }: the keyed arm is the True arm.
        var arms: [2]RegionId = undefined;
        for (&arms, [_]Ref{ try notOf(&f, p(1)), p(1) }, 0..) |*arm, v, i| {
            arm.* = try f.b.openLitArm(p(0), &key, @intCast(i));
            try f.b.close(.{ .value = &.{v} });
        }
        const sw = try f.b.switchOn(p(0), &arms, &.{}, &.{bool_ty}, &key);
        if (off) {
            try testing.expectEqual(Op.switch_, f.store.node(sw.nodeId()).op);
        } else {
            // !((x == 3) == y)
            const t = try f.b.call(.i64, .is_eq, &.{ p(0), k });
            try testing.expectEqual(try notOf(&f, try isEq(&f, t, p(1))), sw);
        }
        try f.b.endRow(.{ .value = &.{sw} });
        try verifyOk(&f);
    }
}

test "the key-test reading of the N13n mirrors inverts N13n: a Bool switch on x == k reads back as itself" {
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    const i64_ty = try f.types.intTy(.i64);
    _ = try f.b.beginRow(&.{ i64_ty, i64_ty, i64_ty }, i64_ty);
    const p = Ref.rowParam;
    const k = try f.b.litInt(i64_ty, 3);
    const t = try f.b.call(.i64, .is_eq, &.{ p(0), k });
    // if x == 3 { a } else { b }: N13n makes it a literal switch on x.
    const sw = try switchOf(&f, t, p(2), p(1), i64_ty);
    const n = f.store.node(sw.nodeId());
    try testing.expectEqual(@as(usize, 1), n.aux.len);
    const kt = f.b.keyTestOf(.{ .op = n.op, .payload = n.payload, .args = f.store.refSlice(n.args), .tys = f.store.tySlice(n.tys), .regions = f.store.regionSlice(n.regions), .aux = f.store.wordSlice(n.aux) }).?;
    try testing.expectEqual(p(2), f.b.armValue(kt.arms[0]).?);
    try testing.expectEqual(p(1), f.b.armValue(kt.arms[1]).?);
    try testing.expectEqual(t, try f.b.keyTestValue(kt));
    try f.b.endRow(.{ .value = &.{sw} });
}

test "N15d measure: negated_parity_operands and unsorted_parity count a chain the knockout leaves, and the chain constructor brings both to 0" {
    for ([_]bool{ false, true }) |off| {
        var f: Fixture = undefined;
        f.init();
        defer f.deinit();
        const bool_ty = try f.types.boolTy();
        try parityRow(&f, &.{ bool_ty, bool_ty, bool_ty }, off);
        const p = Ref.rowParam;
        const v = try isEq(&f, p(2), try isEq(&f, try notOf(&f, p(1)), p(0)));
        try f.b.endRow(.{ .value = &.{v} });
        var live = try @import("live.zig").ofStore(testing.allocator, &f.store);
        defer live.deinit(testing.allocator);
        var calls = scalar.Cache.init(testing.allocator, &f.store, &f.types, live);
        defer calls.deinit();
        const m = try measure.ofRow(testing.allocator, &f.store, &f.types, live, &calls, RowId.of(0), false, .full);
        // Off: is_eq(p2, is_eq(!p1, p0)). The inner chain has a negated
        // operand, and p0 after it; the outer chain is in order.
        try testing.expectEqual(@as(u64, if (off) 1 else 0), m.get(.negated_parity_operands));
        try testing.expectEqual(@as(u64, if (off) 1 else 0), m.get(.unsorted_parity));
    }
}
// `!x or !y or M`, where `M` is an output of a
// switch with two outputs, over `c`, `x`, `y`, `d`. N13t cannot enter `M`,
// so a negation of it is one `Bool.not` leaf.
fn orOfMultiOutput(f: *Fixture) Allocator.Error!Ref {
    const p = Ref.rowParam;
    const bool_ty = try f.types.boolTy();
    var arms: [2]RegionId = undefined;
    for (&arms, [_][2]Ref{ .{ p(1), p(2) }, .{ p(2), p(1) } }, 0..) |*arm, vs, key| {
        arm.* = try f.b.openArm(p(0), @intCast(key));
        try f.b.close(.{ .value = &vs });
    }
    const m = try f.b.switchOn(p(0), &arms, &.{}, &.{ bool_ty, bool_ty }, &.{});
    const first = try notOf(f, p(1));
    const r1 = try f.b.openOperand(&.{first}, .or_);
    try f.b.close(.{ .value = &.{try notOf(f, p(2))} });
    const r2 = try f.b.openOperand(&.{first}, .or_);
    try f.b.close(.{ .value = &.{Ref.node(m.nodeId(), 1)} });
    const t = try f.b.orOf(first, &.{ r1, r2 });
    // `t == d`: N15d flips the operand `t` to `x and y and !M`.
    return isEq(f, t, p(3));
}

test "negated_connectives: a flip that negates an output of a switch with two outputs lowers the measure, against the N15d knockout" {
    var m: [2]measure.Measure = undefined;
    for ([_]bool{ false, true }, &m) |off, *out| {
        var f: Fixture = undefined;
        f.init();
        defer f.deinit();
        const bool_ty = try f.types.boolTy();
        try parityRow(&f, &.{ bool_ty, bool_ty, bool_ty, bool_ty }, off);
        const v = try orOfMultiOutput(&f);
        try f.b.endRow(.{ .value = &.{v} });
        var live = try @import("live.zig").ofStore(testing.allocator, &f.store);
        defer live.deinit(testing.allocator);
        var calls = scalar.Cache.init(testing.allocator, &f.store, &f.types, live);
        defer calls.deinit();
        out.* = try measure.ofRow(testing.allocator, &f.store, &f.types, live, &calls, RowId.of(0), false, .full);
    }
    // `Bool.not(M)` is a leaf: N13t cannot enter a switch with two outputs.
    try testing.expectEqual(@as(u64, 0), m[0].get(.negated_connectives));
    try testing.expectEqual(@as(u64, 1), m[1].get(.negated_parity_operands));
    try testing.expectEqual(std.math.Order.lt, m[0].order(m[1]));
}
