//! Placement (N5, normal-form 3.5): the region the rebuild builds each node
//! of a row in, and the nodes it merges.
//!
//! | Step | Stage | Node | Region |
//! |---|---|---|---|
//! | late (N5d) | every simplify round | every node | the latest: the innermost region that encloses every use, at no deeper loop depth than the region the node stood in |
//! | every arm (N5c) | every simplify round | a node every arm of a switch computes from values outside it, and one that owns regions reading nothing from the arms that end alike | one node in the switch's region |
//! | hoist (N5b) | the number stage | a speculatable node | among the regions from its latest up to its earliest, the innermost with the fewest enclosing loops and lambdas |
//! | literal copies | the number stage, before the hoist | a literal | one copy per region that reads it and that no other such region encloses, so a literal keeps no place of a reader a round removed; the hoist and N5c then place each copy |
//!
//! A node's uses and the region it stands in are read from the row as it is,
//! never from where the source wrote it, so a binding written before a
//! branch and read in one arm, and the same binding written in that arm, are
//! placed alike. Sinking a node into a branch evaluates it in fewer cases,
//! which C2 allows for any node; hoisting one out of a loop evaluates it
//! where the body might not, so only a speculatable node is hoisted.
//!
//! A region-owning node moves with its regions, so where a region sits is
//! where its owner is placed: the regions form a new tree, and every region
//! below the one a node stood in is found by walking that tree.
//!
//! What a node reads decides nothing else. Only these hold a row's order:
//!
//! | Fixed | Why |
//! |---|---|
//! | a loop that can end the row in `Return` stays in its region, and two of them in one region keep their order | the first to return decides the row's value |
//! | a switch output nothing reads is dropped from every arm (N6) | an unread output is dead work |

const std = @import("std");
const collections = @import("collections");
const ir = @import("ir.zig");
const live_mod = @import("live.zig");
const digest = @import("digest.zig");
const equal = @import("equal.zig");

const Allocator = std.mem.Allocator;
const Ref = ir.Ref;
const NodeId = ir.NodeId;
const RegionId = ir.RegionId;
const RowId = ir.RowId;

/// Which stage the plan is for.
pub const Stage = enum {
    /// A simplify round: late placement and the every-arm merge.
    simplify,
    /// The number stage: late placement, then hoisting.
    number,
};

/// Where one node of the row is built, and what it reads as.
pub const Info = struct {
    /// The region the node is built in. A region is named by its id in the
    /// row as it is; where it sits follows its owner.
    place: RegionId,
    /// The node this one merges into (N5c), or itself.
    alias: NodeId,
    /// For a value switch: per output, whether anything reads it (N6).
    read: []bool = &.{},
    /// Whether N5c placed the node in a switch's region for every arm.
    merged: bool = false,
    /// For a literal the number stage builds in several regions: one copy
    /// per region, none enclosing another (`splitLiterals`). Empty where the
    /// node is built once, in `place`.
    copies: []RegionId = &.{},
};

/// How the plan orders nodes that nothing orders: by id, or, for the test of
/// order independence (plan 5.7, L6), at random.
pub const Ties = union(enum) {
    lowest,
    shuffled: std.Random,
};

/// Where a use of a node is: in a node that reads it, or in a region's end.
pub const Site = union(enum) { node: NodeId, region: RegionId };

/// The placement of one row.
pub const Plan = struct {
    arena_impl: std.heap.ArenaAllocator,
    store: *const ir.Store,
    row: RowId,
    ties: Ties = .lowest,
    /// Per node the row reaches.
    info: collections.DenseMapUnmanaged(NodeId, Info) = .empty,
    /// Per region the row reaches: the nodes built in it, in the order the
    /// rebuild builds them. Every node a region-owning node reads from the
    /// region is built before it, and every node that owns no region is built
    /// as soon as what it reads is, so a node of the region comes before any
    /// identical node inside a region nested in it, which then merges into it
    /// (N5a, in dominator pre-order).
    members: collections.DenseMapUnmanaged(RegionId, std.ArrayList(NodeId)) = .empty,
    /// Per node the row reaches: where it is used.
    uses: collections.DenseMapUnmanaged(NodeId, std.ArrayList(Site)) = .empty,
    /// The regions the row reaches, in the order the walk met them.
    regions: std.ArrayList(RegionId) = .empty,
    /// The nodes the row reaches, each after what it depends on.
    order: std.ArrayList(NodeId) = .empty,

    pub fn deinit(self: *Plan) void {
        self.arena_impl.deinit();
    }

    fn arena(self: *Plan) Allocator {
        return self.arena_impl.allocator();
    }

    /// Where node `n` is built, after merges: the node the rebuild builds for it.
    pub fn aliasOf(self: *const Plan, n: NodeId) NodeId {
        return self.info.get(n).?.alias;
    }

    /// Whether output `k` of node `n` is read. Only a value switch drops outputs.
    pub fn outputRead(self: *const Plan, n: NodeId, k: u32) bool {
        const read = self.info.get(n).?.read;
        return read.len == 0 or read[k];
    }

    /// The nodes built in region `r`, in build order.
    pub fn membersOf(self: *const Plan, r: RegionId) []const NodeId {
        const list = self.members.get(r) orelse return &.{};
        return list.items;
    }

    /// The region of the copy of node `n` that a read in region `at` reads:
    /// `n`'s place, or for a literal built in several regions, the one of
    /// them that encloses `at`.
    pub fn copyFor(self: *const Plan, n: NodeId, at: RegionId) RegionId {
        const info = self.info.get(n).?;
        if (info.copies.len == 0) return info.place;
        var up = at;
        while (up != RegionId.none) : (up = self.parentOf(up)) {
            if (std.mem.findScalar(RegionId, info.copies, up) != null) return up;
        }
        invariant("a read of a literal is under none of its copies");
    }

    /// The region a region sits in once its owner is placed; `none` for the row body.
    pub fn parentOf(self: *const Plan, r: RegionId) RegionId {
        const owner = self.store.region(r).owner;
        if (owner == NodeId.none) return RegionId.none;
        return self.info.get(owner).?.place;
    }
};

/// Whether the plan moves, merges and drops nothing: every node stays in its
/// region, none merges into another, and every switch output is read. After
/// the simplify stage this holds for every row (plan 5.2): no node is out of
/// its latest region, no node is computed by every arm of a switch, and no
/// switch output goes unread.
pub fn settled(p: *const Plan) bool {
    var it = p.info.constIterator();
    while (it.next()) |e| {
        const n = e.key_ptr.*;
        if (e.value_ptr.alias != n) return false;
        if (e.value_ptr.place != p.store.nodes.items(.region)[n.index()]) return false;
        if (e.value_ptr.copies.len != 0) return false;
        for (e.value_ptr.read) |r| if (!r) return false;
    }
    return true;
}

/// Whether the plan evaluates no node that is not speculatable in a case
/// where the row as it is does not (C2): every such node is placed in its
/// region or in a region below it, or N5c placed it for every arm.
pub fn noSpeculation(p: *const Plan) bool {
    var it = p.info.constIterator();
    while (it.next()) |e| {
        const n = e.key_ptr.*;
        if (e.value_ptr.merged) continue;
        // A checked op N13u proved fits is speculatable inside the region
        // of its facts and no further out (normal-form 1.1).
        if (p.store.fitFloor(n)) |floor| {
            if (!within(p, e.value_ptr.place, floor)) return false;
            continue;
        }
        if (p.store.nodes.items(.flags)[n.index()].speculatable or e.value_ptr.merged) continue;
        const home = p.store.nodes.items(.region)[n.index()];
        var at = e.value_ptr.place;
        while (at != home) : (at = p.parentOf(at)) {
            if (at == RegionId.none) return false;
        }
    }
    return true;
}

/// Place the nodes of `row`. `returns` indexes the store's regions.
pub fn plan(gpa: Allocator, store: *const ir.Store, returns: *live_mod.Returns, row: RowId, stage: Stage) Allocator.Error!Plan {
    return planWith(gpa, store, returns, row, stage, .lowest);
}

/// `plan`, with ties broken by `ties`.
pub fn planWith(gpa: Allocator, store: *const ir.Store, returns: *live_mod.Returns, row: RowId, stage: Stage, ties: Ties) Allocator.Error!Plan {
    var p: Plan = .{ .arena_impl = std.heap.ArenaAllocator.init(gpa), .store = store, .row = row, .ties = ties };
    errdefer p.deinit();
    var reach: Reach = .{ .p = &p, .returns = returns };
    try reach.run();
    try buildOrder(&p, returns);
    try late(&p, returns);
    if (stage == .number) try splitLiterals(&p, returns);
    try fillMembers(&p);
    switch (stage) {
        .simplify => _ = try everyArm(&p, returns),
        // A node hoisted into the arms of a switch merges with the nodes
        // every arm computes, as in the simplify phase (normal-form 3.5),
        // and a merged node is hoisted again from the switch's region.
        .number => {
            try hoist(&p, returns);
            while (try everyArm(&p, returns)) try hoist(&p, returns);
        },
    }
    try regionOrder(&p, returns);
    return p;
}

// The nodes and regions the row reaches from its body's end, and every use:
// a value switch is reached output by output, so an output nothing reads
// reaches nothing (N6), and a loop that can return is reached wherever its
// region is (`live.zig`).
const Reach = struct {
    p: *Plan,
    returns: *live_mod.Returns,
    tasks: std.ArrayList(Task) = .empty,

    const Task = union(enum) {
        ref: struct { ref: Ref, site: Site },
        region: RegionId,
    };

    fn run(self: *Reach) Allocator.Error!void {
        const a = self.p.arena();
        const store = self.p.store;
        var live_regions: collections.DenseMapUnmanaged(RegionId, void) = .empty;
        try self.tasks.append(a, .{ .region = store.row(self.p.row).body });
        var cursor: usize = 0;
        while (true) {
            while (self.tasks.pop()) |t| switch (t) {
                .region => |r| {
                    if ((try live_regions.getOrPut(a, r)).found_existing) continue;
                    try self.p.regions.append(a, r);
                    const end = store.region(r).end;
                    for (store.refSlice(end.refs)) |ref| try self.tasks.append(a, .{ .ref = .{ .ref = ref, .site = .{ .region = r } } });
                    if (end.kind == .branch) try self.tasks.append(a, .{ .ref = .{ .ref = Ref.of(NodeId.of(end.target)), .site = .{ .region = r } } });
                },
                .ref => |u| try self.use(u.ref, u.site, &live_regions),
            };
            // A loop that can return is live wherever its region is.
            var more = false;
            while (cursor < self.p.regions.items.len) : (cursor += 1) {
                for (self.returns.members[self.p.regions.items[cursor].index()]) |m| {
                    if (self.p.info.contains(m) or !self.returns.exits(store, m)) continue;
                    try self.first(m);
                    more = true;
                }
            }
            if (!more) break;
        }
    }

    fn use(self: *Reach, ref: Ref, site: Site, live_regions: *collections.DenseMapUnmanaged(RegionId, void)) Allocator.Error!void {
        if (ref.kind != .node) return;
        const a = self.p.arena();
        const store = self.p.store;
        const n = ref.nodeId();
        const gop = try self.p.uses.getOrPut(a, n);
        if (!gop.found_existing) gop.value_ptr.* = .empty;
        try gop.value_ptr.append(a, site);
        if (!self.p.info.contains(n)) try self.first(n);
        const info = self.p.info.getPtr(n).?;
        if (info.read.len == 0 or info.read[ref.output]) return;
        // A value switch's output read for the first time: each arm's value for it.
        info.read[ref.output] = true;
        const nd = store.node(n);
        for (store.regionSlice(nd.regions)[0..nd.payload]) |arm| {
            if (!(try live_regions.getOrPut(a, arm)).found_existing) try self.p.regions.append(a, arm);
            const value = store.refSlice(store.region(arm).end.refs)[ref.output];
            try self.tasks.append(a, .{ .ref = .{ .ref = value, .site = .{ .region = arm } } });
        }
    }

    fn first(self: *Reach, n: NodeId) Allocator.Error!void {
        const a = self.p.arena();
        const store = self.p.store;
        const nd = store.node(n);
        const value_switch = nd.op == .switch_ and nd.tys.len > 0;
        try self.p.info.put(a, n, .{
            .place = nd.region,
            .alias = n,
            .read = if (value_switch) blk: {
                const read = try a.alloc(bool, nd.tys.len);
                @memset(read, false);
                break :blk read;
            } else &.{},
        });
        for (store.refSlice(nd.args)) |arg| try self.tasks.append(a, .{ .ref = .{ .ref = arg, .site = .{ .node = n } } });
        if (!value_switch) for (store.regionSlice(nd.regions)) |r| try self.tasks.append(a, .{ .region = r });
    }
};

// Whether node `n` is a loop that can return, which stays where it is.
fn pinned(p: *const Plan, returns: *live_mod.Returns, n: NodeId) bool {
    return returns.exits(p.store, n);
}

// The region a use is in: a reading node's place, or the region whose end reads.
fn siteRegion(p: *const Plan, s: Site) RegionId {
    return switch (s) {
        .node => |m| p.info.get(p.aliasOf(m)).?.place,
        .region => |r| r,
    };
}

// `p.order`: every node after what it reads, and after every node read from
// inside a region it owns that stands outside it, as the row is now. Placing
// a node reads where each such node is placed. Two loops that can return in
// one region keep their order.
fn buildOrder(p: *Plan, returns: *live_mod.Returns) Allocator.Error!void {
    const a = p.arena();
    const store = p.store;
    var deps: collections.DenseMapUnmanaged(NodeId, std.ArrayList(NodeId)) = .empty;
    const addDep = struct {
        fn f(al: Allocator, d: *collections.DenseMapUnmanaged(NodeId, std.ArrayList(NodeId)), after: NodeId, before: NodeId) Allocator.Error!void {
            const gop = try d.getOrPut(al, after);
            if (!gop.found_existing) gop.value_ptr.* = .empty;
            try gop.value_ptr.append(al, before);
        }
    }.f;
    var uses = p.uses.iterator();
    while (uses.next()) |e| {
        const f = e.key_ptr.*;
        const home = store.nodes.items(.region)[f.index()];
        for (e.value_ptr.items) |s| {
            var at = switch (s) {
                .node => |m| blk: {
                    try addDep(a, &deps, m, f);
                    break :blk store.nodes.items(.region)[m.index()];
                },
                .region => |r| r,
            };
            // Every owner between the use and `f`'s region reads `f` from outside.
            while (at != home) {
                const owner = store.region(at).owner;
                if (owner == NodeId.none) break;
                try addDep(a, &deps, owner, f);
                at = store.nodes.items(.region)[owner.index()];
            }
        }
    }
    for (p.regions.items) |r| {
        var prev: ?NodeId = null;
        for (returns.members[r.index()]) |m| {
            if (!p.info.contains(m) or !pinned(p, returns, m)) continue;
            if (prev) |q| try addDep(a, &deps, m, q);
            prev = m;
        }
    }
    // Depth first, in id order, so the order is the same on every run.
    var ids: std.ArrayList(NodeId) = .empty;
    var keys = p.info.keyIterator();
    while (keys.next()) |k| try ids.append(a, k.*);
    switch (p.ties) {
        .lowest => std.mem.sort(NodeId, ids.items, {}, idLess),
        .shuffled => |random| random.shuffle(NodeId, ids.items),
    }
    var state: collections.DenseMapUnmanaged(NodeId, bool) = .empty;
    const Frame = struct { n: NodeId, next: usize };
    var stack: std.ArrayList(Frame) = .empty;
    for (ids.items) |start| {
        if (state.contains(start)) continue;
        try state.put(a, start, false);
        try stack.append(a, .{ .n = start, .next = 0 });
        while (stack.items.len > 0) {
            const top = &stack.items[stack.items.len - 1];
            const list = if (deps.get(top.n)) |l| l.items else &.{};
            if (top.next < list.len) {
                const d = list[top.next];
                top.next += 1;
                if (state.contains(d)) continue;
                try state.put(a, d, false);
                try stack.append(a, .{ .n = d, .next = 0 });
                continue;
            }
            try p.order.append(a, top.n);
            _ = stack.pop();
        }
    }
}

fn idLess(_: void, x: NodeId, y: NodeId) bool {
    return x.index() < y.index();
}

// The number of loop bodies and lambda bodies that enclose region `r`, `r`
// included. Moving a node never changes it: late placement stays at the
// depth, and a hoisted owner's regions are found through the new tree.
fn loopDepth(p: *const Plan, r: RegionId) u32 {
    var depth: u32 = 0;
    var at = r;
    while (at != RegionId.none) : (at = p.parentOf(at)) {
        switch (p.store.region(at).kind) {
            .loop_body, .lambda_body => depth += 1,
            .row_body, .arm, .join, .operand => {},
        }
    }
    return depth;
}

// N5d: users first, each node in the innermost region that encloses its
// uses, at no deeper loop depth than the region it stands in.
fn late(p: *Plan, returns: *live_mod.Returns) Allocator.Error!void {
    const a = p.arena();
    var path: std.ArrayList(RegionId) = .empty;
    var i = p.order.items.len;
    while (i > 0) {
        i -= 1;
        const n = p.order.items[i];
        const home = p.store.nodes.items(.region)[n.index()];
        if (pinned(p, returns, n)) continue;
        const sites = (p.uses.get(n) orelse invariant("a node the row reaches has no use")).items;
        // The path from the first use up to the node's region, then each
        // other use's first region on it.
        path.clearRetainingCapacity();
        var at = siteRegion(p, sites[0]);
        while (true) : (at = p.parentOf(at)) {
            if (at == RegionId.none) invariant("a use is not inside the region of the node it reads");
            try path.append(a, at);
            if (at == home) break;
        }
        var best: usize = 0;
        for (sites[1..]) |s| {
            var up = siteRegion(p, s);
            while (true) : (up = p.parentOf(up)) {
                if (up == RegionId.none) invariant("a use is not inside the region of the node it reads");
                if (std.mem.findScalar(RegionId, path.items, up)) |k| {
                    best = @max(best, k);
                    break;
                }
            }
        }
        var place = path.items[best];
        const limit = loopDepth(p, home);
        while (loopDepth(p, place) > limit) place = p.parentOf(place);
        p.info.getPtr(n).?.place = place;
    }
}

fn fillMembers(p: *Plan) Allocator.Error!void {
    const a = p.arena();
    var lists = p.members.valueIterator();
    while (lists.next()) |l| l.clearRetainingCapacity();
    for (p.order.items) |n| {
        const info = p.info.get(n).?;
        if (info.alias != n) continue;
        const places: []const RegionId = if (info.copies.len != 0) info.copies else &.{info.place};
        for (places) |r| {
            const gop = try p.members.getOrPut(a, r);
            if (!gop.found_existing) gop.value_ptr.* = .empty;
            try gop.value_ptr.append(a, n);
        }
    }
}

// The number stage's literal copies (normal-form 3.5). Hash-consing merged
// a literal into one node wherever one region enclosed another when it was
// built, and a round may since have removed the reader that made one node
// of them. So every literal of one value is one node here, built once in
// each region that reads it and that no other such region encloses. The
// hoist moves each copy as it moves any speculatable node, and N5c merges
// the copies that every arm of a switch holds, as it merges any node every
// arm computes. Where a literal is placed then reads only its readers that
// remain, whatever the source wrote and whatever the walk merged.
fn splitLiterals(p: *Plan, returns: *live_mod.Returns) Allocator.Error!void {
    const a = p.arena();
    const store = p.store;
    // One node per literal value, which names its type too (`LitId`): the
    // first in `order`, so the choice is the same on every run.
    var reps: std.AutoHashMapUnmanaged(u32, NodeId) = .empty;
    var classes: collections.DenseMapUnmanaged(NodeId, std.ArrayList(RegionId)) = .empty;
    for (p.order.items) |n| {
        const nd = store.node(n);
        if (nd.op != .lit or pinned(p, returns, n)) continue;
        const gop = try reps.getOrPut(a, nd.payload);
        if (!gop.found_existing) gop.value_ptr.* = n;
        const rep = gop.value_ptr.*;
        p.info.getPtr(n).?.alias = rep;
        const cg = try classes.getOrPut(a, rep);
        if (!cg.found_existing) cg.value_ptr.* = .empty;
        for ((p.uses.get(n) orelse invariant("a node the row reaches has no use")).items) |s| {
            const r = siteRegion(p, s);
            if (std.mem.findScalar(RegionId, cg.value_ptr.items, r) == null) try cg.value_ptr.append(a, r);
        }
    }
    var it = classes.iterator();
    while (it.next()) |e| try setCopies(p, e.key_ptr.*, e.value_ptr.items);
}

// Place literal `n` in each of `regions` that no other of them encloses.
fn setCopies(p: *Plan, n: NodeId, regions: []const RegionId) Allocator.Error!void {
    const a = p.arena();
    var kept: std.ArrayList(RegionId) = .empty;
    for (regions, 0..) |r, i| {
        const enclosed = for (regions, 0..) |q, j| {
            if (j == i) continue;
            // Of two equal regions, the first is kept.
            if (q == r and j < i) break true;
            if (q != r and within(p, r, q)) break true;
        } else false;
        if (!enclosed) try kept.append(a, r);
    }
    const info = p.info.getPtr(n).?;
    info.place = kept.items[0];
    info.copies = if (kept.items.len > 1) kept.items else &.{};
}

// The structural key of a node for the every-arm merge: its op, payload,
// types, immediates, what its arguments read after merges, and the content
// digest of each region it owns. Null when an argument is built in one of
// `arms`.
fn armKey(p: *const Plan, a: Allocator, n: NodeId, arms: []const RegionId) Allocator.Error!?[]u32 {
    const store = p.store;
    const at = p.info.get(n).?.place;
    const nd = store.node(n);
    var key: std.ArrayList(u32) = .empty;
    try key.appendSlice(a, &.{ @backingInt(nd.op), nd.payload, nd.tys.len });
    for (store.tySlice(nd.tys)) |t| try key.append(a, t.index());
    try key.append(a, nd.aux.len);
    try key.appendSlice(a, store.wordSlice(nd.aux));
    for (store.refSlice(nd.args)) |arg| {
        var r = arg;
        if (r.kind == .node) {
            const target = p.aliasOf(r.nodeId());
            if (std.mem.findScalar(RegionId, arms, p.copyFor(target, at)) != null) return null;
            r = Ref.node(target, r.output);
        }
        const bits: u64 = @bitCast(r);
        try key.appendSlice(a, &.{ @truncate(bits), @truncate(bits >> 32) });
    }
    for (store.regionSlice(nd.regions)) |r| {
        const d = try digest.ofRegion(a, store, r);
        try key.appendSlice(a, &.{ @truncate(d), @truncate(d >> 32), @truncate(d >> 64), @truncate(d >> 96) });
    }
    return key.items;
}

// Whether a node that owns regions can merge out of `arms`: it delivers a
// value, so it does not end its arm, it is not a loop that can return, and
// its regions read nothing built in the arms.
fn ownerMerges(p: *const Plan, a: Allocator, returns: *live_mod.Returns, n: NodeId, arms: []const RegionId) Allocator.Error!bool {
    const nd = p.store.node(n);
    if (nd.op == .switch_ and nd.tys.len == 0) return false;
    if (pinned(p, returns, n)) return false;
    var reads: collections.DenseMapUnmanaged(RegionId, void) = .empty;
    try readRegions(p, a, n, &reads);
    var it = reads.keyIterator();
    while (it.next()) |r| {
        var at = r.*;
        while (at != RegionId.none) : (at = p.parentOf(at)) {
            if (std.mem.findScalar(RegionId, arms, at) != null) return false;
        }
    }
    return true;
}

// Whether owners `x` and `y` own regions that end alike over equal values,
// which confirms equal digests.
fn sameRegions(p: *const Plan, a: Allocator, x: NodeId, y: NodeId) Allocator.Error!bool {
    var cmp: equal.Comparison = .{ .gpa = a, .store = p.store };
    for (p.store.regionSlice(p.store.node(x).regions), p.store.regionSlice(p.store.node(y).regions)) |rx, ry| {
        if (!try cmp.regions(rx, ry)) return false;
    }
    return true;
}

// N5c: a node that every arm of a switch computes, from values outside the
// switch, is one node in the switch's region. A node that owns regions is
// one when its regions read nothing from the arms and end alike. Inner
// switches first, so a node merged out of an inner switch can merge again
// out of an outer one; each switch again until nothing merges, so a node
// over merged nodes merges too. Says whether a node merged.
fn everyArm(p: *Plan, returns: *live_mod.Returns) Allocator.Error!bool {
    var any = false;
    const a = p.arena();
    const store = p.store;
    var inner_first: std.ArrayList(NodeId) = .empty;
    var seen: collections.DenseMapUnmanaged(NodeId, void) = .empty;
    try hoistOrder(p, a, store.row(p.row).body, &inner_first, &seen);
    for (inner_first.items) |s| {
        const nd = store.node(s);
        if (nd.op != .switch_) continue;
        const arms = store.regionSlice(nd.regions)[0..nd.payload];
        const home = p.info.get(s).?.place;
        while (true) {
            var tables = try a.alloc(std.StringHashMapUnmanaged(NodeId), arms.len);
            for (tables, arms) |*t, arm| {
                t.* = .empty;
                for (p.membersOf(arm)) |m| {
                    if (store.node(m).op.ownsRegions() and !try ownerMerges(p, a, returns, m, arms)) continue;
                    const key = try armKey(p, a, m, arms) orelse continue;
                    const gop = try t.getOrPut(a, std.mem.sliceAsBytes(key));
                    if (!gop.found_existing) gop.value_ptr.* = m;
                }
            }
            var merged = false;
            var keys = tables[0].iterator();
            next_key: while (keys.next()) |e| {
                for (tables[1..]) |t| if (!t.contains(e.key_ptr.*)) continue :next_key;
                const kept = e.value_ptr.*;
                if (store.node(kept).op.ownsRegions()) for (tables[1..]) |t| {
                    if (!try sameRegions(p, a, kept, t.get(e.key_ptr.*).?)) continue :next_key;
                };
                for (tables[1..]) |t| retarget(p, t.get(e.key_ptr.*).?, kept);
                p.info.getPtr(kept).?.merged = true;
                // The copies of a literal in the arms are one copy here.
                const copies = p.info.get(kept).?.copies;
                if (copies.len != 0) {
                    var rest: std.ArrayList(RegionId) = .empty;
                    for (copies) |c| if (std.mem.findScalar(RegionId, arms, c) == null) try rest.append(a, c);
                    try rest.append(a, home);
                    try setCopies(p, kept, rest.items);
                } else p.info.getPtr(kept).?.place = home;
                merged = true;
            }
            if (!merged) break;
            any = true;
            try fillMembers(p);
        }
    }
    return any;
}

// Merge node `from` into `kept`, and every node already merged into `from`,
// so a node's alias is always the node the rebuild builds for it, never a node
// that merged away after it.
fn retarget(p: *Plan, from: NodeId, kept: NodeId) void {
    var it = p.info.valueIterator();
    while (it.next()) |info| {
        if (info.alias == from) info.alias = kept;
    }
}

// N5b: a speculatable node goes to the innermost region with the fewest
// enclosing loops and lambdas between its latest region and its earliest,
// the innermost region that encloses everything it reads. What it reads is
// placed first, and an owner's regions' nodes before the owner
// (`hoistOrder`), so an owner is hoisted with what its regions read from
// outside them already placed.
fn hoist(p: *Plan, returns: *live_mod.Returns) Allocator.Error!void {
    const a = p.arena();
    var order: std.ArrayList(NodeId) = .empty;
    var seen: collections.DenseMapUnmanaged(NodeId, void) = .empty;
    try hoistOrder(p, a, p.store.row(p.row).body, &order, &seen);
    var reads: collections.DenseMapUnmanaged(RegionId, void) = .empty;
    for (order.items) |n| {
        const nd = p.store.node(n);
        if (!nd.flags.speculatable or pinned(p, returns, n)) continue;
        // A proved op placed outside the region of its facts, by N5c, is
        // not speculatable where it stands.
        if (p.store.fitFloor(n)) |floor| if (!within(p, p.info.get(n).?.place, floor)) continue;
        // A literal reads nothing, so each of its copies is hoisted alone.
        const copies = p.info.get(n).?.copies;
        if (copies.len != 0) {
            const moved = try a.alloc(RegionId, copies.len);
            reads.clearRetainingCapacity();
            for (copies, moved) |c, *m| m.* = hoisted(p, c, &reads);
            try setCopies(p, n, moved);
            continue;
        }
        reads.clearRetainingCapacity();
        try readRegions(p, a, n, &reads);
        p.info.getPtr(n).?.place = hoisted(p, p.info.get(n).?.place, &reads);
    }
    try fillMembers(p);
}

// Among the regions from `latest` up to the innermost that `reads` holds or
// the row body, the innermost with the fewest enclosing loops and lambdas.
fn hoisted(p: *const Plan, latest: RegionId, reads: *const collections.DenseMapUnmanaged(RegionId, void)) RegionId {
    const body = p.store.row(p.row).body;
    var at = latest;
    var best = at;
    // Loop depth relative to the latest region.
    var depth: i32 = 0;
    var best_depth: i32 = 0;
    while (at != body and !reads.contains(at)) {
        switch (p.store.region(at).kind) {
            .loop_body, .lambda_body => depth -= 1,
            .row_body, .arm, .join, .operand => {},
        }
        at = p.parentOf(at);
        if (depth < best_depth) {
            best = at;
            best_depth = depth;
        }
    }
    return best;
}

fn hoistOrder(p: *const Plan, a: Allocator, r: RegionId, order: *std.ArrayList(NodeId), seen: *collections.DenseMapUnmanaged(NodeId, void)) Allocator.Error!void {
    for (p.membersOf(r)) |m| try hoistNode(p, a, m, order, seen);
    for (try endReads(p, a, r)) |ref| if (ref.kind == .node) try hoistNode(p, a, p.aliasOf(ref.nodeId()), order, seen);
}

fn hoistNode(p: *const Plan, a: Allocator, n: NodeId, order: *std.ArrayList(NodeId), seen: *collections.DenseMapUnmanaged(NodeId, void)) Allocator.Error!void {
    if ((try seen.getOrPut(a, n)).found_existing) return;
    const nd = p.store.node(n);
    for (p.store.refSlice(nd.args)) |arg| if (arg.kind == .node) try hoistNode(p, a, p.aliasOf(arg.nodeId()), order, seen);
    for (p.store.regionSlice(nd.regions)) |sub| try hoistOrder(p, a, sub, order, seen);
    try order.append(a, n);
}

/// The values region `r`'s end reads that the row reaches: an arm of a value
/// switch gives only the outputs something reads.
pub fn endReads(p: *const Plan, a: Allocator, r: RegionId) Allocator.Error![]const Ref {
    const reg = p.store.region(r);
    const refs = p.store.refSlice(reg.end.refs);
    if (reg.owner == NodeId.none or reg.kind != .arm) return refs;
    const read = p.info.get(reg.owner).?.read;
    if (read.len == 0) return refs;
    var out: std.ArrayList(Ref) = .empty;
    for (refs, read) |ref, keep| if (keep) try out.append(a, ref);
    return out.items;
}

// The regions node `n` reads from: where each node it reads is placed, the
// region of each region parameter, and for a node that owns regions, the
// same for everything its regions read from outside them.
//
// A checked op N13u proved fits reads the region of its facts too, so it is
// hoisted no further out than that region, and neither is a node whose
// regions hold it (normal-form 1.1).
fn readRegions(p: *const Plan, a: Allocator, n: NodeId, out: *collections.DenseMapUnmanaged(RegionId, void)) Allocator.Error!void {
    const store = p.store;
    const nd = store.node(n);
    const at = p.info.get(n).?.place;
    for (store.refSlice(nd.args)) |arg| try readRegion(p, a, arg, n, at, out);
    if (store.fitFloor(n)) |floor| try out.put(a, floor, {});
    if (!nd.op.ownsRegions()) return;
    var stack: std.ArrayList(RegionId) = .empty;
    try stack.appendSlice(a, store.regionSlice(nd.regions));
    while (stack.pop()) |r| {
        for (try endReads(p, a, r)) |ref| try readRegion(p, a, ref, n, r, out);
        for (p.membersOf(r)) |m| {
            for (store.refSlice(store.node(m).args)) |arg| try readRegion(p, a, arg, n, r, out);
            if (store.fitFloor(m)) |floor| if (!inside(p, floor, n)) try out.put(a, floor, {});
            try stack.appendSlice(a, store.regionSlice(store.node(m).regions));
        }
    }
}

// `at` is the region the read is in.
fn readRegion(p: *const Plan, a: Allocator, ref: Ref, owner: NodeId, at: RegionId, out: *collections.DenseMapUnmanaged(RegionId, void)) Allocator.Error!void {
    const r = regionOfRef(p, ref, at) orelse return;
    // A value read from inside `owner`'s own regions is not read from outside.
    if (inside(p, r, owner)) return;
    try out.put(a, r, {});
}

// The region the value `ref` that a read in region `at` reads is placed
// in, or null for a row parameter and an input.
fn regionOfRef(p: *const Plan, ref: Ref, at: RegionId) ?RegionId {
    return switch (ref.kind) {
        .row_param, .input => null,
        .region_param => ref.regionId(),
        .node => p.copyFor(p.aliasOf(ref.nodeId()), at),
    };
}

/// Whether the value `ref` is placed in one of `owner`'s regions or in a
/// region nested in one, in the plan's tree. Only a plan of the simplify
/// stage is asked, where no literal has copies.
pub fn placedIn(p: *const Plan, ref: Ref, owner: NodeId) bool {
    const r = regionOfRef(p, ref, RegionId.none) orelse return false;
    return inside(p, r, owner);
}

// Whether region `r` is `outer` or nested in it, in the plan's tree.
fn within(p: *const Plan, r: RegionId, outer: RegionId) bool {
    var at = r;
    while (at != RegionId.none) : (at = p.parentOf(at)) {
        if (at == outer) return true;
    }
    return false;
}

/// Whether region `r` is one of `owner`'s regions or nested in one, in the plan's tree.
pub fn inside(p: *const Plan, r: RegionId, owner: NodeId) bool {
    var at = r;
    while (at != RegionId.none) : (at = p.parentOf(at)) {
        if (p.store.region(at).owner == owner) return true;
    }
    return false;
}

// Each region's build order: what a node reads from the region first, and a
// node that owns no region before one that does whenever both could be next.
fn regionOrder(p: *Plan, returns: *live_mod.Returns) Allocator.Error!void {
    const a = p.arena();
    const store = p.store;
    // Per node: the nodes of its own region it must follow.
    var deps: collections.DenseMapUnmanaged(NodeId, std.ArrayList(NodeId)) = .empty;
    var uses = p.uses.iterator();
    while (uses.next()) |e| {
        const f = p.aliasOf(e.key_ptr.*);
        for (e.value_ptr.items) |s| {
            var at = siteRegion(p, s);
            const home = p.copyFor(f, at);
            if (s == .node) {
                const m = p.aliasOf(s.node);
                if (p.info.get(m).?.place == home and m != f) try addEdge(a, &deps, m, f);
            }
            // The owner, placed in `f`'s region, whose regions hold the use.
            while (at != home) {
                const owner = store.region(at).owner;
                if (owner == NodeId.none) invariant("a use is not inside the region of the node it reads");
                const owner_place = p.info.get(owner).?.place;
                if (owner_place == home) {
                    try addEdge(a, &deps, owner, f);
                    break;
                }
                at = owner_place;
            }
        }
    }
    for (p.regions.items) |r| {
        var prev: ?NodeId = null;
        for (returns.members[r.index()]) |m| {
            if (!p.info.contains(m) or !pinned(p, returns, m)) continue;
            if (prev) |q| try addEdge(a, &deps, m, q);
            prev = m;
        }
    }
    var lists = p.members.iterator();
    while (lists.next()) |e| {
        const members = e.value_ptr.items;
        var remaining: collections.DenseMapUnmanaged(NodeId, u32) = .empty;
        var followers: collections.DenseMapUnmanaged(NodeId, std.ArrayList(NodeId)) = .empty;
        for (members) |m| {
            var count: u32 = 0;
            if (deps.get(m)) |ds| for (ds.items) |d| {
                // An edge can repeat; count each.
                count += 1;
                const gop = try followers.getOrPut(a, d);
                if (!gop.found_existing) gop.value_ptr.* = .empty;
                try gop.value_ptr.append(a, m);
            };
            try remaining.put(a, m, count);
        }
        var plain: std.ArrayList(NodeId) = .empty;
        var owners: std.ArrayList(NodeId) = .empty;
        for (members) |m| if (remaining.get(m).? == 0) try readyPush(a, store, m, &plain, &owners);
        var out: std.ArrayList(NodeId) = .empty;
        while (true) {
            const next = popTie(p, &plain) orelse popTie(p, &owners) orelse break;
            try out.append(a, next);
            if (followers.get(next)) |fs| for (fs.items) |m| {
                const c = remaining.getPtr(m).?;
                c.* -= 1;
                if (c.* == 0) try readyPush(a, store, m, &plain, &owners);
            };
        }
        if (out.items.len != members.len) invariant("a region's nodes depend on each other in a cycle");
        e.value_ptr.* = out;
    }
}

fn addEdge(a: Allocator, deps: *collections.DenseMapUnmanaged(NodeId, std.ArrayList(NodeId)), after: NodeId, before: NodeId) Allocator.Error!void {
    const gop = try deps.getOrPut(a, after);
    if (!gop.found_existing) gop.value_ptr.* = .empty;
    try gop.value_ptr.append(a, before);
}

fn readyPush(a: Allocator, store: *const ir.Store, n: NodeId, plain: *std.ArrayList(NodeId), owners: *std.ArrayList(NodeId)) Allocator.Error!void {
    if (store.node(n).op.ownsRegions()) try owners.append(a, n) else try plain.append(a, n);
}

// The next of the ready nodes `list` holds, by the plan's ties.
fn popTie(p: *const Plan, list: *std.ArrayList(NodeId)) ?NodeId {
    switch (p.ties) {
        .lowest => return popLowest(list),
        .shuffled => |random| {
            if (list.items.len == 0) return null;
            return list.swapRemove(random.uintLessThan(usize, list.items.len));
        },
    }
}

// The ready node with the lowest id, so the order is the same on every run.
fn popLowest(list: *std.ArrayList(NodeId)) ?NodeId {
    if (list.items.len == 0) return null;
    var at: usize = 0;
    for (list.items, 0..) |n, i| if (n.index() < list.items[at].index()) {
        at = i;
    };
    return list.swapRemove(at);
}

fn invariant(comptime message: []const u8) noreturn {
    @import("base").invariant("reify placement: " ++ message, .{});
}

const testing = std.testing;

// The errors of the test helpers: allocation, and a failed check.
const TestError = std.mem.Allocator.Error || error{ TestUnexpectedResult, TestExpectedEqual };
const builder_mod = @import("builder.zig");
const types_mod = @import("types.zig");
const driver = @import("driver.zig");
const dump = @import("dump.zig");

// A row built with every rule off, so that only the driver simplifies it.
const Fixture = struct {
    store: ir.Store,
    types: types_mod.Types,
    b: builder_mod.Builder,

    fn init(self: *Fixture) void {
        self.store = ir.Store.init(testing.allocator);
        self.types = types_mod.Types.init(testing.allocator);
        self.b = builder_mod.Builder.init(testing.allocator, &self.store, &self.types);
        self.b.hooks.rules_off = true;
    }

    fn deinit(self: *Fixture) void {
        self.b.deinit();
        self.types.deinit();
        self.store.deinit();
    }

    // Run the driver with the rules on, and expect `want` as the site dump.
    fn expectSite(self: *Fixture, root: RowId, want: []const u8) (driver.Error || std.Io.Writer.Error || error{TestExpectedEqual})!void {
        self.b.hooks.rules_off = false;
        _ = try driver.run(testing.allocator, &self.b, root, &.{});
        var out: std.Io.Writer.Allocating = .init(testing.allocator);
        defer out.deinit();
        try dump.dumpSite(&out.writer, testing.allocator, &self.store, &self.types, root);
        try testing.expectEqualStrings(want, out.written());
    }
};

// `|n| for i in 0..10 (acc = 0) { for _ in 0..n (acc) { acc + (i + k) } }`.
fn nestedSum(f: *Fixture, k: i128) TestError!RowId {
    const b = &f.b;
    const u8_ty = try f.types.intTy(.u8);
    const row = try b.beginRow(&.{u8_ty}, u8_ty);
    const zero = try b.litInt(u8_ty, 0);
    const outer = try b.openRegion(.loop_body, &.{ u8_ty, u8_ty });
    const i = Ref.regionParam(outer, 0);
    const inner = try b.openRegion(.loop_body, &.{ u8_ty, u8_ty });
    const step = try b.call(.u8, .plus, &.{ i, try b.litInt(u8_ty, k) });
    try b.close(.{ .continue_ = &.{try b.call(.u8, .plus, &.{ Ref.regionParam(inner, 1), step })} });
    const inner_loop = try b.loopOf(.for_range, &.{ zero, Ref.rowParam(0), Ref.regionParam(outer, 1) }, inner, &.{u8_ty});
    try b.close(.{ .continue_ = &.{inner_loop} });
    const outer_loop = try b.loopOf(.for_range, &.{ zero, try b.litInt(u8_ty, 10), zero }, outer, &.{u8_ty});
    try b.endRow(.{ .value = &.{outer_loop} });
    return row;
}

test "N5b with N13u: a checked plus proved to fit leaves the inner loop for the body whose index bounds it, and one not proved stays" {
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    // `i` is at most 9, so `i + 1` fits and is computed once per outer turn.
    try f.expectSite(try nestedSum(&f, 1),
        \\row r0 (U8) -> U8
        \\  n0 = 0 : U8
        \\  n1 = 10 : U8
        \\  n2 = 1 : U8
        \\  n6 = for_range(n0, n1, n0) : U8 !spec
        \\    body (s6.0: U8, s6.1: U8)
        \\      n3 = Num.U8.plus(s6.0, n2) : U8
        \\      n5 = for_range(n0, p0, s6.1) : U8 !spec
        \\        body (s5.0: U8, s5.1: U8)
        \\          n4 = Num.U8.plus(s5.1, n3) : U8 !spec
        \\          continue n4
        \\      continue n5
        \\  value n6
        \\
    );
    var g: Fixture = undefined;
    g.init();
    defer g.deinit();
    // `i + 250` can overflow, so it stays where the inner body computes it.
    try g.expectSite(try nestedSum(&g, 250),
        \\row r0 (U8) -> U8
        \\  n0 = 0 : U8
        \\  n1 = 10 : U8
        \\  n2 = 250 : U8
        \\  n6 = for_range(n0, n1, n0) : U8 !spec
        \\    body (s6.0: U8, s6.1: U8)
        \\      n5 = for_range(n0, p0, s6.1) : U8 !spec
        \\        body (s5.0: U8, s5.1: U8)
        \\          n3 = Num.U8.plus(s6.0, n2) : U8 !spec
        \\          n4 = Num.U8.plus(s5.1, n3) : U8 !spec
        \\          continue n4
        \\      continue n5
        \\  value n6
        \\
    );
}

test "N5d with N5b: a speculatable node in a branch in a loop lands just outside the loop, after the branch's fact simplified it" {
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    const b = &f.b;
    const i64_ty = try f.types.intTy(.i64);
    const row = try b.beginRow(&.{ i64_ty, i64_ty }, i64_ty);
    const x = Ref.rowParam(0);
    const zero = try b.litInt(i64_ty, 0);
    const body = try b.openRegion(.loop_body, &.{ i64_ty, i64_ty });
    const c = try b.call(.i64, .is_lt, &.{ x, try b.litInt(i64_ty, 10) });
    const yes = try b.openArm(c, 1);
    // In the arm where `c` holds, `if c x + 1 else x * 3` is `x + 1`.
    const inner_no = try b.openArm(c, 0);
    try b.close(.{ .value = &.{try b.call(.i64, .times_wrap, &.{ x, try b.litInt(i64_ty, 3) })} });
    const inner_yes = try b.openArm(c, 1);
    try b.close(.{ .value = &.{try b.call(.i64, .plus_wrap, &.{ x, try b.litInt(i64_ty, 1) })} });
    const inner = try b.switchOn(c, &.{ inner_no, inner_yes }, &.{}, &.{i64_ty}, &.{});
    try b.close(.{ .value = &.{try b.call(.i64, .times_wrap, &.{ Ref.regionParam(body, 1), inner })} });
    const no = try b.openArm(c, 0);
    try b.close(.{ .value = &.{Ref.regionParam(body, 1)} });
    const next = try b.switchOn(c, &.{ no, yes }, &.{}, &.{i64_ty}, &.{});
    try b.close(.{ .continue_ = &.{next} });
    const loop = try b.loopOf(.for_range, &.{ zero, Ref.rowParam(1), zero }, body, &.{i64_ty});
    try b.endRow(.{ .value = &.{loop} });
    try f.expectSite(row,
        \\row r0 (I64, I64) -> I64
        \\  n0 = 0 : I64
        \\  n1 = 10 : I64
        \\  n2 = Num.I64.is_lt(p0, n1) : Bool
        \\  n3 = 1 : I64
        \\  n4 = Num.I64.plus_wrap(p0, n3) : I64
        \\  n7 = for_range(n0, p1, n0) : I64
        \\    body (s7.0: I64, s7.1: I64)
        \\      n6 = switch n2 : I64
        \\        arm 0
        \\          value s7.1
        \\        arm 1
        \\          n5 = Num.I64.times_wrap(s7.1, n4) : I64
        \\          value n5
        \\      continue n6
        \\  value n7
        \\
    );
}

test "N5d: a match written before an outer match on the same value and read in one arm is decided there" {
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    const b = &f.b;
    const i64_ty = try f.types.intTy(.i64);
    const row = try b.beginRow(&.{ i64_ty, i64_ty }, i64_ty);
    const x = Ref.rowParam(0);
    const c = try b.call(.i64, .is_lt, &.{ x, Ref.rowParam(1) });
    const y_no = try b.openArm(c, 0);
    try b.close(.{ .value = &.{try b.call(.i64, .times, &.{ x, try b.litInt(i64_ty, 3) })} });
    const y_yes = try b.openArm(c, 1);
    try b.close(.{ .value = &.{try b.call(.i64, .plus, &.{ x, try b.litInt(i64_ty, 1) })} });
    const y = try b.switchOn(c, &.{ y_no, y_yes }, &.{}, &.{i64_ty}, &.{});
    const no = try b.openArm(c, 0);
    try b.close(.{ .value = &.{Ref.rowParam(1)} });
    const yes = try b.openArm(c, 1);
    try b.close(.{ .value = &.{y} });
    const out = try b.switchOn(c, &.{ no, yes }, &.{}, &.{i64_ty}, &.{});
    try b.endRow(.{ .value = &.{out} });
    try f.expectSite(row,
        \\row r0 (I64, I64) -> I64
        \\  n0 = Num.I64.is_lt(p0, p1) : Bool
        \\  n3 = switch n0 : I64 !spec
        \\    arm 0
        \\      value p1
        \\    arm 1
        \\      n1 = 1 : I64
        \\      n2 = Num.I64.plus(p0, n1) : I64 !spec
        \\      value n2
        \\  value n3
        \\
    );
}

test "N5c: a failing node every arm computes from values outside the arms is one node before the switch" {
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    const b = &f.b;
    const i64_ty = try f.types.intTy(.i64);
    const row = try b.beginRow(&.{ i64_ty, i64_ty }, i64_ty);
    const x = Ref.rowParam(0);
    const c = try b.call(.i64, .is_lt, &.{ x, Ref.rowParam(1) });
    var arms: [2]RegionId = undefined;
    for (&arms, [_]i128{ 2, 3 }, 0..) |*arm, k, key| {
        arm.* = try b.openArm(c, @intCast(key));
        const sum = try b.call(.i64, .plus, &.{ x, Ref.rowParam(1) });
        try b.close(.{ .value = &.{try b.call(.i64, .times, &.{ sum, try b.litInt(i64_ty, k) })} });
    }
    const out = try b.switchOn(c, &arms, &.{}, &.{i64_ty}, &.{});
    try b.endRow(.{ .value = &.{out} });
    try f.expectSite(row,
        \\row r0 (I64, I64) -> I64
        \\  n0 = Num.I64.plus(p0, p1) : I64 !spec
        \\  n1 = Num.I64.is_lt(p0, p1) : Bool
        \\  n4 = switch n1 : I64
        \\    arm 0
        \\      n2 = 2 : I64
        \\      value n2
        \\    arm 1
        \\      n3 = 3 : I64
        \\      value n3
        \\  n5 = Num.I64.times(n0, n4) : I64 !spec
        \\  value n5
        \\
    );
}

test "N6: a dead failing node and a switch output nothing reads are dropped" {
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    const b = &f.b;
    const i64_ty = try f.types.intTy(.i64);
    const row = try b.beginRow(&.{ i64_ty, i64_ty }, i64_ty);
    const x = Ref.rowParam(0);
    _ = try b.call(.i64, .div_trunc, &.{ x, Ref.rowParam(1) });
    const c = try b.call(.i64, .is_lt, &.{ x, Ref.rowParam(1) });
    const no = try b.openArm(c, 0);
    try b.close(.{ .value = &.{ x, try b.call(.i64, .times, &.{ x, x }) } });
    const yes = try b.openArm(c, 1);
    try b.close(.{ .value = &.{ Ref.rowParam(1), try b.call(.i64, .plus, &.{ x, x }) } });
    const sw = try b.switchOn(c, &.{ no, yes }, &.{}, &.{ i64_ty, i64_ty }, &.{});
    try b.endRow(.{ .value = &.{ir.Ref.node(sw.nodeId(), 0)} });
    try f.expectSite(row,
        \\row r0 (I64, I64) -> I64
        \\  n0 = Num.I64.is_lt(p0, p1) : Bool
        \\  n1 = switch n0 : I64
        \\    arm 0
        \\      value p0
        \\    arm 1
        \\      value p1
        \\  value n1
        \\
    );
}

// One row, `if a < b then a - b else a` over `a = x + y` and `b = x * x`,
// built in the order `shuffled` picks, with a dead node first when it is set.
fn buildShuffled(f: *Fixture, shuffled: bool) Allocator.Error!RowId {
    const b = &f.b;
    const i64_ty = try f.types.intTy(.i64);
    const row = try b.beginRow(&.{ i64_ty, i64_ty }, i64_ty);
    const x = Ref.rowParam(0);
    const y = Ref.rowParam(1);
    var sum: Ref = undefined;
    var sq: Ref = undefined;
    if (shuffled) {
        _ = try b.call(.i64, .div_trunc, &.{ y, x });
        sq = try b.call(.i64, .times, &.{ x, x });
        sum = try b.call(.i64, .plus, &.{ x, y });
    } else {
        sum = try b.call(.i64, .plus, &.{ x, y });
        sq = try b.call(.i64, .times, &.{ x, x });
    }
    const c = try b.call(.i64, .is_lt, &.{ sum, sq });
    var arms: [2]RegionId = undefined;
    const keys: [2]u32 = if (shuffled) .{ 1, 0 } else .{ 0, 1 };
    for (keys) |key| {
        arms[key] = try b.openArm(c, key);
        const v = if (key == 1) try b.call(.i64, .minus, &.{ sum, sq }) else sum;
        try b.close(.{ .value = &.{v} });
    }
    const out = try b.switchOn(c, &arms, &.{}, &.{i64_ty}, &.{});
    try b.endRow(.{ .value = &.{out} });
    return row;
}

test "N9: value numbering does not depend on the order the row was built in" {
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    var g: Fixture = undefined;
    g.init();
    defer g.deinit();
    const want =
        \\row r0 (I64, I64) -> I64
        \\  n0 = Num.I64.plus(p0, p1) : I64 !spec
        \\  n1 = Num.I64.times(p0, p0) : I64 !spec
        \\  n2 = Num.I64.is_lt(n0, n1) : Bool
        \\  n4 = switch n2 : I64 !spec
        \\    arm 0
        \\      value n0
        \\    arm 1
        \\      n3 = Num.I64.minus(n0, n1) : I64 !spec
        \\      value n3
        \\  value n4
        \\
    ;
    try f.expectSite(try buildShuffled(&f, false), want);
    try g.expectSite(try buildShuffled(&g, true), want);
}

test "N5c: a value switch every arm computes from values outside the arms is one switch before them" {
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    const b = &f.b;
    const i64_ty = try f.types.intTy(.i64);
    const row = try b.beginRow(&.{ i64_ty, i64_ty }, i64_ty);
    const x = Ref.rowParam(0);
    const y = Ref.rowParam(1);
    const c = try b.call(.i64, .is_lt, &.{ x, y });
    var arms: [2]RegionId = undefined;
    for (&arms, [_]i128{ 2, 3 }, 0..) |*arm, k, key| {
        arm.* = try b.openArm(c, @intCast(key));
        // `if y < 5 then x + y else x`, in each arm.
        const d = try b.call(.i64, .is_lt, &.{ y, try b.litInt(i64_ty, 5) });
        const no = try b.openArm(d, 0);
        try b.close(.{ .value = &.{x} });
        const yes = try b.openArm(d, 1);
        try b.close(.{ .value = &.{try b.call(.i64, .plus, &.{ x, y })} });
        const inner = try b.switchOn(d, &.{ no, yes }, &.{}, &.{i64_ty}, &.{});
        try b.close(.{ .value = &.{try b.call(.i64, .times, &.{ inner, try b.litInt(i64_ty, k) })} });
    }
    const out = try b.switchOn(c, &arms, &.{}, &.{i64_ty}, &.{});
    try b.endRow(.{ .value = &.{out} });
    try f.expectSite(row,
        \\row r0 (I64, I64) -> I64
        \\  n0 = 5 : I64
        \\  n1 = Num.I64.is_lt(p1, n0) : Bool
        \\  n3 = switch n1 : I64 !spec
        \\    arm 0
        \\      value p0
        \\    arm 1
        \\      n2 = Num.I64.plus(p0, p1) : I64 !spec
        \\      value n2
        \\  n4 = Num.I64.is_lt(p0, p1) : Bool
        \\  n7 = switch n4 : I64
        \\    arm 0
        \\      n5 = 2 : I64
        \\      value n5
        \\    arm 1
        \\      n6 = 3 : I64
        \\      value n6
        \\  n8 = Num.I64.times(n3, n7) : I64 !spec
        \\  value n8
        \\
    );
}

test "N5c: a node merged out of an inner switch and then out of an outer one is built once, in the outer switch's region" {
    // `if b < 5 then a else if flag then 1 - a else a - b`: the `a` read of
    // the inner arms merges into the inner switch's region, which then
    // merges with the `a` read of the outer arm. The inner arms' nodes read
    // the node the rebuild builds, never the one that merged away.
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    const b = &f.b;
    const i64_ty = try f.types.intTy(.i64);
    const bool_ty = try f.types.boolTy();
    const rec_ty = try f.types.recordTy(&.{ .{ .name = "a", .ty = i64_ty }, .{ .name = "b", .ty = i64_ty }, .{ .name = "flag", .ty = bool_ty } });
    const row = try b.beginRow(&.{rec_ty}, i64_ty);
    const input = Ref.rowParam(0);
    const small = try b.call(.i64, .is_lt, &.{ try b.field(input, 1), try b.litInt(i64_ty, 5) });
    const big_arm = try b.openArm(small, 0);
    const flag = try b.field(input, 2);
    const flag_off = try b.openArm(flag, 0);
    try b.close(.{ .value = &.{try b.call(.i64, .minus, &.{ try b.field(input, 0), try b.field(input, 1) })} });
    const flag_on = try b.openArm(flag, 1);
    try b.close(.{ .value = &.{try b.call(.i64, .minus, &.{ try b.litInt(i64_ty, 1), try b.field(input, 0) })} });
    const inner = try b.switchOn(flag, &.{ flag_off, flag_on }, &.{}, &.{i64_ty}, &.{});
    try b.close(.{ .value = &.{inner} });
    const small_arm = try b.openArm(small, 1);
    try b.close(.{ .value = &.{try b.field(input, 0)} });
    const out = try b.switchOn(small, &.{ big_arm, small_arm }, &.{}, &.{i64_ty}, &.{});
    try b.endRow(.{ .value = &.{out} });
    try f.expectSite(row,
        \\row r0 ({ a : I64, b : I64, flag : Bool }) -> I64
        \\  n0 = field 1(p0) : I64
        \\  n1 = 5 : I64
        \\  n2 = Num.I64.is_lt(n0, n1) : Bool
        \\  n4 = field 0(p0) : I64
        \\  n9 = switch n2 : I64 !spec
        \\    arm 0
        \\      n3 = field 2(p0) : Bool
        \\      n8 = switch n3 : I64 !spec
        \\        arm 0
        \\          n5 = Num.I64.minus(n4, n0) : I64 !spec
        \\          value n5
        \\        arm 1
        \\          n6 = 1 : I64
        \\          n7 = Num.I64.minus(n6, n4) : I64 !spec
        \\          value n7
        \\      value n8
        \\    arm 1
        \\      value n4
        \\  value n9
        \\
    );
}

// One row with every kind of placement: independent nodes, a speculatable
// test in a loop, a binding read in one arm, and a failing node every arm
// computes.
fn buildMixed(f: *Fixture) Allocator.Error!RowId {
    const b = &f.b;
    const i64_ty = try f.types.intTy(.i64);
    const row = try b.beginRow(&.{ i64_ty, i64_ty }, i64_ty);
    const x = Ref.rowParam(0);
    const y = Ref.rowParam(1);
    const zero = try b.litInt(i64_ty, 0);
    const sum = try b.call(.i64, .plus, &.{ x, y });
    const sq = try b.call(.i64, .times, &.{ x, x });
    const c = try b.call(.i64, .is_lt, &.{ sum, sq });
    const body = try b.openRegion(.loop_body, &.{ i64_ty, i64_ty });
    const big = try b.call(.i64, .is_lt, &.{ y, try b.litInt(i64_ty, 7) });
    const skip = try b.openArm(big, 0);
    try b.close(.{ .value = &.{Ref.regionParam(body, 1)} });
    const add = try b.openArm(big, 1);
    try b.close(.{ .value = &.{try b.call(.i64, .plus_wrap, &.{ Ref.regionParam(body, 1), Ref.regionParam(body, 0) })} });
    const step = try b.switchOn(big, &.{ skip, add }, &.{}, &.{i64_ty}, &.{});
    try b.close(.{ .continue_ = &.{step} });
    const loop = try b.loopOf(.for_range, &.{ zero, y, zero }, body, &.{i64_ty});
    var arms: [2]RegionId = undefined;
    for (&arms, 0..) |*arm, key| {
        arm.* = try b.openArm(c, @intCast(key));
        const shared = try b.call(.i64, .minus, &.{ sq, sum });
        const v = if (key == 0) try b.call(.i64, .times, &.{ shared, loop }) else try b.call(.i64, .plus, &.{ shared, sum });
        try b.close(.{ .value = &.{v} });
    }
    const out = try b.switchOn(c, &arms, &.{}, &.{i64_ty}, &.{});
    try b.endRow(.{ .value = &.{out} });
    return row;
}

fn mixedDump(ties: ?std.Random) (driver.Error || std.Io.Writer.Error)![]u8 {
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    const row = try buildMixed(&f);
    f.b.hooks.rules_off = false;
    f.b.hooks.shuffle = ties;
    _ = try driver.run(testing.allocator, &f.b, row, &.{});
    var out: std.Io.Writer.Allocating = .init(testing.allocator);
    errdefer out.deinit();
    try dump.dumpSite(&out.writer, testing.allocator, &f.store, &f.types, row);
    return out.toOwnedSlice();
}

test "L6: the site dump does not depend on how placement breaks ties" {
    const want = try mixedDump(null);
    defer testing.allocator.free(want);
    for (0..32) |seed| {
        var prng = std.Random.DefaultPrng.init(seed);
        const got = try mixedDump(prng.random());
        defer testing.allocator.free(got);
        try testing.expectEqualStrings(want, got);
    }
}

// L6 for the ops over switches (op-over-switch design 5.4): each peak and
// the term each rule makes of it, built with the rules off, reach one normal
// form under the driver.
const JoinTy = enum { bool_, i64, ab, n };

fn joinTyOf(f: *Fixture, k: JoinTy) Allocator.Error!ir.TyId {
    return switch (k) {
        .bool_ => f.types.boolTy(),
        .i64 => f.types.intTy(.i64),
        .ab => f.types.tagUnionTy(&.{ .{ .name = "A", .payload = &.{try f.types.intTy(.i64)} }, .{ .name = "B", .payload = &.{} } }),
        .n => f.types.nominalTy("N", .builtin, &.{}, try f.types.intTy(.i64)),
    };
}

const JoinBuild = *const fn (f: *Fixture) TestError!Ref;

// The site dump of `build`'s row after the driver, with the rule rows of
// `knocked` off.
fn joinDump(params: []const JoinTy, result: JoinTy, build: JoinBuild, knocked: []const []const u8) (driver.Error || std.Io.Writer.Error || TestError)![]u8 {
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    var tys: [6]ir.TyId = undefined;
    for (params, tys[0..params.len]) |p, *t| t.* = try joinTyOf(&f, p);
    const row = try f.b.beginRow(tys[0..params.len], try joinTyOf(&f, result));
    try f.b.endRow(.{ .value = &.{try build(&f)} });
    for (@import("rules/table.zig").rules, 0..) |r, i| {
        for (knocked) |step| if (std.mem.eql(u8, r.step, step)) {
            f.b.hooks.knocked_out[i] = true;
        };
    }
    f.b.hooks.rules_off = false;
    _ = try driver.run(testing.allocator, &f.b, row, &.{});
    var out: std.Io.Writer.Allocating = .init(testing.allocator);
    errdefer out.deinit();
    try dump.dumpSite(&out.writer, testing.allocator, &f.store, &f.types, row);
    return out.toOwnedSlice();
}

// Every term of `builds` has the normal form of the first.
fn expectJoin(params: []const JoinTy, result: JoinTy, builds: []const JoinBuild) (driver.Error || std.Io.Writer.Error || TestError)!void {
    const want = try joinDump(params, result, builds[0], &.{});
    defer testing.allocator.free(want);
    for (builds[1..], 1..) |build, i| {
        const got = joinDump(params, result, build, &.{}) catch |err| {
            std.debug.print("term {d} of the pair: {t}\n", .{ i, err });
            return err;
        };
        defer testing.allocator.free(got);
        testing.expectEqualStrings(want, got) catch |err| {
            std.debug.print("term {d} of the pair has another normal form\n", .{i});
            return err;
        };
    }
}

// A switch on the tag of `u`, a `[A(I64), B]`, with arm values `a` and `b`.
fn abSwitch(f: *Fixture, u: Ref, a: Ref, b: Ref, ty: ir.TyId) TestError!Ref {
    const names = [_]types_mod.NameId{ try f.types.name("A"), try f.types.name("B") };
    var arms: [2]ir.RegionId = undefined;
    for (&arms, names, [_]Ref{ a, b }) |*arm, name, v| {
        arm.* = try f.b.openTagArm(u, name);
        try f.b.close(.{ .value = &.{v} });
    }
    return f.b.tagSwitchOn(u, &names, &arms, &.{}, &.{ty});
}

// A switch on the `Bool` `c`, its `False` arm first.
fn boolSwitch(f: *Fixture, c: Ref, no: Ref, yes: Ref, ty: ir.TyId) TestError!Ref {
    var arms: [2]ir.RegionId = undefined;
    for (&arms, [_]Ref{ no, yes }, 0..) |*arm, v, key| {
        arm.* = try f.b.openArm(c, @intCast(key));
        try f.b.close(.{ .value = &.{v} });
    }
    return f.b.switchOn(c, &arms, &.{}, &.{ty}, &.{});
}

// `op(first, second)`, the second operand a region.
fn joinConnective(f: *Fixture, op: ir.Op, first: Ref, second: Ref) TestError!Ref {
    const r = try f.b.openOperand(&.{first}, op);
    try f.b.close(.{ .value = &.{second} });
    return if (op == .and_) f.b.andOf(first, &.{r}) else f.b.orOf(first, &.{r});
}

fn joinInt(f: *Fixture, v: i128) TestError!Ref {
    return f.b.litInt(try f.types.intTy(.i64), v);
}

const jp = Ref.rowParam;

// N13v and N13r, over `u`, `x`, `y`: `if (match u { A => 1, B => 0 }) == 1 { x } else { y }`.
const PairVR = struct {
    fn peak(f: *Fixture) TestError!Ref {
        const i64_ty = try f.types.intTy(.i64);
        const t = try f.b.call(.i64, .is_eq, &.{ try abSwitch(f, jp(0), try joinInt(f, 1), try joinInt(f, 0), i64_ty), try joinInt(f, 1) });
        return boolSwitch(f, t, jp(2), jp(1), i64_ty);
    }
    fn sunk(f: *Fixture) TestError!Ref {
        const t = try abSwitch(f, jp(0), try f.b.litBool(true), try f.b.litBool(false), try f.types.boolTy());
        return boolSwitch(f, t, jp(2), jp(1), try f.types.intTy(.i64));
    }
    fn caseOfCase(f: *Fixture) TestError!Ref {
        return abSwitch(f, jp(0), jp(1), jp(2), try f.types.intTy(.i64));
    }
};

// N13v and N13d, over `u`, `x`, `y`: in arm `A` of `u`, a test of
// `(match u { A => 1, B => 0 }) == 1`, which the arm decides.
const PairVD = struct {
    fn peak(f: *Fixture) TestError!Ref {
        const i64_ty = try f.types.intTy(.i64);
        const names = [_]types_mod.NameId{ try f.types.name("A"), try f.types.name("B") };
        var arms: [2]ir.RegionId = undefined;
        arms[0] = try f.b.openTagArm(jp(0), names[0]);
        const t = try f.b.call(.i64, .is_eq, &.{ try abSwitch(f, jp(0), try joinInt(f, 1), try joinInt(f, 0), i64_ty), try joinInt(f, 1) });
        try f.b.close(.{ .value = &.{try boolSwitch(f, t, jp(2), jp(1), i64_ty)} });
        arms[1] = try f.b.openTagArm(jp(0), names[1]);
        try f.b.close(.{ .value = &.{jp(2)} });
        return f.b.tagSwitchOn(jp(0), &names, &arms, &.{}, &.{i64_ty});
    }
    fn decided(f: *Fixture) TestError!Ref {
        return abSwitch(f, jp(0), jp(1), jp(2), try f.types.intTy(.i64));
    }
};

// N13v and N13o, over `c`, `x1`, `x2`: `(if c x2 else x1) == x1`.
const PairVO = struct {
    fn peak(f: *Fixture) TestError!Ref {
        return f.b.call(.i64, .is_eq, &.{ try boolSwitch(f, jp(0), jp(1), jp(2), try f.types.intTy(.i64)), jp(1) });
    }
    fn sunk(f: *Fixture) TestError!Ref {
        return boolSwitch(f, jp(0), try f.b.litBool(true), try f.b.call(.i64, .is_eq, &.{ jp(2), jp(1) }), try f.types.boolTy());
    }
    fn connectiveForm(f: *Fixture) TestError!Ref {
        return joinConnective(f, .or_, try f.b.call(.bool_, .not, &.{jp(0)}), try f.b.call(.i64, .is_eq, &.{ jp(1), jp(2) }));
    }
};

// N13v and N13g, over `u`: `(match u { A => 0, B => 1 }) <= 5`.
const PairVG = struct {
    fn peak(f: *Fixture) TestError!Ref {
        return f.b.call(.i64, .is_lte, &.{ try abSwitch(f, jp(0), try joinInt(f, 0), try joinInt(f, 1), try f.types.intTy(.i64)), try joinInt(f, 5) });
    }
    fn sunk(f: *Fixture) TestError!Ref {
        return abSwitch(f, jp(0), try f.b.litBool(true), try f.b.litBool(true), try f.types.boolTy());
    }
    fn same(f: *Fixture) TestError!Ref {
        return f.b.litBool(true);
    }
};

// N13x and N5c, over `x`, `y`: `if x < y { (x + y) * 2 } else { (x + y) * 3 }`,
// `x + y` computed in each arm, and the `times` out of the switch.
const PairXC = struct {
    fn peak(f: *Fixture) TestError!Ref {
        const c = try f.b.call(.i64, .is_lt, &.{ jp(0), jp(1) });
        var arms: [2]ir.RegionId = undefined;
        for (&arms, [_]i128{ 2, 3 }, 0..) |*arm, k, key| {
            arm.* = try f.b.openArm(c, @intCast(key));
            const sum = try f.b.call(.i64, .plus, &.{ jp(0), jp(1) });
            try f.b.close(.{ .value = &.{try f.b.call(.i64, .times, &.{ sum, try joinInt(f, k) })} });
        }
        return f.b.switchOn(c, &arms, &.{}, &.{try f.types.intTy(.i64)}, &.{});
    }
    fn hoisted(f: *Fixture) TestError!Ref {
        const c = try f.b.call(.i64, .is_lt, &.{ jp(0), jp(1) });
        const sum = try f.b.call(.i64, .plus, &.{ jp(0), jp(1) });
        return f.b.call(.i64, .times, &.{ sum, try boolSwitch(f, c, try joinInt(f, 2), try joinInt(f, 3), try f.types.intTy(.i64)) });
    }
};

// N13x and N7d's factoring, over `c`, `a`, `b`, `y`:
// `if c { b and y } else { a and y }` and `(if c b else a) and y`.
const PairXD = struct {
    fn peak(f: *Fixture) TestError!Ref {
        return boolSwitch(f, jp(0), try joinConnective(f, .and_, jp(1), jp(3)), try joinConnective(f, .and_, jp(2), jp(3)), try f.types.boolTy());
    }
    fn factored(f: *Fixture) TestError!Ref {
        return joinConnective(f, .and_, try boolSwitch(f, jp(0), jp(1), jp(2), try f.types.boolTy()), jp(3));
    }
};

// N13x and N13v, over `c`, `x`, `y`: `if c Wrap(y) else Wrap(x)` and
// `Wrap(if c y else x)`.
const PairXV = struct {
    fn inArms(f: *Fixture) TestError!Ref {
        const n = try joinTyOf(f, .n);
        return boolSwitch(f, jp(0), try f.b.wrap(n, jp(1)), try f.b.wrap(n, jp(2)), n);
    }
    fn outside(f: *Fixture) TestError!Ref {
        return f.b.wrap(try joinTyOf(f, .n), try boolSwitch(f, jp(0), jp(1), jp(2), try f.types.intTy(.i64)));
    }
};

// The wider N13t with N13i and N13s, over `u`, `a`, `b`, `x`, `y`: a switch
// on `!(match u { A => a, B => b })`, on the switch with its arms swapped,
// and on the switch of the negations.
const PairTI = struct {
    fn peak(f: *Fixture) TestError!Ref {
        const t = try f.b.call(.bool_, .not, &.{try abSwitch(f, jp(0), jp(1), jp(2), try f.types.boolTy())});
        return boolSwitch(f, t, jp(3), jp(4), try f.types.intTy(.i64));
    }
    fn swapped(f: *Fixture) TestError!Ref {
        return boolSwitch(f, try abSwitch(f, jp(0), jp(1), jp(2), try f.types.boolTy()), jp(4), jp(3), try f.types.intTy(.i64));
    }
    fn negatedArms(f: *Fixture) TestError!Ref {
        const t = try abSwitch(f, jp(0), try f.b.call(.bool_, .not, &.{jp(1)}), try f.b.call(.bool_, .not, &.{jp(2)}), try f.types.boolTy());
        return boolSwitch(f, t, jp(3), jp(4), try f.types.intTy(.i64));
    }
};

// N13v and N13n, over `u`, `x`, `y`, `z`: a test of
// `match u { A => x, B => 1 }` against `1`, as a `Bool` switch on `is_eq`,
// as a literal switch, and with the comparison sunk.
const PairVN = struct {
    fn chosen(f: *Fixture) TestError!Ref {
        return abSwitch(f, jp(0), jp(1), try joinInt(f, 1), try f.types.intTy(.i64));
    }
    fn peak(f: *Fixture) TestError!Ref {
        const t = try f.b.call(.i64, .is_eq, &.{ try chosen(f), try joinInt(f, 1) });
        return boolSwitch(f, t, jp(3), jp(2), try f.types.intTy(.i64));
    }
    fn literal(f: *Fixture) TestError!Ref {
        const i64_ty = try f.types.intTy(.i64);
        const s = try chosen(f);
        const keys = [_]u32{(try f.b.internLit(i64_ty, .{ .int = 1 })).index()};
        var arms: [2]ir.RegionId = undefined;
        for (&arms, [_]Ref{ jp(2), jp(3) }, 0..) |*arm, v, i| {
            arm.* = try f.b.openLitArm(s, &keys, @intCast(i));
            try f.b.close(.{ .value = &.{v} });
        }
        return f.b.switchOn(s, &arms, &.{}, &.{i64_ty}, &keys);
    }
    fn sunk(f: *Fixture) TestError!Ref {
        const t = try abSwitch(f, jp(0), try f.b.call(.i64, .is_eq, &.{ jp(1), try joinInt(f, 1) }), try f.b.litBool(true), try f.types.boolTy());
        return boolSwitch(f, t, jp(3), jp(2), try f.types.intTy(.i64));
    }
};

// N13n and the mirror, over `u`, `x`, `y`, `z`, `w`: a test of
// `match u { A => x, B => y }` against `1`, where no arm folds, as a `Bool`
// switch on `is_eq` and as a literal switch.
const PairNK = struct {
    fn chosen(f: *Fixture) TestError!Ref {
        return abSwitch(f, jp(0), jp(1), jp(2), try f.types.intTy(.i64));
    }
    fn peak(f: *Fixture) TestError!Ref {
        const t = try f.b.call(.i64, .is_eq, &.{ try chosen(f), try joinInt(f, 1) });
        return boolSwitch(f, t, jp(4), jp(3), try f.types.intTy(.i64));
    }
    fn literal(f: *Fixture) TestError!Ref {
        const i64_ty = try f.types.intTy(.i64);
        const s = try chosen(f);
        const keys = [_]u32{(try f.b.internLit(i64_ty, .{ .int = 1 })).index()};
        var arms: [2]ir.RegionId = undefined;
        for (&arms, [_]Ref{ jp(3), jp(4) }, 0..) |*arm, v, i| {
            arm.* = try f.b.openLitArm(s, &keys, @intCast(i));
            try f.b.close(.{ .value = &.{v} });
        }
        return f.b.switchOn(s, &arms, &.{}, &.{i64_ty}, &keys);
    }
};

test "L6 N13v and N13r: a comparison of a switch's output, its sunk form and the case-of-case have one normal form" {
    try expectJoin(&.{ .ab, .i64, .i64 }, .i64, &.{ PairVR.peak, PairVR.sunk, PairVR.caseOfCase });
}

test "L6 N13v and N13d: an op over a switch an arm decides has the normal form of the decided arm" {
    try expectJoin(&.{ .ab, .i64, .i64 }, .i64, &.{ PairVD.peak, PairVD.decided });
}

test "L6 N13v and N13o: the sunk comparison and its Or have one normal form" {
    try expectJoin(&.{ .bool_, .i64, .i64 }, .bool_, &.{ PairVO.peak, PairVO.sunk, PairVO.connectiveForm });
}

test "L6 N13v and N13g: an op that folds alike in every arm is that value" {
    try expectJoin(&.{.ab}, .bool_, &.{ PairVG.peak, PairVG.sunk, PairVG.same });
}

test "L6 N13x and N5c: an op every arm applies to a merged operand comes out of the switch" {
    try expectJoin(&.{ .i64, .i64 }, .i64, &.{ PairXC.peak, PairXC.hoisted });
}

test "L6 N13x and N7d: an And every arm ends in one operand factors it out" {
    try expectJoin(&.{ .bool_, .bool_, .bool_, .bool_ }, .bool_, &.{ PairXD.peak, PairXD.factored });
}

test "L6 N13x and N13v: a Wrap in every arm and a Wrap of the switch have one normal form" {
    try expectJoin(&.{ .bool_, .i64, .i64 }, .n, &.{ PairXV.inArms, PairXV.outside });
}

test "L6 the wider N13t with N13i and N13s: a switch on a negated union switch, its swapped arms and the negated arms have one normal form" {
    try expectJoin(&.{ .ab, .bool_, .bool_, .i64, .i64 }, .i64, &.{ PairTI.peak, PairTI.swapped, PairTI.negatedArms });
}

test "L6 N13x is N7d's factoring over every switch: with the N7d rows off, N13x factors the And out of a Bool switch" {
    const params = [_]JoinTy{ .bool_, .bool_, .bool_, .bool_ };
    const want = try joinDump(&params, .bool_, PairXD.factored, &.{});
    defer testing.allocator.free(want);
    const got = try joinDump(&params, .bool_, PairXD.peak, &.{"N7d"});
    defer testing.allocator.free(got);
    try testing.expectEqualStrings(want, got);
}

test "L6 N13v and N13n: a test of a switch's output on one key, as is_eq, as a literal switch and sunk, has one normal form" {
    try expectJoin(&.{ .ab, .i64, .i64, .i64 }, .i64, &.{ PairVN.peak, PairVN.literal, PairVN.sunk });
}

test "L6 N13n and the mirror: a test of a switch's output on one key that no arm folds, as is_eq and as a literal switch, has one normal form" {
    try expectJoin(&.{ .ab, .i64, .i64, .i64, .i64 }, .i64, &.{ PairNK.peak, PairNK.literal });
}

// N13v's N7d mirror and N7d (op-over-switch design 14), over `d`, `c`, `y`,
// `e`: `is_lt` of the nested `if` of case 136 against its inner `if`, the
// comparison in each branch, and the authored `and`.
const PairV7 = struct {
    fn inner(f: *Fixture, c: Ref) TestError!Ref {
        return boolSwitch(f, c, jp(2), try joinInt(f, 8), try f.types.intTy(.i64));
    }
    fn lt(f: *Fixture, s: Ref) TestError!Ref {
        return f.b.call(.i64, .is_lt, &.{ s, try inner(f, jp(1)) });
    }
    fn peak(f: *Fixture) TestError!Ref {
        return lt(f, try boolSwitch(f, jp(0), jp(2), try inner(f, jp(1)), try f.types.intTy(.i64)));
    }
    fn inArms(f: *Fixture) TestError!Ref {
        const x = try inner(f, jp(1));
        return boolSwitch(f, jp(0), try f.b.call(.i64, .is_lt, &.{ jp(2), x }), try f.b.call(.i64, .is_lt, &.{ x, x }), try f.types.boolTy());
    }
    fn merged(f: *Fixture) TestError!Ref {
        return lt(f, try inner(f, try joinConnective(f, .and_, jp(0), jp(1))));
    }
    // Three operands `d`, `e`, `c`: nested at each split, and merged.
    fn nested3(f: *Fixture) TestError!Ref {
        const i64_ty = try f.types.intTy(.i64);
        return lt(f, try boolSwitch(f, jp(0), jp(2), try boolSwitch(f, jp(3), jp(2), try inner(f, jp(1)), i64_ty), i64_ty));
    }
    fn split1(f: *Fixture) TestError!Ref {
        return lt(f, try boolSwitch(f, jp(0), jp(2), try inner(f, try joinConnective(f, .and_, jp(3), jp(1))), try f.types.intTy(.i64)));
    }
    fn split2(f: *Fixture) TestError!Ref {
        return lt(f, try boolSwitch(f, try joinConnective(f, .and_, jp(0), jp(3)), jp(2), try inner(f, jp(1)), try f.types.intTy(.i64)));
    }
    fn merged3(f: *Fixture) TestError!Ref {
        const r = try f.b.openOperand(&.{jp(0)}, .and_);
        try f.b.close(.{ .value = &.{jp(3)} });
        const s = try f.b.openOperand(&.{ jp(0), jp(3) }, .and_);
        try f.b.close(.{ .value = &.{jp(1)} });
        return lt(f, try inner(f, try f.b.andOf(jp(0), &.{ r, s })));
    }
};

test "L6 N13v's N7d mirror and N7d: the nested if under an op, the op in each branch and the authored and have one normal form" {
    try expectJoin(&.{ .bool_, .bool_, .i64 }, .bool_, &.{ PairV7.peak, PairV7.inArms, PairV7.merged });
}

test "L6 N13v's N7d mirror and N7d: a three-operand and, nested at each split, has one normal form" {
    try expectJoin(&.{ .bool_, .bool_, .i64, .bool_ }, .bool_, &.{ PairV7.merged3, PairV7.nested3, PairV7.split1, PairV7.split2 });
}

test "L6 N13v's N7d mirror is N13v on the nested form: with the N7d rows off, the nested if under an op has the same normal form" {
    const params = [_]JoinTy{ .bool_, .bool_, .i64 };
    const want = try joinDump(&params, .bool_, PairV7.peak, &.{});
    defer testing.allocator.free(want);
    const got = try joinDump(&params, .bool_, PairV7.peak, &.{"N7d"});
    defer testing.allocator.free(got);
    try testing.expectEqualStrings(want, got);
}

// N13v's N13x mirror and N13x, over `c`, `x0`, `x1`, `w`:
// `(if c w + x1 else w + x0) == w + x1`, as N13x hoists the `plus_wrap`,
// and the comparison in each branch.
const PairVX = struct {
    fn peak(f: *Fixture) TestError!Ref {
        const sum1 = try f.b.call(.i64, .plus_wrap, &.{ jp(3), jp(2) });
        const s = try boolSwitch(f, jp(0), try f.b.call(.i64, .plus_wrap, &.{ jp(3), jp(1) }), try f.b.call(.i64, .plus_wrap, &.{ jp(3), jp(2) }), try f.types.intTy(.i64));
        return f.b.call(.i64, .is_eq, &.{ s, sum1 });
    }
    fn hoisted(f: *Fixture) TestError!Ref {
        const sum1 = try f.b.call(.i64, .plus_wrap, &.{ jp(3), jp(2) });
        const s = try boolSwitch(f, jp(0), jp(1), jp(2), try f.types.intTy(.i64));
        return f.b.call(.i64, .is_eq, &.{ try f.b.call(.i64, .plus_wrap, &.{ jp(3), s }), sum1 });
    }
    fn inArms(f: *Fixture) TestError!Ref {
        const sum1 = try f.b.call(.i64, .plus_wrap, &.{ jp(3), jp(2) });
        const no = try f.b.call(.i64, .is_eq, &.{ try f.b.call(.i64, .plus_wrap, &.{ jp(3), jp(1) }), sum1 });
        return boolSwitch(f, jp(0), no, try f.b.call(.i64, .is_eq, &.{ sum1, sum1 }), try f.types.boolTy());
    }
};

test "L6 N13v's N13x mirror and N13x: an op over a hoisted op, the op over the switch of ops and the op in each branch have one normal form" {
    try expectJoin(&.{ .bool_, .i64, .i64, .i64 }, .bool_, &.{ PairVX.peak, PairVX.hoisted, PairVX.inArms });
}

// N13x and N7d, over `x`, `y`, `w`, `x0`, `x1`: `a` is `x < 100` and `b` is
// `x + 1 < y`, whose checked `plus` is speculatable only under `a` (N13u).
// `if a { if b { w * x1 } else { w * x0 } } else { w * x0 }`, the authored
// `if a and b`, and `w * (if a and b x1 else x0)`.
const PairXN = struct {
    fn a(f: *Fixture) TestError!Ref {
        return f.b.call(.i64, .is_lt, &.{ jp(0), try joinInt(f, 100) });
    }
    fn b(f: *Fixture) TestError!Ref {
        return f.b.call(.i64, .is_lt, &.{ try f.b.call(.i64, .plus, &.{ jp(0), try joinInt(f, 1) }), jp(1) });
    }
    fn times(f: *Fixture, x: Ref) TestError!Ref {
        return f.b.call(.i64, .times_wrap, &.{ jp(2), x });
    }
    fn peak(f: *Fixture) TestError!Ref {
        const i64_ty = try f.types.intTy(.i64);
        const t = try a(f);
        var arms: [2]ir.RegionId = undefined;
        arms[0] = try f.b.openArm(t, 0);
        try f.b.close(.{ .value = &.{try times(f, jp(3))} });
        arms[1] = try f.b.openArm(t, 1);
        try f.b.close(.{ .value = &.{try boolSwitch(f, try b(f), try times(f, jp(3)), try times(f, jp(4)), i64_ty)} });
        return f.b.switchOn(t, &arms, &.{}, &.{i64_ty}, &.{});
    }
    fn both(f: *Fixture) TestError!Ref {
        const t = try a(f);
        const r = try f.b.openOperand(&.{t}, .and_);
        try f.b.close(.{ .value = &.{try b(f)} });
        return f.b.andOf(t, &.{r});
    }
    fn authored(f: *Fixture) TestError!Ref {
        return boolSwitch(f, try both(f), try times(f, jp(3)), try times(f, jp(4)), try f.types.intTy(.i64));
    }
    fn hoisted(f: *Fixture) TestError!Ref {
        return times(f, try boolSwitch(f, try both(f), jp(3), jp(4), try f.types.intTy(.i64)));
    }
};

test "L6 N13x and N7d: an op every branch of nested ifs applies, with a test speculatable only under the outer one, meets the authored and" {
    try expectJoin(&.{ .i64, .i64, .i64, .i64, .i64 }, .i64, &.{ PairXN.peak, PairXN.authored, PairXN.hoisted });
}

// N13x and N13n, over `c`, `x`, `y`: `if (if c (x == k0) else (y == k1)) x
// else y`, built with the rules off, and its site dump after the driver with
// placement ties broken by `ties`. With `k0 == k1`, N13x would make the key
// test `(if c x else y) == k`, which raises `key_tests_of_switches`.
fn keyTestsDump(k0: i64, k1: i64, ties: ?std.Random) (driver.Error || std.Io.Writer.Error || TestError)![]u8 {
    var f: Fixture = undefined;
    f.init();
    defer f.deinit();
    const i64_ty = try f.types.intTy(.i64);
    const row = try f.b.beginRow(&.{ try f.types.boolTy(), i64_ty, i64_ty }, i64_ty);
    const tests = try boolSwitch(&f, jp(0), try f.b.call(.i64, .is_eq, &.{ jp(1), try joinInt(&f, k0) }), try f.b.call(.i64, .is_eq, &.{ jp(2), try joinInt(&f, k1) }), try f.types.boolTy());
    try f.b.endRow(.{ .value = &.{try boolSwitch(&f, tests, jp(1), jp(2), i64_ty)} });
    f.b.hooks.rules_off = false;
    f.b.hooks.shuffle = ties;
    _ = try driver.run(testing.allocator, &f.b, row, &.{});
    var out: std.Io.Writer.Allocating = .init(testing.allocator);
    errdefer out.deinit();
    try dump.dumpSite(&out.writer, testing.allocator, &f.store, &f.types, row);
    return out.toOwnedSlice();
}

test "L6 N13x and N13n: a switch on a switch of key tests reaches one normal form under every tie order, with one key or two" {
    for ([_][2]i64{ .{ -1, -1 }, .{ 0, 0 }, .{ 1, 1 }, .{ 0, 1 } }) |keys| {
        const want = try keyTestsDump(keys[0], keys[1], null);
        defer testing.allocator.free(want);
        for (0..8) |seed| {
            var prng = std.Random.DefaultPrng.init(seed);
            const got = try keyTestsDump(keys[0], keys[1], prng.random());
            defer testing.allocator.free(got);
            try testing.expectEqualStrings(want, got);
        }
    }
}

// N13x over `Payload` (normal form 47), over `c`, `x`, `u`, `v`, `y`: each
// peak and the terms the rules make of it reach one normal form.
const PairXP = struct {
    fn abTy(f: *Fixture) TestError!ir.TyId {
        return joinTyOf(f, .ab);
    }
    fn a(f: *Fixture) TestError!types_mod.NameId {
        return f.types.name("A");
    }
    fn tagA(f: *Fixture, x: Ref) TestError!Ref {
        return f.b.tag(try abTy(f), try a(f), &.{x});
    }
    fn pay(f: *Fixture, u: Ref) TestError!Ref {
        return f.b.payload(u, try a(f), 0);
    }
    // With N13v: `payload(if c A(x) else u)`, whose arm `A(x)` folds.
    fn sinkPeak(f: *Fixture) TestError!Ref {
        return pay(f, try boolSwitch(f, jp(0), try tagA(f, jp(1)), jp(2), try abTy(f)));
    }
    fn sinkArms(f: *Fixture) TestError!Ref {
        return boolSwitch(f, jp(0), try pay(f, try tagA(f, jp(1))), try pay(f, jp(2)), try f.types.intTy(.i64));
    }
    fn sunk(f: *Fixture) TestError!Ref {
        return boolSwitch(f, jp(0), jp(1), try pay(f, jp(2)), try f.types.intTy(.i64));
    }
    // With N13d's tag eta form: `match u { A(_) => payload(u), B => payload(v) }`
    // and `payload(match u { A(_) => u, B => v })`.
    fn etaArms(f: *Fixture) TestError!Ref {
        return abSwitch(f, jp(2), try pay(f, jp(2)), try pay(f, jp(3)), try f.types.intTy(.i64));
    }
    fn etaHoisted(f: *Fixture) TestError!Ref {
        return pay(f, try abSwitch(f, jp(2), jp(2), jp(3), try abTy(f)));
    }
    // With N13r: `match (if c A(x) else A(y)) { A(n) => n, B => 0 }`, the
    // same with the payload read in each branch, and `if c x else y`.
    fn caseOfCase(f: *Fixture) TestError!Ref {
        const i64_ty = try f.types.intTy(.i64);
        const inner = try boolSwitch(f, jp(0), try tagA(f, jp(1)), try tagA(f, jp(4)), try abTy(f));
        const names = [_]types_mod.NameId{ try a(f), try f.types.name("B") };
        var arms: [2]ir.RegionId = undefined;
        arms[0] = try f.b.openTagArm(inner, names[0]);
        try f.b.close(.{ .value = &.{try pay(f, inner)} });
        arms[1] = try f.b.openTagArm(inner, names[1]);
        try f.b.close(.{ .value = &.{try joinInt(f, 0)} });
        return f.b.tagSwitchOn(inner, &names, &arms, &.{}, &.{i64_ty});
    }
    fn payloadsOfTags(f: *Fixture) TestError!Ref {
        return boolSwitch(f, jp(0), try pay(f, try tagA(f, jp(1))), try pay(f, try tagA(f, jp(4))), try f.types.intTy(.i64));
    }
    fn chosen(f: *Fixture) TestError!Ref {
        return boolSwitch(f, jp(0), jp(1), jp(4), try f.types.intTy(.i64));
    }
};

test "L6 N13x over Payload and N13v: a Payload of a switch with a tag arm meets the payloads in the arms and the sunk form" {
    try expectJoin(&.{ .bool_, .i64, .ab, .ab, .i64 }, .i64, &.{ PairXP.sinkPeak, PairXP.sinkArms, PairXP.sunk });
}

test "L6 N13x over Payload and N13d: payloads of the scrutinee and of another union in a match meet the payload of the match" {
    try expectJoin(&.{ .bool_, .i64, .ab, .ab, .i64 }, .i64, &.{ PairXP.etaArms, PairXP.etaHoisted });
}

test "L6 N13x over Payload and N13r: a match on a switch of tags meets the payloads in the branches and the switch of the payloads" {
    try expectJoin(&.{ .bool_, .i64, .ab, .ab, .i64 }, .i64, &.{ PairXP.caseOfCase, PairXP.payloadsOfTags, PairXP.chosen });
}

// L6 for the parity normal form (N15d, N13y; op-over-switch design 8 and
// 10): each term and the term each rule makes of it, built with the rules
// off, reach one normal form under the driver. The row is not the root, so
// its parameters keep their flattened order, and the pairs do not reorder
// them.
fn joinNot(f: *Fixture, a: Ref) TestError!Ref {
    return f.b.call(.bool_, .not, &.{a});
}

fn joinEq(f: *Fixture, a: Ref, b: Ref) TestError!Ref {
    return f.b.call(.bool_, .is_eq, &.{ a, b });
}

// N15d and N13t, over `a`, `b`, `c`: `!(a == (b and c))` and
// `a == (!b or !c)`.
const PairDT = struct {
    fn negated(f: *Fixture) TestError!Ref {
        return joinNot(f, try joinEq(f, jp(0), try joinConnective(f, .and_, jp(1), jp(2))));
    }
    fn dual(f: *Fixture) TestError!Ref {
        return joinEq(f, jp(0), try joinConnective(f, .or_, try joinNot(f, jp(1)), try joinNot(f, jp(2))));
    }
    fn pushed(f: *Fixture) TestError!Ref {
        return joinNot(f, try joinEq(f, jp(0), try joinNot(f, try joinConnective(f, .or_, try joinNot(f, jp(1)), try joinNot(f, jp(2))))));
    }
};

// N15d and N13s with N13i, over `a`, `b`, `x`, `y`: a switch on `a == b`
// and one on `a == !b` with the arms swapped.
const PairDS = struct {
    fn plain(f: *Fixture) TestError!Ref {
        return boolSwitch(f, try joinEq(f, jp(0), jp(1)), jp(2), jp(3), try f.types.intTy(.i64));
    }
    fn negated(f: *Fixture) TestError!Ref {
        return boolSwitch(f, try joinEq(f, jp(0), try joinNot(f, jp(1))), jp(3), jp(2), try f.types.intTy(.i64));
    }
    fn outer(f: *Fixture) TestError!Ref {
        return boolSwitch(f, try joinNot(f, try joinEq(f, jp(0), jp(1))), jp(3), jp(2), try f.types.intTy(.i64));
    }
};

// N15d and N13p, over `a`, `b`: `(a and True) == b`, `a == b`, `(b == True) == a`.
const PairDP = struct {
    fn literal(f: *Fixture) TestError!Ref {
        return joinEq(f, try joinConnective(f, .and_, jp(0), try f.b.litBool(true)), jp(1));
    }
    fn plain(f: *Fixture) TestError!Ref {
        return joinEq(f, jp(0), jp(1));
    }
    fn chained(f: *Fixture) TestError!Ref {
        return joinEq(f, jp(0), try joinEq(f, jp(1), try f.b.litBool(true)));
    }
};

// N15d and N13d, over `a`, `b`, `c`: `if a { c } else { a == b }`, the
// operand decided in the arm, and the arm written as `!b`.
const PairDD = struct {
    fn tested(f: *Fixture) TestError!Ref {
        return boolSwitch(f, jp(0), try joinEq(f, jp(0), jp(1)), jp(2), try f.types.boolTy());
    }
    fn decided(f: *Fixture) TestError!Ref {
        return boolSwitch(f, jp(0), try joinNot(f, jp(1)), jp(2), try f.types.boolTy());
    }
};

// N15d and N15b, over `a`, `b`, `c`, `d`: `(a and (b and c)) == d` and
// `((a and b) and c) == d`.
const PairDB = struct {
    fn right(f: *Fixture) TestError!Ref {
        return joinEq(f, try joinConnective(f, .and_, jp(0), try joinConnective(f, .and_, jp(1), jp(2))), jp(3));
    }
    fn left(f: *Fixture) TestError!Ref {
        return joinEq(f, try joinConnective(f, .and_, try joinConnective(f, .and_, jp(0), jp(1)), jp(2)), jp(3));
    }
};

// N13y and N15d, over `c`, `y`: `if c { y } else { !y }`, `c == y`, and
// `if c { !y } else { y }` against `!(c == y)`.
const PairY = struct {
    fn switched(f: *Fixture) TestError!Ref {
        return boolSwitch(f, jp(0), try joinNot(f, jp(1)), jp(1), try f.types.boolTy());
    }
    fn chain(f: *Fixture) TestError!Ref {
        return joinEq(f, jp(0), jp(1));
    }
    fn swapped(f: *Fixture) TestError!Ref {
        return boolSwitch(f, jp(0), jp(1), try joinNot(f, jp(1)), try f.types.boolTy());
    }
    fn negated(f: *Fixture) TestError!Ref {
        return joinNot(f, try joinEq(f, jp(0), jp(1)));
    }
};

// Q16, N15d with N13o: `==` over a switch that N13o makes an `And`, over
// `c`, `p`, `q`: `(if c { p } else { False }) == q` and `(c and p) == q`.
const PairDO = struct {
    fn switched(f: *Fixture) TestError!Ref {
        return joinEq(f, try boolSwitch(f, jp(0), try f.b.litBool(false), jp(1), try f.types.boolTy()), jp(2));
    }
    fn connective(f: *Fixture) TestError!Ref {
        return joinEq(f, try joinConnective(f, .and_, jp(0), jp(1)), jp(2));
    }
};

test "L6 N15d and N13t: a negated chain over an And and the chain over its dual have one normal form" {
    try expectJoin(&.{ .bool_, .bool_, .bool_ }, .bool_, &.{ PairDT.negated, PairDT.dual, PairDT.pushed });
}

test "L6 N15d and N13s: switches on a == b and on a == !b with the arms swapped have one normal form" {
    try expectJoin(&.{ .bool_, .bool_, .i64, .i64 }, .i64, &.{ PairDS.plain, PairDS.negated, PairDS.outer });
}

test "L6 N15d and N13p: a chain over And(a, True), over a, and over b == True have one normal form" {
    try expectJoin(&.{ .bool_, .bool_ }, .bool_, &.{ PairDP.plain, PairDP.literal, PairDP.chained });
}

test "L6 N15d and N13d: a chain over an operand its arm decided and the decided form have one normal form" {
    try expectJoin(&.{ .bool_, .bool_, .bool_ }, .bool_, &.{ PairDD.tested, PairDD.decided });
}

test "L6 N15d and N15b: a chain over an And in two groupings has one normal form" {
    try expectJoin(&.{ .bool_, .bool_, .bool_, .bool_ }, .bool_, &.{ PairDB.right, PairDB.left });
}

test "L6 N13y and N15d: a switch whose arms are a value and its negation and the chain have one normal form, in both arm orders" {
    try expectJoin(&.{ .bool_, .bool_ }, .bool_, &.{ PairY.chain, PairY.switched });
    try expectJoin(&.{ .bool_, .bool_ }, .bool_, &.{ PairY.negated, PairY.swapped });
}

test "L6 N15d and N13o (Q16): a chain over a switch that N13o makes an And and over the And have one normal form" {
    try expectJoin(&.{ .bool_, .bool_, .bool_ }, .bool_, &.{ PairDO.connective, PairDO.switched });
}

// The N13s tie-break with literal leaves (opswitch design 15.5), over `u`,
// a `[A(I64), B]`, and `z`: `S = match u { A => True, B => z }` keeps and
// its negation `S' = match u { A => False, B => !z }` flips.
fn tieS(f: *Fixture) TestError!Ref {
    return abSwitch(f, jp(0), try f.b.litBool(true), jp(1), try f.types.boolTy());
}

fn tieSNeg(f: *Fixture) TestError!Ref {
    return abSwitch(f, jp(0), try f.b.litBool(false), try joinNot(f, jp(1)), try f.types.boolTy());
}

// `T = match u { A => True, B => False }` and its negation.
fn tieT(f: *Fixture) TestError!Ref {
    return abSwitch(f, jp(0), try f.b.litBool(true), try f.b.litBool(false), try f.types.boolTy());
}

fn tieTNeg(f: *Fixture) TestError!Ref {
    return abSwitch(f, jp(0), try f.b.litBool(false), try f.b.litBool(true), try f.types.boolTy());
}

// P2, N13s and N13t, over `u`, `z`, `c`, `p`, `q`: `if S or !c { p } else
// { q }` and `if S' and c { q } else { p }`.
const PairP2 = struct {
    fn disjunction(f: *Fixture) TestError!Ref {
        const t = try joinConnective(f, .or_, try tieS(f), try joinNot(f, jp(2)));
        return boolSwitch(f, t, jp(4), jp(3), try f.types.intTy(.i64));
    }
    fn conjunction(f: *Fixture) TestError!Ref {
        const t = try joinConnective(f, .and_, try tieSNeg(f), jp(2));
        return boolSwitch(f, t, jp(3), jp(4), try f.types.intTy(.i64));
    }
};

// P2a: P2 with `T`, whose leaves are all literals, in place of `S`.
const PairP2a = struct {
    fn disjunction(f: *Fixture) TestError!Ref {
        const t = try joinConnective(f, .or_, try tieT(f), try joinNot(f, jp(2)));
        return boolSwitch(f, t, jp(4), jp(3), try f.types.intTy(.i64));
    }
    fn conjunction(f: *Fixture) TestError!Ref {
        const t = try joinConnective(f, .and_, try tieTNeg(f), jp(2));
        return boolSwitch(f, t, jp(3), jp(4), try f.types.intTy(.i64));
    }
};

// P4, N15d step 6, over `u`, `z`: `S == S'` and `False`.
const PairP4 = struct {
    fn chain(f: *Fixture) TestError!Ref {
        return joinEq(f, try tieS(f), try tieSNeg(f));
    }
    fn literal(f: *Fixture) TestError!Ref {
        return f.b.litBool(false);
    }
};

// P5, N13y and N15d, over `u`, `z`, `c`: `if c { S' } else { S }` and
// `c != S`.
const PairP5 = struct {
    fn switched(f: *Fixture) TestError!Ref {
        return boolSwitch(f, jp(2), try tieS(f), try tieSNeg(f), try f.types.boolTy());
    }
    fn chain(f: *Fixture) TestError!Ref {
        return joinNot(f, try joinEq(f, jp(2), try tieS(f)));
    }
};

// P8, N13v and N15d step 4, over `u`, `x`: `(match u { A => !x, B => True })
// == x`, the chain in each arm, and the folded match.
const PairP8 = struct {
    fn outer(f: *Fixture) TestError!Ref {
        const m = try abSwitch(f, jp(0), try joinNot(f, jp(1)), try f.b.litBool(true), try f.types.boolTy());
        return joinEq(f, m, jp(1));
    }
    fn inArms(f: *Fixture) TestError!Ref {
        const a = try joinEq(f, try joinNot(f, jp(1)), jp(1));
        const b = try joinEq(f, try f.b.litBool(true), jp(1));
        return abSwitch(f, jp(0), a, b, try f.types.boolTy());
    }
    fn folded(f: *Fixture) TestError!Ref {
        return abSwitch(f, jp(0), try f.b.litBool(false), jp(1), try f.types.boolTy());
    }
};

// P6, N13y's N13n mirror and N15d, over `x`, `u`, `z`: `if x == 3 { S' }
// else { S }`, a literal switch after N13n, and `(x == 3) != S`.
const PairP6 = struct {
    fn three(f: *Fixture) TestError!Ref {
        return f.b.litInt(try f.types.intTy(.i64), 3);
    }
    fn switched(f: *Fixture) TestError!Ref {
        const t = try f.b.call(.i64, .is_eq, &.{ jp(2), try three(f) });
        return boolSwitch(f, t, try tieS(f), try tieSNeg(f), try f.types.boolTy());
    }
    fn chain(f: *Fixture) TestError!Ref {
        const t = try f.b.call(.i64, .is_eq, &.{ jp(2), try three(f) });
        return joinNot(f, try joinEq(f, t, try tieS(f)));
    }
};

test "L6 N13y's N13n mirror and N15d (P6): an if on x == k whose arms are a mixed-literal switch and its negation meets the negated chain" {
    try expectJoin(&.{ .ab, .bool_, .i64 }, .bool_, &.{ PairP6.chain, PairP6.switched });
}

test "L6 N13s tie-break and N13t (P2): an Or with a mixed-literal switch and the And over its negation with the arms swapped have one normal form" {
    try expectJoin(&.{ .ab, .bool_, .bool_, .i64, .i64 }, .i64, &.{ PairP2.disjunction, PairP2.conjunction });
}

test "L6 N13s tie-break and N13t (P2a): the same with a switch whose arms are all literals" {
    try expectJoin(&.{ .ab, .bool_, .bool_, .i64, .i64 }, .i64, &.{ PairP2a.disjunction, PairP2a.conjunction });
}

test "L6 N13s tie-break and N15d (P4): a chain of a mixed-literal switch and its negation is False" {
    try expectJoin(&.{ .ab, .bool_ }, .bool_, &.{ PairP4.literal, PairP4.chain });
}

test "L6 N13s tie-break, N13y and N15d (P5): an if whose arms are a mixed-literal switch and its negation meets the negated chain" {
    try expectJoin(&.{ .ab, .bool_, .bool_ }, .bool_, &.{ PairP5.chain, PairP5.switched });
}

test "L6 N13s tie-break, N13v and N15d (P8): a chain over a match with a literal arm, the chain in each arm and the folded match have one normal form" {
    try expectJoin(&.{ .ab, .bool_ }, .bool_, &.{ PairP8.folded, PairP8.outer, PairP8.inArms });
}

// N13v and N13q, over `u`, `b`, `x`, `y`, `z`:
// `if (match u { A => b, B => x }) <= b { y } else { z }`.
const PairVQ = struct {
    fn chosen(f: *Fixture) TestError!Ref {
        return abSwitch(f, jp(0), jp(1), jp(2), try f.types.intTy(.i64));
    }
    fn peak(f: *Fixture) TestError!Ref {
        const t = try f.b.call(.i64, .is_lte, &.{ try chosen(f), jp(1) });
        return boolSwitch(f, t, jp(4), jp(3), try f.types.intTy(.i64));
    }
    fn flipped(f: *Fixture) TestError!Ref {
        const t = try f.b.call(.i64, .is_lt, &.{ jp(1), try chosen(f) });
        return boolSwitch(f, t, jp(3), jp(4), try f.types.intTy(.i64));
    }
    fn sunk(f: *Fixture) TestError!Ref {
        const t = try abSwitch(f, jp(0), try f.b.litBool(true), try f.b.call(.i64, .is_lte, &.{ jp(2), jp(1) }), try f.types.boolTy());
        return boolSwitch(f, t, jp(4), jp(3), try f.types.intTy(.i64));
    }
};

test "L6 N13v and N13q: is_lte over a switch, the flipped comparison and the sunk form have one normal form" {
    try expectJoin(&.{ .ab, .i64, .i64, .i64, .i64 }, .i64, &.{ PairVQ.peak, PairVQ.flipped, PairVQ.sunk });
}

// C (opswitch design 16.5), a test fact decides N13t's negation of its ref.
// N13q, over `a`, `b`, `z`, `w`: `if b < a { a <= b or z } else { w }`, the
// arm decided, and the test written as `a <= b` with the arms swapped (N13s).
const PairCQ = struct {
    fn arm(f: *Fixture) TestError!Ref {
        return joinConnective(f, .or_, try f.b.call(.i64, .is_lte, &.{ jp(0), jp(1) }), jp(2));
    }
    fn tested(f: *Fixture) TestError!Ref {
        return boolSwitch(f, try f.b.call(.i64, .is_lt, &.{ jp(1), jp(0) }), jp(3), try arm(f), try f.types.boolTy());
    }
    fn decided(f: *Fixture) TestError!Ref {
        return boolSwitch(f, try f.b.call(.i64, .is_lt, &.{ jp(1), jp(0) }), jp(3), jp(2), try f.types.boolTy());
    }
    fn flipped(f: *Fixture) TestError!Ref {
        return boolSwitch(f, try f.b.call(.i64, .is_lte, &.{ jp(0), jp(1) }), try arm(f), jp(3), try f.types.boolTy());
    }
};

// N13t, over `p`, `q`, `x`, `y`, `w`: `if p and q { if !p or !q { x } else
// { y } } else { w }`, the inner test written as `!(p and q)`, and the arm
// decided.
const PairCT = struct {
    fn both(f: *Fixture) TestError!Ref {
        return joinConnective(f, .and_, jp(0), jp(1));
    }
    fn dual(f: *Fixture) TestError!Ref {
        const inner = try boolSwitch(f, try joinConnective(f, .or_, try joinNot(f, jp(0)), try joinNot(f, jp(1))), jp(3), jp(2), try f.types.intTy(.i64));
        return boolSwitch(f, try both(f), jp(4), inner, try f.types.intTy(.i64));
    }
    fn negated(f: *Fixture) TestError!Ref {
        const inner = try boolSwitch(f, try joinNot(f, try both(f)), jp(3), jp(2), try f.types.intTy(.i64));
        return boolSwitch(f, try both(f), jp(4), inner, try f.types.intTy(.i64));
    }
    fn decided(f: *Fixture) TestError!Ref {
        return boolSwitch(f, try both(f), jp(4), jp(3), try f.types.intTy(.i64));
    }
};

// A and C with N15d (R1), over `a` to `e`, `z`: `if b < a { d < c and (x
// == z) } else { z }` with `x = a <= b or c <= d or e < a`, and the same
// with the chain's operand folded by hand, `e < a`.
const PairR1 = struct {
    fn x(f: *Fixture) TestError!Ref {
        const inner = try joinConnective(f, .or_, try f.b.call(.i64, .is_lte, &.{ jp(2), jp(3) }), try f.b.call(.i64, .is_lt, &.{ jp(4), jp(0) }));
        return joinConnective(f, .or_, try f.b.call(.i64, .is_lte, &.{ jp(0), jp(1) }), inner);
    }
    fn armOf(f: *Fixture, operand: Ref) TestError!Ref {
        const arm = try joinConnective(f, .and_, try f.b.call(.i64, .is_lt, &.{ jp(3), jp(2) }), try joinEq(f, operand, jp(5)));
        return boolSwitch(f, try f.b.call(.i64, .is_lt, &.{ jp(1), jp(0) }), jp(5), arm, try f.types.boolTy());
    }
    fn written(f: *Fixture) TestError!Ref {
        return armOf(f, try x(f));
    }
    fn folded(f: *Fixture) TestError!Ref {
        return armOf(f, try f.b.call(.i64, .is_lt, &.{ jp(4), jp(0) }));
    }
};

test "L6 C and N13q: an arm that reads the flipped comparison of its test, the decided arm and the flipped test have one normal form" {
    try expectJoin(&.{ .i64, .i64, .bool_, .bool_ }, .bool_, &.{ PairCQ.decided, PairCQ.tested, PairCQ.flipped });
}

test "L6 C and N13t: an arm that tests the dual of its And test, the negated And and the decided arm have one normal form" {
    try expectJoin(&.{ .bool_, .bool_, .i64, .i64, .i64 }, .i64, &.{ PairCT.decided, PairCT.dual, PairCT.negated });
}

test "L6 A, C and N15d (R1): a chain over an operand two of whose comparisons an arm decides meets the chain over the folded operand" {
    try expectJoin(&.{ .i64, .i64, .i64, .i64, .i64, .bool_ }, .bool_, &.{ PairR1.folded, PairR1.written });
}

// M1' of N13v's N7d mirror (opswitch design 17), case (a), over `d`, `c`,
// `p`, `q`: `(if d and c { p } else { q }) and c`, the in-arms print
// `if d { (if c p else q) and c } else { q and c }` sunk by hand, and the
// nested print `(if d { if c p else q } else q) and c`.
const PairM1 = struct {
    fn left(f: *Fixture) TestError!Ref {
        const sw = try boolSwitch(f, try joinConnective(f, .and_, jp(0), jp(1)), jp(3), jp(2), try f.types.boolTy());
        return joinConnective(f, .and_, sw, jp(1));
    }
    fn right(f: *Fixture) TestError!Ref {
        return boolSwitch(f, jp(0), try joinConnective(f, .and_, jp(3), jp(1)), try joinConnective(f, .and_, jp(1), jp(2)), try f.types.boolTy());
    }
    fn nested(f: *Fixture) TestError!Ref {
        const inner = try boolSwitch(f, jp(1), jp(3), jp(2), try f.types.boolTy());
        const sw = try boolSwitch(f, jp(0), jp(3), inner, try f.types.boolTy());
        return joinConnective(f, .and_, sw, jp(1));
    }
};

test "L6 M1' of N13v's N7d mirror and N7d: an And over an if on an and, the And in each branch and the nested if have one normal form" {
    try expectJoin(&.{ .bool_, .bool_, .bool_, .bool_ }, .bool_, &.{ PairM1.right, PairM1.left, PairM1.nested });
}
