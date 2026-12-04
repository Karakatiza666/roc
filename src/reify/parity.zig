//! Parity chains (normal-form 3.15, N15d): what a canonical `Bool.is_eq`
//! chain is. The builder's chain constructor and the measure's
//! `negated_parity_operands` and `unsorted_parity` components read it from
//! here, so the rule lowers exactly what the measure counts.
//!
//! A chain is a `Prim` of `Bool.is_eq` with two or more operands. Its value
//! is the parity of the operands: `True` when an even number of them are
//! `False`. An operand of a canonical chain is no chain, no `Bool` literal,
//! no `Bool.not`, and no value that N13s flips as a scrutinee
//! (`polarity.flips`). The operands are in the order of `Key`.

const std = @import("std");
const ir = @import("ir.zig");
const types_mod = @import("types.zig");
const prims = @import("prims.zig");
const polarity = @import("polarity.zig");

const Allocator = std.mem.Allocator;
const Ref = ir.Ref;
const NodeId = ir.NodeId;

/// Whether `ref` is output 0 of a `Bool.is_eq` node.
pub fn isChain(store: *const ir.Store, ref: Ref) bool {
    if (ref.kind != .node or ref.output != 0) return false;
    const n = store.node(ref.nodeId());
    return n.op == .prim and isChainPrim(n.payload);
}

/// Whether the `Prim` payload `payload` is `Bool.is_eq`.
pub fn isChainPrim(payload: u32) bool {
    const p = prims.lookup(ir.PrimId.of(payload)) orelse return false;
    return p.owner == .bool_ and p.method == .is_eq;
}

/// Whether `ref` is a `Bool.not` node.
pub fn isNot(store: *const ir.Store, ref: Ref) bool {
    if (ref.kind != .node) return false;
    const n = store.node(ref.nodeId());
    if (n.op != .prim) return false;
    const p = prims.lookup(ir.PrimId.of(n.payload)) orelse return false;
    return p.owner == .bool_ and p.method == .not;
}

/// Whether a chain operand is in the wrong polarity: a `Bool.not`, or a
/// value N13s flips as a scrutinee. The chain constructor takes its
/// negation and toggles the chain's polarity (`negated_parity_operands`).
pub fn operandFlips(store: *const ir.Store, types: *const types_mod.Types, ref: Ref) bool {
    return isNot(store, ref) or polarity.flips(store, types, ref);
}

/// The sort key of a chain operand (normal-form 3.15). Root parameters come
/// first, in parameter order; every other operand follows, by the content
/// digest of its term.
pub const Key = struct {
    class: enum(u1) { root_param, other },
    value: u64,

    /// Whether `a` sorts before `b`. Equal keys keep their order.
    pub fn lessThan(a: Key, b: Key) bool {
        if (a.class != b.class) return @backingInt(a.class) < @backingInt(b.class);
        return a.value < b.value;
    }

    pub fn eql(a: Key, b: Key) bool {
        return a.class == b.class and a.value == b.value;
    }
};

/// The keys of chain operands in one row. `root` says whether the row is
/// the root row (`Row.fixed_params`), whose parameters are named by their
/// position. The digest names no node id and no region id; it names every
/// other parameter by its kind only, and a type not at all, so it does not
/// change when unrelated code changes. Equal digests are a tie, which keeps
/// the written order (N8f numbers the parameters of other rows in
/// first-read order, so an order by their number would change that order).
pub const Keys = struct {
    gpa: Allocator,
    store: *const ir.Store,
    types: *const types_mod.Types,
    root: bool,
    memo: std.AutoHashMapUnmanaged(u32, u64) = .empty,

    pub fn deinit(self: *Keys) void {
        self.memo.deinit(self.gpa);
    }

    /// The key of operand `ref`.
    pub fn key(self: *Keys, ref: Ref) Allocator.Error!Key {
        if (ref.kind == .row_param and self.root) return .{ .class = .root_param, .value = ref.output };
        return .{ .class = .other, .value = try self.digest(ref) };
    }

    fn digest(self: *Keys, ref: Ref) Allocator.Error!u64 {
        var h = std.hash.Wyhash.init(0);
        switch (ref.kind) {
            .row_param => if (self.root) {
                h.update("root parameter");
                h.update(std.mem.asBytes(&@as(u32, ref.output)));
            } else h.update("row parameter"),
            .region_param => h.update("region parameter"),
            .input => h.update("input"),
            .node => {
                const n = try self.nodeDigest(ref.nodeId());
                h.update(std.mem.asBytes(&n));
                h.update(std.mem.asBytes(&@as(u32, ref.output)));
            },
        }
        return h.final();
    }

    fn nodeDigest(self: *Keys, id: NodeId) Allocator.Error!u64 {
        if (self.memo.get(id.index())) |d| return d;
        const nd = self.store.node(id);
        var h = std.hash.Wyhash.init(1);
        h.update(@tagName(nd.op));
        switch (nd.op) {
            .prim => if (prims.lookup(ir.PrimId.of(nd.payload))) |p| {
                h.update(@tagName(p.owner));
                h.update(@tagName(p.method));
            } else h.update("named"),
            .lit => switch (self.store.lit(ir.LitId.of(nd.payload)).value) {
                .bool_ => |v| h.update(std.mem.asBytes(&v)),
                .int => |v| h.update(std.mem.asBytes(&v)),
                .float => |v| h.update(std.mem.asBytes(&v)),
                .dec => |v| h.update(std.mem.asBytes(&v)),
                .str => |s| h.update(self.store.byteSlice(s)),
                .bytes, .numeral => {},
            },
            .field, .index, .switch_ => h.update(std.mem.asBytes(&nd.payload)),
            .tag, .payload => h.update(self.types.nameText(types_mod.NameId.of(nd.payload))),
            .crash, .derived, .record, .tuple, .list, .wrap, .closure, .elem, .opt_field, .unwrap, .call, .and_, .or_, .for_range, .for_list, .loop, .lambda, .apply => {},
        }
        for (self.store.refSlice(nd.args)) |a| {
            const d = try self.digest(a);
            h.update(std.mem.asBytes(&d));
        }
        for (self.store.regionSlice(nd.regions)) |r| {
            const reg = self.store.region(r);
            h.update(@tagName(reg.kind));
            h.update(@tagName(reg.end.kind));
            for (self.store.refSlice(reg.end.refs)) |a| {
                const d = try self.digest(a);
                h.update(std.mem.asBytes(&d));
            }
        }
        const d = h.final();
        try self.memo.put(self.gpa, id.index(), d);
        return d;
    }
};

/// The pairs of operands out of key order: `i < j` with the key of
/// `operands[j]` before the key of `operands[i]` (`unsorted_parity`).
pub fn unsortedPairs(keys: *Keys, operands: []const Ref) Allocator.Error!u64 {
    var n: u64 = 0;
    for (operands, 0..) |a, i| {
        const ka = try keys.key(a);
        for (operands[i + 1 ..]) |b| n += @intFromBool((try keys.key(b)).lessThan(ka));
    }
    return n;
}

/// Put `operands` in key order, in place: a stable sort by key, then, in
/// each run of equal keys, equal operands side by side in the order they
/// first occur, so the cancellation sees them as neighbours.
pub fn sort(keys: *Keys, operands: []Ref) Allocator.Error!void {
    const ks = try keys.gpa.alloc(Key, operands.len);
    defer keys.gpa.free(ks);
    for (operands, ks) |o, *k| k.* = try keys.key(o);
    // Insertion sort: stable, and chains are short.
    var i: usize = 1;
    while (i < operands.len) : (i += 1) {
        var j = i;
        while (j > 0 and ks[j].lessThan(ks[j - 1])) : (j -= 1) {
            std.mem.swap(Key, &ks[j], &ks[j - 1]);
            std.mem.swap(Ref, &operands[j], &operands[j - 1]);
        }
    }
    var start: usize = 0;
    while (start < operands.len) {
        var end = start + 1;
        while (end < operands.len and ks[end].eql(ks[start])) end += 1;
        // Group equal operands of the run at their first occurrence.
        var at = start;
        while (at < end) {
            const v = operands[at];
            var group_end = at + 1;
            var k = at + 1;
            while (k < end) : (k += 1) {
                if (operands[k] != v) continue;
                var m = k;
                while (m > group_end) : (m -= 1) std.mem.swap(Ref, &operands[m], &operands[m - 1]);
                group_end += 1;
            }
            at = group_end;
        }
        start = end;
    }
}

const testing = std.testing;

test "a stable sort by key puts equal operands of one tie side by side" {
    var store = ir.Store.init(testing.allocator);
    defer store.deinit();
    var types = types_mod.Types.init(testing.allocator);
    defer types.deinit();
    var keys: Keys = .{ .gpa = testing.allocator, .store = &store, .types = &types, .root = false };
    defer keys.deinit();
    // Parameters of a row other than the root tie on their key.
    var ops = [_]Ref{ Ref.rowParam(1), Ref.rowParam(0), Ref.rowParam(1), Ref.rowParam(0) };
    try sort(&keys, &ops);
    try testing.expectEqualSlices(Ref, &.{ Ref.rowParam(1), Ref.rowParam(1), Ref.rowParam(0), Ref.rowParam(0) }, &ops);
    try testing.expectEqual(@as(u64, 0), try unsortedPairs(&keys, &ops));
    keys.root = true;
    try sort(&keys, &ops);
    try testing.expectEqualSlices(Ref, &.{ Ref.rowParam(0), Ref.rowParam(0), Ref.rowParam(1), Ref.rowParam(1) }, &ops);
}
