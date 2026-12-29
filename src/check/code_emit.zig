//! The normal form built as the `Code` value `Builtin.roc` declares (I8).
//!
//! The emitter builds each value as a description tree (`Tree`), which the
//! description step of compile-time evaluation writes into the module's
//! `ConstStore` as an image (design.md "Stored Images") through a `Sink`:
//! the check stage commits no layout, so it writes no image itself.
//!
//! A site's value is `Code`'s backing, `{ graph, site, version }`. The graph
//! holds the rows the site's root reaches through `Call` and `Closure`, root
//! first, and each row holds only what its ends reach. The nominals of the
//! value are transparent (`:=`), so the emitter writes bare tags and records,
//! and a record's fields in label order, which is the order a constant record
//! is restored in.
//!
//! Rows and nodes are numbered canonically (N9, `reify.number`): a row's
//! nodes in the post-order of a walk from its body's end, and a region's
//! nodes in that order. The walk numbers a node's arguments before it, so
//! every `Val` names a node with a smaller index than its reader, or a
//! parameter.

const std = @import("std");
const collections = @import("collections");
const reify = @import("reify");
const const_store = @import("const_store.zig");
const checked_artifact = @import("checked_artifact.zig");
const canonical_names = @import("canonical_names.zig");

const Allocator = std.mem.Allocator;
const ConstNodeId = const_store.ConstNodeId;
const ir = reify.ir;
const types_mod = reify.types;
const NodeId = ir.NodeId;
const RegionId = ir.RegionId;
const RowId = ir.RowId;
const Ref = ir.Ref;
const TyId = ir.TyId;

/// The normal-form version a `Code` value carries (I11): the rules, the
/// speculatable list and the builtin table change only with it.
pub const version: u32 = reify.normal_form_version;

/// A node of a `Tree`.
pub const TreeId = enum(u32) { _ };

/// The `Code` values of one description step, before they are images: tags,
/// records, lists, strings, byte lists and numbers. A record holds its
/// fields in label order. A node can be a part of many values, which share
/// it: the image of each value holds it once (`ImageGraph`'s equal
/// allocations).
pub const Tree = struct {
    gpa: Allocator,
    nodes: std.ArrayList(Node) = .empty,
    children: std.ArrayList(TreeId) = .empty,
    bytes: std.ArrayList(u8) = .empty,

    /// A run of `children` or of `bytes`.
    pub const Span = struct { start: u32, len: u32 };

    pub const Node = union(enum) {
        /// A tag by its name (in `bytes`) and its payloads.
        tag: struct { name: Span, payloads: Span },
        /// A record's fields, in label order.
        record: Span,
        list: Span,
        /// A `Str`'s bytes.
        str: Span,
        /// A `List(U8)`'s bytes.
        bytes: Span,
        scalar: const_store.ConstScalar,
    };

    pub fn init(gpa: Allocator) Tree {
        return .{ .gpa = gpa };
    }

    pub fn deinit(self: *Tree) void {
        self.nodes.deinit(self.gpa);
        self.children.deinit(self.gpa);
        self.bytes.deinit(self.gpa);
    }

    pub fn get(self: *const Tree, id: TreeId) Node {
        return self.nodes.items[@backingInt(id)];
    }

    pub fn childSlice(self: *const Tree, span: Span) []const TreeId {
        return self.children.items[span.start..][0..span.len];
    }

    pub fn byteSlice(self: *const Tree, span: Span) []const u8 {
        return self.bytes.items[span.start..][0..span.len];
    }

    fn add(self: *Tree, node: Node) Allocator.Error!TreeId {
        const id: TreeId = @fromBackingInt(std.math.cast(u32, self.nodes.items.len) orelse return error.OutOfMemory);
        try self.nodes.append(self.gpa, node);
        return id;
    }

    fn addChildren(self: *Tree, ids: []const TreeId) Allocator.Error!Span {
        const start = std.math.cast(u32, self.children.items.len) orelse return error.OutOfMemory;
        try self.children.appendSlice(self.gpa, ids);
        return .{ .start = start, .len = @intCast(ids.len) };
    }

    fn addBytes(self: *Tree, text: []const u8) Allocator.Error!Span {
        const start = std.math.cast(u32, self.bytes.items.len) orelse return error.OutOfMemory;
        try self.bytes.appendSlice(self.gpa, text);
        return .{ .start = start, .len = @intCast(text.len) };
    }

    pub fn tag(self: *Tree, name: []const u8, payloads: []const TreeId) Allocator.Error!TreeId {
        return self.add(.{ .tag = .{ .name = try self.addBytes(name), .payloads = try self.addChildren(payloads) } });
    }

    pub fn record(self: *Tree, fields: []const TreeId) Allocator.Error!TreeId {
        return self.add(.{ .record = try self.addChildren(fields) });
    }

    pub fn list(self: *Tree, items: []const TreeId) Allocator.Error!TreeId {
        return self.add(.{ .list = try self.addChildren(items) });
    }

    pub fn str(self: *Tree, text: []const u8) Allocator.Error!TreeId {
        return self.add(.{ .str = try self.addBytes(text) });
    }

    pub fn byteList(self: *Tree, data: []const u8) Allocator.Error!TreeId {
        return self.add(.{ .bytes = try self.addBytes(data) });
    }

    pub fn scalar(self: *Tree, value: const_store.ConstScalar) Allocator.Error!TreeId {
        return self.add(.{ .scalar = value });
    }

    /// A `Code.PrimId` or a `Code.TypeId`, whose backing is `{ bits : U128 }`.
    pub fn identity(self: *Tree, bits: u128) Allocator.Error!TreeId {
        return self.record(&.{try self.scalar(.{ .u128 = bits })});
    }
};

/// The checked type a `Code` value has where it is read: `ty` of the store
/// `types`, whose names are in `names`. The value is the backing of the
/// nominal this type names.
pub const ValueType = struct {
    types: checked_artifact.CheckedTypeStoreView,
    names: *const canonical_names.CanonicalNameStore,
    ty: checked_artifact.CheckedTypeId,
};

/// Where the description step writes each `Code` value: the values are
/// built in `tree`, and `write` gives the value `root` of the tree, at its
/// type, its node of the module's `ConstStore`, which holds it as an image
/// (`code_descriptions.ImageStage`).
pub const Sink = struct {
    context: *anyopaque,
    tree: *Tree,
    write_fn: *const fn (context: *anyopaque, root: TreeId, at: ValueType) Allocator.Error!ConstNodeId,

    pub fn write(self: Sink, root: TreeId, at: ValueType) Allocator.Error!ConstNodeId {
        return self.write_fn(self.context, root, at);
    }
};

/// A sink that keeps each value as its tree node, for a walk whose values
/// nothing reads as images: the walks of tests and fuzzers. The node it
/// gives a value is the value's index.
pub const TreeSink = struct {
    gpa: Allocator,
    tree: Tree,
    roots: std.ArrayList(TreeId) = .empty,

    pub fn init(gpa: Allocator) TreeSink {
        return .{ .gpa = gpa, .tree = Tree.init(gpa) };
    }

    pub fn deinit(self: *TreeSink) void {
        self.tree.deinit();
        self.roots.deinit(self.gpa);
    }

    pub fn sink(self: *TreeSink) Sink {
        return .{ .context = self, .tree = &self.tree, .write_fn = write };
    }

    fn write(context: *anyopaque, value: TreeId, _: ValueType) Allocator.Error!ConstNodeId {
        const self: *TreeSink = @ptrCast(@alignCast(context));
        try self.roots.append(self.gpa, value);
        return @fromBackingInt(@as(u32, @intCast(self.roots.items.len - 1)));
    }

    /// The tree node of the value `node`.
    pub fn root(self: *const TreeSink, node: ConstNodeId) TreeId {
        return self.roots.items[@backingInt(node)];
    }

    /// The fields of the record value `node`, in label order.
    pub fn fields(self: *const TreeSink, node: ConstNodeId) []const TreeId {
        return self.tree.childSlice(self.tree.get(self.root(node)).record);
    }
};

/// Writes the `Code` values of one module's sites, which share one tree and
/// one type table.
pub const Emitter = struct {
    gpa: Allocator,
    out: *Tree,
    store: *const ir.Store,
    types: *const types_mod.Types,
    /// Per node: its index in its row's numbering, while that row is written.
    index: []u32,
    /// Per region of the row being written: its nodes, in numbering order.
    region_nodes: collections.DenseMapUnmanaged(RegionId, std.ArrayList(NodeId)) = .empty,
    ty_cache: collections.DenseMapUnmanaged(TyId, TreeId) = .empty,
    str_cache: std.StringHashMapUnmanaged(TreeId) = .empty,
    /// Per row of the site being written: its index in the graph.
    row_index: collections.DenseMapUnmanaged(RowId, u32) = .empty,
    /// The input slots the root of the graph last written reads, in slot
    /// order (N18d). `Input(k)` reads `slot_order[k]`.
    slot_order: []ir.SlotId = &.{},

    /// An emitter over `store`, whose rows are in their normal form.
    pub fn init(gpa: Allocator, out: *Tree, store: *const ir.Store, types: *const types_mod.Types) Allocator.Error!Emitter {
        const index = try gpa.alloc(u32, store.nodeCount());
        @memset(index, std.math.maxInt(u32));
        return .{ .gpa = gpa, .out = out, .store = store, .types = types, .index = index };
    }

    pub fn deinit(self: *Emitter) void {
        self.clearRegions();
        self.region_nodes.deinit(self.gpa);
        self.gpa.free(self.index);
        self.ty_cache.deinit(self.gpa);
        var keys = self.str_cache.keyIterator();
        while (keys.next()) |k| self.gpa.free(k.*);
        self.str_cache.deinit(self.gpa);
        self.row_index.deinit(self.gpa);
        self.gpa.free(self.slot_order);
    }

    fn clearRegions(self: *Emitter) void {
        var lists = self.region_nodes.valueIterator();
        while (lists.next()) |l| l.deinit(self.gpa);
        self.region_nodes.clearRetainingCapacity();
    }

    /// The `Code` backing for the site whose root is `root`: its first input
    /// slot, the rows it reaches, the site's key, and the version.
    pub fn site(self: *Emitter, root: RowId, first_slot: u64, site_key: u64) Allocator.Error!TreeId {
        return self.siteOf(try self.graph(root), first_slot, site_key);
    }

    /// The `Code` backing over a graph already written, for another site
    /// with the same normal form (P1): `{ first_slot, graph, site, version }`,
    /// in label order.
    pub fn siteOf(self: *Emitter, graph_node: TreeId, first_slot: u64, site_key: u64) Allocator.Error!TreeId {
        return self.record(&.{ try self.scalar(.{ .u64 = first_slot }), graph_node, try self.scalar(.{ .u64 = site_key }), try self.u32Node(version) });
    }

    /// The `Code.Inlined` backing over a graph already written and its
    /// digests (`digests`): `{ digests, first_slot, graph, site, version }`,
    /// in label order.
    pub fn inlinedOf(self: *Emitter, graph_node: TreeId, digests_node: TreeId, first_slot: u64, site_key: u64) Allocator.Error!TreeId {
        return self.record(&.{ digests_node, try self.scalar(.{ .u64 = first_slot }), graph_node, try self.scalar(.{ .u64 = site_key }), try self.u32Node(version) });
    }

    /// The content digest of every node of the rows the site of `root`
    /// reaches (V5a): a list per row, root first, with one `U128` per node,
    /// in the numbering of `graph`.
    pub fn digests(self: *Emitter, root: RowId) Allocator.Error!TreeId {
        const all = try reify.rows.siteDigests(self.gpa, self.store, self.types, root);
        defer reify.digest.freeSite(self.gpa, all);
        const per_row = try self.gpa.alloc(TreeId, all.len);
        defer self.gpa.free(per_row);
        for (all, per_row) |row_digests, *out| {
            const items = try self.gpa.alloc(TreeId, row_digests.len);
            defer self.gpa.free(items);
            for (row_digests, items) |d, *o| o.* = try self.scalar(.{ .u128 = d });
            out.* = try self.listOf(items);
        }
        return self.listOf(per_row);
    }

    /// The `Graph` of the site whose root is `root`: the rows it reaches.
    pub fn graph(self: *Emitter, root: RowId) Allocator.Error!TreeId {
        self.row_index.clearRetainingCapacity();
        var returns = try reify.live.Returns.init(self.gpa, self.store);
        defer returns.deinit(self.gpa);
        var rows: reify.ir.RowTable(reify.number.Numbering) = .empty;
        defer {
            for (rows.values()) |*n| n.deinit(self.gpa);
            rows.deinit(self.gpa);
        }
        try reify.number.siteRows(self.gpa, self.store, &returns, root, &rows);
        for (rows.keys(), 0..) |r, i| try self.row_index.put(self.gpa, r, @intCast(i));
        self.gpa.free(self.slot_order);
        self.slot_order = &.{};
        self.slot_order = try reify.number.slotOrder(self.gpa, self.store, root, &rows.values()[0]);
        const row_nodes = try self.gpa.alloc(TreeId, rows.count());
        defer self.gpa.free(row_nodes);
        for (rows.keys(), rows.values(), row_nodes) |r, *numbering, *node| node.* = try self.rowValue(r, numbering);
        const slot_tys = try self.gpa.alloc(TyId, self.slot_order.len);
        defer self.gpa.free(slot_tys);
        for (self.slot_order, slot_tys) |slot, *t| t.* = self.store.slots.items[slot.index()].ty;
        // `Graph := { root, rows, slots }`, in label order.
        return self.record(&.{ try self.u32Node(0), try self.listOf(row_nodes), try self.tyList(slot_tys) });
    }

    // `Row := { id, params, result, nodes, body, recursive }`.
    fn rowValue(self: *Emitter, r: RowId, numbering: *const reify.number.Numbering) Allocator.Error!TreeId {
        const info = self.store.row(r);
        const order = numbering.order.items;
        self.clearRegions();
        const regions = self.store.nodes.items(.region);
        for (order, 0..) |n, i| {
            self.index[n.index()] = @intCast(i);
            const gop = try self.region_nodes.getOrPut(self.gpa, regions[n.index()]);
            if (!gop.found_existing) gop.value_ptr.* = .empty;
            try gop.value_ptr.append(self.gpa, n);
        }
        const nodes = try self.gpa.alloc(TreeId, order.len);
        defer self.gpa.free(nodes);
        for (order, nodes) |n, *out| out.* = try self.nodeValue(r, n);
        return self.record(&.{
            try self.regionValue(info.body),
            try self.u32Node(self.row_index.get(r).?),
            try self.listOf(nodes),
            try self.tyList(self.store.tySlice(info.params)),
            try self.boolNode(info.recursive),
            try self.ty(info.result),
        });
    }

    // `Region := { params, nodes, end }`.
    fn regionValue(self: *Emitter, id: RegionId) Allocator.Error!TreeId {
        const info = self.store.region(id);
        const members: []const NodeId = if (self.region_nodes.get(id)) |list| list.items else &.{};
        const indices = try self.gpa.alloc(TreeId, members.len);
        defer self.gpa.free(indices);
        for (members, indices) |n, *out| out.* = try self.u32Node(self.index[n.index()]);
        return self.record(&.{ try self.end(info.end), try self.listOf(indices), try self.tyList(self.store.tySlice(info.params)) });
    }

    fn end(self: *Emitter, e: ir.End) Allocator.Error!TreeId {
        const refs = self.store.refSlice(e.refs);
        return switch (e.kind) {
            .open => invariant("a region the emitter reads is not closed"),
            .value => self.tag("Value", &.{try self.vals(refs)}),
            .continue_ => self.tag("Continue", &.{try self.vals(refs)}),
            .break_ => self.tag("Break", &.{try self.vals(refs)}),
            .return_ => self.tag("Return", &.{try self.val(refs[0])}),
            .branch => self.tag("Branch", &.{try self.u32Node(self.index[e.target])}),
            .jump => blk: {
                const join = RegionId.of(e.target);
                const sw = self.store.node(self.store.region(join).owner);
                const joins = self.store.regionSlice(sw.regions)[sw.payload..];
                const at = positionOf(joins, join) orelse invariant("a jump to a region that is not a join of its switch");
                break :blk self.tag("Jump", &.{try self.record(&.{ try self.vals(refs), try self.u32Node(@intCast(at)) })});
            },
        };
    }

    fn vals(self: *Emitter, refs: []const Ref) Allocator.Error!TreeId {
        const out = try self.gpa.alloc(TreeId, refs.len);
        defer self.gpa.free(out);
        for (refs, out) |ref, *o| o.* = try self.val(ref);
        return self.listOf(out);
    }

    fn val(self: *Emitter, ref: Ref) Allocator.Error!TreeId {
        return switch (ref.kind) {
            .row_param => self.tag("Param", &.{try self.u32Node(ref.output)}),
            .input => blk: {
                const slot = ref.slotId();
                const k = for (self.slot_order, 0..) |held, at| {
                    if (held == slot) break at;
                } else invariant("a live value reads an input slot the root's slot order does not hold");
                break :blk self.tag("Input", &.{try self.u32Node(@intCast(k))});
            },
            .region_param => blk: {
                const owner = self.store.region(ref.regionId()).owner;
                break :blk self.tag("Arg", &.{try self.record(&.{ try self.u32Node(ref.output), try self.u32Node(self.index[owner.index()]) })});
            },
            .node => blk: {
                const n = ref.nodeId();
                const at = self.index[n.index()];
                if (at == std.math.maxInt(u32)) invariant("a live value reads a node outside its row");
                if (self.store.node(n).tys.len == 1) break :blk self.tag("Node", &.{try self.u32Node(at)});
                break :blk self.tag("Out", &.{try self.record(&.{ try self.u32Node(ref.output), try self.u32Node(at) })});
            },
        };
    }

    // `Node := { op, args, ty, speculatable }`.
    fn nodeValue(self: *Emitter, r: RowId, n: NodeId) Allocator.Error!TreeId {
        const nd = self.store.node(n);
        const tys = self.store.tySlice(nd.tys);
        const node_ty = switch (tys.len) {
            1 => try self.ty(tys[0]),
            else => try self.tag("Tuple", &.{try self.tyList(tys)}),
        };
        return self.record(&.{
            try self.vals(self.store.refSlice(nd.args)),
            try self.op(r, nd),
            try self.boolNode(nd.flags.speculatable),
            node_ty,
        });
    }

    fn op(self: *Emitter, r: RowId, nd: ir.Node) Allocator.Error!TreeId {
        const args = self.store.refSlice(nd.args);
        const regions = self.store.regionSlice(nd.regions);
        const tys = self.store.tySlice(nd.tys);
        return switch (nd.op) {
            .lit => self.tag("Lit", &.{try self.lit(ir.LitId.of(nd.payload))}),
            .prim => blk: {
                var it = ir.EvidenceWords.of(self.store.wordSlice(nd.aux));
                break :blk self.tag("Prim", &.{try self.primRecord(ir.PrimId.of(nd.payload), &it, it.left)});
            },
            .call => self.tag("Call", &.{try self.u32Node(self.row_index.get(RowId.of(nd.payload)).?)}),
            .closure => self.tag("Closure", &.{try self.u32Node(self.row_index.get(RowId.of(nd.payload)).?)}),
            .record => blk: {
                // The names of the fields the node sets: every field of the
                // type, or the ones it lists where it leaves a field unset
                // (`ir.RecordForm`).
                const fields = self.types.memberSlice(self.types.get(tys[0]).record);
                const set = self.store.wordSlice(nd.aux);
                const names = try self.gpa.alloc(TreeId, args.len);
                defer self.gpa.free(names);
                for (names, 0..) |*o, at| {
                    const field = if (args.len == fields.len) fields[at] else fields[set[at]];
                    o.* = try self.str(self.types.nameText(field.name));
                }
                break :blk self.tag("Record", &.{try self.listOf(names)});
            },
            .tuple => self.tag("Tuple", &.{}),
            .list => self.tag("List", &.{}),
            .tag => self.tag("Tag", &.{try self.str(self.types.nameText(types_mod.NameId.of(nd.payload)))}),
            .wrap => self.tag("Wrap", &.{try self.str(self.types.nameText(self.types.get(tys[0]).nominal.name))}),
            .unwrap => self.tag("Unwrap", &.{}),
            .field => self.tag("Field", &.{try self.str(self.fieldName(self.store.refTy(r, args[0]), nd.payload))}),
            .opt_field => self.tag("OptField", &.{try self.str(self.fieldName(self.store.refTy(r, args[0]), nd.payload))}),
            .index => self.tag("Index", &.{try self.scalar(.{ .u64 = nd.payload })}),
            .payload => self.tag("Payload", &.{
                try self.str(self.types.nameText(types_mod.NameId.of(nd.payload))),
                try self.scalar(.{ .u64 = self.store.wordSlice(nd.aux)[0] }),
            }),
            .elem => self.tag("Item", &.{}),
            .crash => self.tag("Crash", &.{}),
            .derived => self.tag("Derived", &.{
                try self.str(self.types.nameText(types_mod.NameId.of(nd.payload))),
                try self.ty(TyId.of(self.store.wordSlice(nd.aux)[0])),
            }),
            .and_ => self.tag("And", &.{try self.regionList(regions)}),
            .or_ => self.tag("Or", &.{try self.regionList(regions)}),
            .for_range => self.tag("ForRange", &.{try self.record(&.{ try self.regionValue(regions[0]), try self.boolNode(nd.payload == 1) })}),
            .for_list => self.tag("ForList", &.{try self.regionValue(regions[0])}),
            .loop => self.tag("Loop", &.{try self.record(&.{
                try self.regionValue(regions[0]),
                try self.tyList(self.store.tySlice(nd.tys)),
            })}),
            .lambda => self.tag("Lambda", &.{try self.regionValue(regions[0])}),
            .switch_ => self.switchOp(r, nd, args[0], regions),
            // An `Apply` a site reaches refuses the site before it is emitted (N8j).
            .apply => invariant("an Apply reached the emitter"),
        };
    }

    // `{ evidence, id, method, owner }`, in label order: a `Prim` op, or a
    // `Prim` target of evidence, whose own `count` entries `it` reads next.
    fn primRecord(self: *Emitter, id: ir.PrimId, it: *ir.EvidenceWords, count: u32) Allocator.Error!TreeId {
        const name = self.store.primName(id);
        return self.record(&.{ try self.evidenceList(it, count), try self.identityOf(reify.identity.prim(name)), try self.str(name.method), try self.str(name.owner) });
    }

    // `List(Evidence)`, `Evidence := { method, target, ty }` in label order,
    // with `Target := [Prim(..), Row(U32), Derived(Str), Unreachable]` (D7).
    fn evidenceList(self: *Emitter, it: *ir.EvidenceWords, count: u32) Allocator.Error!TreeId {
        const out = try self.gpa.alloc(TreeId, count);
        defer self.gpa.free(out);
        for (out) |*o| {
            const e = it.next() orelse invariant("a Prim's evidence ends before its count");
            const target = switch (e.kind) {
                .prim => try self.tag("Prim", &.{try self.primRecord(ir.PrimId.of(e.target), it, e.nested)}),
                .row => try self.tag("Row", &.{try self.u32Node(self.row_index.get(RowId.of(e.target)) orelse invariant("a Prim's evidence names a row the site does not reach"))}),
                .derived => try self.tag("Derived", &.{try self.str(self.types.nameText(types_mod.NameId.of(e.target)))}),
                .unreachable_ => try self.tag("Unreachable", &.{}),
            };
            o.* = try self.record(&.{ try self.str(self.types.nameText(types_mod.NameId.of(e.method))), target, try self.ty(e.ty) });
        }
        return self.listOf(out);
    }

    // `Switch({ arms : List({ key, region }), joins, outputs })`.
    fn switchOp(self: *Emitter, r: RowId, nd: ir.Node, scrutinee: Ref, regions: []const RegionId) Allocator.Error!TreeId {
        const arms = regions[0..nd.payload];
        const keys = self.store.wordSlice(nd.aux);
        const on = self.store.refTy(r, scrutinee);
        const arm_nodes = try self.gpa.alloc(TreeId, arms.len);
        defer self.gpa.free(arm_nodes);
        for (arms, arm_nodes, 0..) |arm, *o, k| {
            const key = if (keys.len > 0)
                if (k < keys.len) try self.tag("Lit", &.{try self.lit(ir.LitId.of(keys[k]))}) else try self.tag("Default", &.{})
            else switch (self.types.get(on)) {
                .bool_ => try self.tag("Lit", &.{try self.tag("Bool", &.{try self.boolNode(k == 1)})}),
                .tag_union => try self.tag("Tag", &.{try self.str(self.memberName(on, @intCast(k)))}),
                .str, .int, .float, .dec, .record, .tuple, .list, .nominal, .func, .opaque_, .recursive => invariant("a switch without keys on a type that is neither Bool nor a tag union"),
            };
            o.* = try self.record(&.{ key, try self.regionValue(arm) });
        }
        return self.tag("Switch", &.{try self.record(&.{
            try self.listOf(arm_nodes),
            try self.regionList(regions[nd.payload..]),
            try self.tyList(self.store.tySlice(nd.tys)),
        })});
    }

    fn regionList(self: *Emitter, regions: []const RegionId) Allocator.Error!TreeId {
        const out = try self.gpa.alloc(TreeId, regions.len);
        defer self.gpa.free(out);
        for (regions, out) |sub, *o| o.* = try self.regionValue(sub);
        return self.listOf(out);
    }

    /// The name of member `k` of the tag union `union_ty`.
    fn memberName(self: *Emitter, union_ty: TyId, k: u32) []const u8 {
        const tags = self.types.memberSlice(self.types.get(union_ty).tag_union);
        return self.types.nameText(tags[k].name);
    }

    fn fieldName(self: *Emitter, record_ty: TyId, k: u32) []const u8 {
        const fields = self.types.memberSlice(self.types.get(record_ty).record);
        return self.types.nameText(fields[k].name);
    }

    // `Lit := [Int(I128, Ty), Frac(F64, Ty), Fixed(Dec), Bool(Bool), Str(Str), Bytes(List(U8)), Numeral(Num.Numeral)]`.
    fn lit(self: *Emitter, id: ir.LitId) Allocator.Error!TreeId {
        const l = self.store.lit(id);
        return switch (l.value) {
            .int => |bits| self.tag("Int", &.{ try self.scalar(.{ .i128 = @bitCast(bits) }), try self.ty(l.ty) }),
            .float => |bits| blk: {
                const value: f64 = switch (self.types.get(l.ty).float) {
                    .f64 => @bitCast(bits),
                    .f32 => @as(f32, @bitCast(@as(u32, @intCast(bits)))),
                };
                break :blk self.tag("Frac", &.{ try self.scalar(.{ .f64_bits = @bitCast(value) }), try self.ty(l.ty) });
            },
            .dec => |bits| self.tag("Fixed", &.{try self.scalar(.{ .dec_bits = @bitCast(bits) })}),
            .bool_ => |b| self.tag("Bool", &.{try self.boolNode(b)}),
            .str => |span| self.tag("Str", &.{try self.str(self.store.byteSlice(span))}),
            .bytes => |span| self.tag("Bytes", &.{try self.u8List(self.store.byteSlice(span))}),
            // `Num.Numeral :: [Literal({ is_negative, digits_before_pt,
            // digits_after_pt, digits_after_pt_count })]`, built as Monotype's
            // `lowerNumeralValue` builds it: the one `Literal` tag of the
            // record, whose fields are in label order.
            .numeral => |n| self.tag("Numeral", &.{try self.tag("Literal", &.{try self.record(&.{
                try self.u8List(n.after(self.store)),
                try self.scalar(.{ .u64 = n.after_count }),
                try self.u8List(n.before(self.store)),
                try self.boolNode(n.negative),
            })})}),
        };
    }

    /// A `List(U8)` of `bytes`.
    fn u8List(self: *Emitter, bytes: []const u8) Allocator.Error!TreeId {
        return self.out.byteList(bytes);
    }

    /// The `Code.Ty` value of `id`, alone: what `Code.ty_of` computes (D6).
    pub fn tyValue(self: *Emitter, id: TyId) Allocator.Error!TreeId {
        return self.ty(id);
    }

    // `Ty`, as `Builtin.roc` declares it.
    fn ty(self: *Emitter, id: TyId) Allocator.Error!TreeId {
        if (self.ty_cache.get(id)) |cached| return cached;
        const node = switch (self.types.get(id)) {
            .bool_ => try self.tag("Bool", &.{}),
            .str => try self.tag("Str", &.{}),
            .dec => try self.tag("Dec", &.{}),
            .int => |int| try self.tag(switch (int) {
                .u8 => "U8",
                .i8 => "I8",
                .u16 => "U16",
                .i16 => "I16",
                .u32 => "U32",
                .i32 => "I32",
                .u64 => "U64",
                .i64 => "I64",
                .u128 => "U128",
                .i128 => "I128",
            }, &.{}),
            .float => |float| try self.tag(switch (float) {
                .f32 => "F32",
                .f64 => "F64",
            }, &.{}),
            .list => |elem| try self.tag("ListOf", &.{try self.ty(elem)}),
            .tuple => |span| try self.tag("Tuple", &.{try self.tyList(self.types.tySlice(span))}),
            .record => |span| blk: {
                const fields = self.types.memberSlice(span);
                const entries = try self.gpa.alloc(TreeId, fields.len);
                defer self.gpa.free(entries);
                for (fields, entries) |f, *o| o.* = try self.record(&.{
                    try self.str(self.types.nameText(f.name)),
                    try self.presence(f),
                    try self.ty(self.types.tySlice(f.tys)[0]),
                });
                break :blk try self.tag("Record", &.{try self.listOf(entries)});
            },
            .tag_union => |span| blk: {
                const tags = self.types.memberSlice(span);
                const entries = try self.gpa.alloc(TreeId, tags.len);
                defer self.gpa.free(entries);
                for (tags, entries) |t, *o| o.* = try self.record(&.{
                    try self.str(self.types.nameText(t.name)),
                    try self.tyList(self.types.tySlice(t.tys)),
                });
                break :blk try self.tag("TagUnion", &.{try self.listOf(entries)});
            },
            .nominal => |n| try self.tag("Named", &.{ try self.str(self.types.nameText(n.name)), try self.tyList(self.types.tySlice(n.args)), try self.ty(n.backing) }),
            .func => |f| try self.tag("Fn", &.{ try self.tyList(self.types.tySlice(f.params)), try self.ty(f.ret) }),
            .opaque_ => |o| try self.tag("Abstract", &.{ try self.str(self.types.nameText(o.name)), try self.identityOf(self.typeIdentity(o.name, o.origin)), try self.tyList(self.types.tySlice(o.args)) }),
            .recursive => |name| try self.tag("Recursive", &.{try self.str(self.types.nameText(name))}),
        };
        try self.ty_cache.put(self.gpa, id, node);
        return node;
    }

    // A record field's `presence : [Required, Optional, Default(Value), DefaultComputed]` (D5).
    fn presence(self: *Emitter, field: types_mod.Member) Allocator.Error!TreeId {
        if (field.optional) return self.tag("Optional", &.{});
        return switch (field.default) {
            .none => self.tag("Required", &.{}),
            .computed => self.tag("DefaultComputed", &.{}),
            _ => self.tag("Default", &.{try self.valueNode(field.default.value().?)}),
        };
    }

    // `Code.Value`, as `Builtin.roc` declares it, for a field default (D5).
    fn valueNode(self: *Emitter, id: types_mod.ValueId) Allocator.Error!TreeId {
        return switch (self.types.value(id)) {
            .int => |v| self.tag("Int", &.{try self.scalar(.{ .i128 = v })}),
            .u128 => |v| self.tag("U128", &.{try self.scalar(.{ .u128 = v })}),
            .frac => |bits| self.tag("Frac", &.{try self.scalar(.{ .f64_bits = bits })}),
            .dec => |v| self.tag("Dec", &.{try self.scalar(.{ .dec_bits = v })}),
            .bool_ => |b| self.tag("Bool", &.{try self.boolNode(b)}),
            .str => |n| self.tag("Str", &.{try self.str(self.types.nameText(n))}),
            .record => |span| self.tag("Record", &.{try self.valueList(span)}),
            .tuple => |span| self.tag("Tuple", &.{try self.valueList(span)}),
            .list => |span| self.tag("List", &.{try self.valueList(span)}),
            .bytes => |n| self.tag("List", &.{try self.byteValues(self.types.nameText(n))}),
            .tag => |t| self.tag("Tag", &.{ try self.str(self.types.nameText(t.name)), try self.valueList(t.payloads) }),
            .wrap => |backing| self.tag("Wrap", &.{try self.valueNode(backing)}),
        };
    }

    /// The `List(Value)` of `bytes`, one `Int` per byte.
    fn byteValues(self: *Emitter, bytes: []const u8) Allocator.Error!TreeId {
        const out = try self.gpa.alloc(TreeId, bytes.len);
        defer self.gpa.free(out);
        for (bytes, out) |byte, *o| o.* = try self.tag("Int", &.{try self.scalar(.{ .i128 = byte })});
        return self.listOf(out);
    }

    fn valueList(self: *Emitter, span: ir.Span) Allocator.Error!TreeId {
        const ids = self.types.valueSlice(span);
        const out = try self.gpa.alloc(TreeId, ids.len);
        defer self.gpa.free(out);
        for (ids, out) |id, *o| o.* = try self.valueNode(id);
        return self.listOf(out);
    }

    /// The bits of the `Code.TypeId` of the nominal named `name` of origin
    /// `origin`.
    fn typeIdentity(self: *Emitter, name: types_mod.NameId, origin: types_mod.Origin) u128 {
        return if (self.types.declarationOf(origin)) |declaration|
            reify.identity.declaredType(declaration)
        else
            reify.identity.builtinType(self.types.nameText(name));
    }

    /// A `Code.PrimId` or a `Code.TypeId`, whose backing is `{ bits : U128 }`.
    fn identityOf(self: *Emitter, bits: u128) Allocator.Error!TreeId {
        return self.out.identity(bits);
    }

    fn tyList(self: *Emitter, ids: []const TyId) Allocator.Error!TreeId {
        const out = try self.gpa.alloc(TreeId, ids.len);
        defer self.gpa.free(out);
        for (ids, out) |id, *o| o.* = try self.ty(id);
        return self.listOf(out);
    }

    fn tag(self: *Emitter, name: []const u8, payloads: []const TreeId) Allocator.Error!TreeId {
        return self.out.tag(name, payloads);
    }

    fn record(self: *Emitter, fields: []const TreeId) Allocator.Error!TreeId {
        return self.out.record(fields);
    }

    fn listOf(self: *Emitter, items: []const TreeId) Allocator.Error!TreeId {
        return self.out.list(items);
    }

    fn scalar(self: *Emitter, value: const_store.ConstScalar) Allocator.Error!TreeId {
        return self.out.scalar(value);
    }

    fn u32Node(self: *Emitter, value: u32) Allocator.Error!TreeId {
        return self.scalar(.{ .u32 = value });
    }

    fn boolNode(self: *Emitter, value: bool) Allocator.Error!TreeId {
        return self.tag(if (value) "True" else "False", &.{});
    }

    // A `Str`, shared with every other node of the same text.
    fn str(self: *Emitter, text: []const u8) Allocator.Error!TreeId {
        if (self.str_cache.get(text)) |existing| return existing;
        const node = try self.out.str(text);
        const key = try self.gpa.dupe(u8, text);
        errdefer self.gpa.free(key);
        try self.str_cache.put(self.gpa, key, node);
        return node;
    }
};

fn invariant(comptime message: []const u8) noreturn {
    @import("base").invariant("code_emit invariant violated: " ++ message, .{});
}

const testing = std.testing;

/// The fields of the record `id` of `tree`, for the tests.
fn testFields(tree: *const Tree, id: TreeId) []const TreeId {
    return tree.childSlice(tree.get(id).record);
}

/// The items of the list `id` of `tree`, for the tests.
fn testItems(tree: *const Tree, id: TreeId) []const TreeId {
    return tree.childSlice(tree.get(id).list);
}

/// The name and payloads of the tag `id` of `tree`, for the tests.
const TestTag = struct { tag_name: []const u8, payloads: []const TreeId };

fn testTag(tree: *const Tree, id: TreeId) TestTag {
    const tag = tree.get(id).tag;
    return .{ .tag_name = tree.byteSlice(tag.name), .payloads = tree.childSlice(tag.payloads) };
}

fn testStr(tree: *const Tree, id: TreeId) []const u8 {
    return tree.byteSlice(tree.get(id).str);
}

test "a site's value holds its reached rows root first, with the nodes it reaches numbered in post-order" {
    var store = ir.Store.init(testing.allocator);
    defer store.deinit();
    var types = types_mod.Types.init(testing.allocator);
    defer types.deinit();
    var b = reify.builder.Builder.init(testing.allocator, &store, &types);
    defer b.deinit();
    const bool_ty = try types.boolTy();
    const i64_ty = try types.intTy(.i64);
    // callee(x) = x * x
    const callee = try b.beginRow(&.{i64_ty}, i64_ty);
    try b.endRow(.{ .value = &.{try b.call(.i64, .times, &.{ Ref.rowParam(0), Ref.rowParam(0) })} });
    // root(c, x) = if c { callee(x) } else { x }, with a dead node
    const root = try b.beginRow(&.{ bool_ty, i64_ty }, i64_ty);
    _ = try b.call(.i64, .plus, &.{ Ref.rowParam(1), Ref.rowParam(1) });
    const arm0 = try b.openArm(Ref.rowParam(0), 0);
    try b.close(.{ .value = &.{Ref.rowParam(1)} });
    const arm1 = try b.openArm(Ref.rowParam(0), 1);
    try b.close(.{ .value = &.{try b.callRow(callee, &.{Ref.rowParam(1)})} });
    const sw = try b.switchOn(Ref.rowParam(0), &.{ arm0, arm1 }, &.{}, &.{i64_ty}, &.{});
    try b.endRow(.{ .value = &.{sw} });

    var out = Tree.init(testing.allocator);
    defer out.deinit();
    var emitter = try Emitter.init(testing.allocator, &out, &store, &types);
    defer emitter.deinit();
    const code = try emitter.site(root, 3, 7);

    // `{ first_slot, graph, site, version }`, in label order.
    const backing = testFields(&out, code);
    try testing.expectEqual(@as(u64, 3), out.get(backing[0]).scalar.u64);
    try testing.expectEqual(@as(u64, 7), out.get(backing[2]).scalar.u64);
    try testing.expectEqual(version, out.get(backing[3]).scalar.u32);
    const rows = testItems(&out, testFields(&out, backing[1])[1]);
    try testing.expectEqual(@as(usize, 2), rows.len);
    // The root is row 0; its nodes are the call in the switch's arm and then
    // the switch, and the dead `plus` is not among them.
    const root_row = testFields(&out, rows[0]);
    const root_nodes = testItems(&out, root_row[2]);
    try testing.expectEqual(@as(usize, 2), root_nodes.len);
    const first_op = testTag(&out, testFields(&out, root_nodes[0])[1]);
    try testing.expectEqualStrings("Call", first_op.tag_name);
    try testing.expectEqual(@as(u32, 1), out.get(first_op.payloads[0]).scalar.u32);
    const second_op = testTag(&out, testFields(&out, root_nodes[1])[1]);
    try testing.expectEqualStrings("Switch", second_op.tag_name);
    // The callee is row 1, and its node is a `Prim` named by owner and method.
    const callee_nodes = testItems(&out, testFields(&out, rows[1])[2]);
    const prim = testTag(&out, testFields(&out, callee_nodes[0])[1]);
    try testing.expectEqualStrings("Prim", prim.tag_name);
    // `{ evidence, id, method, owner }`: `times` has no `where`, so no evidence.
    const names = testFields(&out, prim.payloads[0]);
    try testing.expectEqual(@as(usize, 0), testItems(&out, names[0]).len);
    try testing.expectEqual(reify.identity.builtinPrim("Num.I64", "times"), out.get(testFields(&out, names[1])[0]).scalar.u128);
    try testing.expectEqualStrings("times", testStr(&out, names[2]));
    try testing.expectEqualStrings("Num.I64", testStr(&out, names[3]));
}

test "D7: a Prim's evidence is a list of { method, target, ty }, and a row it names is a row of the graph" {
    var store = ir.Store.init(testing.allocator);
    defer store.deinit();
    var types = types_mod.Types.init(testing.allocator);
    defer types.deinit();
    var b = reify.builder.Builder.init(testing.allocator, &store, &types);
    defer b.deinit();
    const i64_ty = try types.intTy(.i64);
    const list_ty = try types.listTy(i64_ty);
    // order(a, b) = a - b, a stand-in for a written `order_relative_to`.
    const order = try b.beginRow(&.{ i64_ty, i64_ty }, i64_ty);
    try b.endRow(.{ .value = &.{try b.call(.i64, .minus, &.{ Ref.rowParam(0), Ref.rowParam(1) })} });
    const method = (try types.name("order_relative_to")).index();
    const sort = try b.namedPrim("List", "sort");
    // root(xs) = List.sort(xs) where [order_relative_to @ I64 -> r1, order_relative_to @ I64 -> Num.I64.order_relative_to]
    const builtin_order = try b.namedPrim("Num.I64", "order_relative_to");
    const evidence = [_]u32{
        2,
        method,
        i64_ty.index(),
        @backingInt(ir.EvidenceKind.row),
        order.index(),
        method,
        i64_ty.index(),
        @backingInt(ir.EvidenceKind.prim),
        builtin_order.index(),
        0,
    };
    const root = try b.beginRow(&.{list_ty}, list_ty);
    try b.endRow(.{ .value = &.{try b.primWith(sort, &.{Ref.rowParam(0)}, list_ty, &evidence)} });

    var out = Tree.init(testing.allocator);
    defer out.deinit();
    var emitter = try Emitter.init(testing.allocator, &out, &store, &types);
    defer emitter.deinit();
    const code = try emitter.site(root, 0, 7);
    const rows = testItems(&out, testFields(&out, testFields(&out, code)[1])[1]);
    // The root, then the row the evidence names, which nothing calls.
    try testing.expectEqual(@as(usize, 2), rows.len);
    const root_nodes = testItems(&out, testFields(&out, rows[0])[2]);
    const prim = testTag(&out, testFields(&out, root_nodes[0])[1]);
    try testing.expectEqualStrings("Prim", prim.tag_name);
    const entries = testItems(&out, testFields(&out, prim.payloads[0])[0]);
    try testing.expectEqual(@as(usize, 2), entries.len);
    const first = testFields(&out, entries[0]);
    try testing.expectEqualStrings("order_relative_to", testStr(&out, first[0]));
    const row_target = testTag(&out, first[1]);
    try testing.expectEqualStrings("Row", row_target.tag_name);
    try testing.expectEqual(@as(u32, 1), out.get(row_target.payloads[0]).scalar.u32);
    try testing.expectEqualStrings("I64", testTag(&out, first[2]).tag_name);
    const prim_target = testTag(&out, testFields(&out, entries[1])[1]);
    try testing.expectEqualStrings("Prim", prim_target.tag_name);
    const nested = testFields(&out, prim_target.payloads[0]);
    try testing.expectEqual(@as(usize, 0), testItems(&out, nested[0]).len);
    try testing.expectEqualStrings("order_relative_to", testStr(&out, nested[2]));
    try testing.expectEqualStrings("Num.I64", testStr(&out, nested[3]));
}

/// Where `join` first sits in `joins`.
fn positionOf(joins: []const RegionId, join: RegionId) ?usize {
    for (joins, 0..) |each, index| {
        if (each == join) return index;
    }
    return null;
}
