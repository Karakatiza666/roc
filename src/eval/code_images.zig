//! The images of the `Code` values the description step builds (design.md
//! "Code Reification" and "Stored Images").
//!
//! The walk of the check stage builds each value as a description tree
//! (`check.CodeEmit.Tree`) and asks the stage for its node of the module's
//! `ConstStore` (`ImageStage.sink`). The stage reserves the node, and
//! `finish` writes each value as an image into it: at the stored type of
//! the backing of the nominal the value's expression has, at the 64-bit
//! layout that type commits (`static_data.ImageLayouts`), with that
//! layout's digest. `finish` runs after the description step of every
//! module of a batch, because it adds names to the module's name store,
//! which the steps of other modules read.

const std = @import("std");
const builtin = @import("builtin");
const base = @import("base");
const check = @import("check");
const layout = @import("layout");
const builtins = @import("builtins");
const static_data = @import("static_data");
const frozen_graph = @import("frozen_graph.zig");

const Allocator = std.mem.Allocator;
const checked = check.CheckedArtifact;
const code_emit = check.CodeEmit;
const const_store = check.ConstStore;
const canonical = check.CanonicalNames;

const Tree = code_emit.Tree;
const TreeId = code_emit.TreeId;
const ConstNodeId = const_store.ConstNodeId;
const ConstTypeId = const_store.ConstTypeId;
const Destination = frozen_graph.Destination;

/// The image allocation that holds a part of one tree node at one type.
const AllocationKey = struct {
    node: TreeId,
    ty: ConstTypeId,
    kind: enum(u8) { str, list, boxed },

    /// A mix of the key's words (`frozen_graph.ImageGraphOver` keeps the high
    /// half of it).
    pub fn hash(key: AllocationKey) u64 {
        var mixed: u64 = (@as(u64, @backingInt(key.node)) << 32 | @backingInt(key.ty)) *% 0x9E3779B97F4A7C15;
        mixed ^= @as(u64, @backingInt(key.kind)) *% 0xC2B2AE3D27D4EB4F;
        mixed ^= mixed >> 32;
        mixed *%= 0xD6E8FEB86659FD93;
        mixed ^= mixed >> 32;
        return mixed;
    }
};

const Graph = frozen_graph.ImageGraphOver(AllocationKey, static_data.ImageLayouts);

/// The `Code` values of one module's description step, until `finish`
/// writes them.
pub const ImageStage = struct {
    gpa: Allocator,
    store: *const_store.ConstStore,
    tree: Tree,
    jobs: std.ArrayList(Job) = .empty,

    /// A value `sink` gave a node for.
    const Job = struct { node: ConstNodeId, root: TreeId, at: code_emit.ValueType };

    pub fn init(gpa: Allocator, store: *const_store.ConstStore) ImageStage {
        return .{ .gpa = gpa, .store = store, .tree = Tree.init(gpa) };
    }

    pub fn deinit(self: *ImageStage) void {
        self.tree.deinit();
        self.jobs.deinit(self.gpa);
    }

    pub fn sink(self: *ImageStage) code_emit.Sink {
        return .{ .context = self, .tree = &self.tree, .write_fn = reserveValue };
    }

    fn reserveValue(context: *anyopaque, root: TreeId, at: code_emit.ValueType) Allocator.Error!ConstNodeId {
        const self: *ImageStage = @ptrCast(@alignCast(context));
        const node = try self.store.reserve();
        try self.jobs.append(self.gpa, .{ .node = node, .root = root, .at = at });
        return node;
    }

    /// Write each value as the image of its node. `names` is the name store
    /// of the module whose `ConstStore` this stage writes.
    pub fn finish(self: *ImageStage, names: *canonical.CanonicalNameStore) Allocator.Error!void {
        if (self.jobs.items.len == 0) return;
        var image_layouts = try static_data.ImageLayouts.init(self.gpa);
        defer image_layouts.deinit();
        var types: TypeTranslator = .{ .gpa = self.gpa, .names = names, .types = &self.store.type_store };
        defer types.deinit();
        var writer: ImageWriter = .{
            .gpa = self.gpa,
            .tree = &self.tree,
            .types = &self.store.type_store,
            .names = names,
            .image_layouts = &image_layouts,
        };
        defer writer.deinit();
        for (self.jobs.items) |job| {
            const ty = try types.valueType(job.at);
            try writer.write(self.store, job.node, job.root, ty);
        }
    }
};

/// Builds the stored type of a `Code` value from the checked type of its
/// expression, in the module's type store and name store.
const TypeTranslator = struct {
    gpa: Allocator,
    names: *canonical.CanonicalNameStore,
    types: *const_store.ConstTypeStore,
    memo: std.AutoHashMapUnmanaged(Key, ConstTypeId) = .empty,

    /// A checked type, by the name store of its module, which identifies
    /// its type store.
    const Key = struct { names: usize, ty: checked.CheckedTypeId };

    /// A checked type and the module it is a type of.
    const At = struct { types: *const checked.CheckedTypeStoreView, names: *const canonical.CanonicalNameStore };

    fn deinit(self: *TypeTranslator) void {
        self.memo.deinit(self.gpa);
    }

    /// The stored type of a value of `at`: the backing of the nominal that
    /// `at` names, as the emitter writes it.
    fn valueType(self: *TypeTranslator, at: code_emit.ValueType) Allocator.Error!ConstTypeId {
        const source: At = .{ .types = &at.types, .names = at.names };
        var ty = at.ty;
        while (true) switch (at.types.payload(ty)) {
            .alias => |alias| ty = alias.backing,
            .nominal => |nominal| {
                const backing = at.types.nominalBackingTemplateForPayload(nominal) orelse invariant("a Code value's nominal has no backing");
                return self.translate(source, backing);
            },
            .pending, .err, .flex, .rigid, .record, .tuple, .function, .empty_record, .tag_union, .empty_tag_union, .field_kind => invariant("a Code value's expression has no nominal type"),
        };
    }

    fn translate(self: *TypeTranslator, at: At, ty: checked.CheckedTypeId) Allocator.Error!ConstTypeId {
        const key: Key = .{ .names = @intFromPtr(at.names), .ty = ty };
        if (self.memo.get(key)) |id| return id;
        const id: ConstTypeId = switch (at.types.payload(ty)) {
            .alias => |alias| try self.translate(at, alias.backing),
            .nominal => |nominal| return self.nominalType(at, key, nominal),
            .record => try self.recordType(at, ty),
            .empty_record => try self.types.append(.{ .record = try self.types.appendFieldSpan(&.{}) }),
            .tag_union => try self.tagUnionType(at, ty),
            .tuple => |items| tuple: {
                const ids = try self.gpa.alloc(ConstTypeId, items.len);
                defer self.gpa.free(ids);
                for (items, ids) |item, *out| out.* = try self.translate(at, item);
                break :tuple try self.types.append(.{ .tuple = try self.types.appendTypeSpan(ids) });
            },
            .pending, .err, .flex, .rigid, .function, .empty_tag_union, .field_kind => invariant("a Code value's type is not closed data"),
        };
        try self.memo.put(self.gpa, key, id);
        return id;
    }

    /// A nominal: a builtin number, `Str`, `List` or `Box` by its stored
    /// form, and any other nominal as a named type over its backing. A
    /// named type is reserved before its backing is built, which reaches it
    /// again where the type is recursive.
    fn nominalType(self: *TypeTranslator, at: At, key: Key, nominal: checked.CheckedNominalType) Allocator.Error!ConstTypeId {
        if (nominal.builtin) |builtin_nominal| {
            const structural: ?const_store.ConstType = switch (checked.builtinRuntimeEncoding(builtin_nominal)) {
                .primitive => |primitive| .{ .primitive = primitive },
                .list => .{ .list = try self.translate(at, onlyArg(nominal)) },
                .box => .{ .box = try self.translate(at, onlyArg(nominal)) },
                .bool_tag_union, .try_nominal, .declared_backing => null,
                .parse_tag_union_spec, .fields, .field => invariant("a Code value's type holds a compiler-only builtin"),
            };
            if (structural) |stored| {
                const id = try self.types.append(stored);
                try self.memo.put(self.gpa, key, id);
                return id;
            }
        }
        // The Code types and `Bool` take no arguments and have no unnamed
        // fields, so the backing template is the backing.
        if (nominal.args.len != 0) invariant("a nominal of a Code value's type takes arguments");
        if (nominal.padding_field_types.len != 0) invariant("a nominal of a Code value's type has unnamed fields");
        const backing = at.types.nominalBackingTemplateForPayload(nominal) orelse invariant("a nominal of a Code value's type has no backing");
        const id = try self.types.reserve();
        try self.memo.put(self.gpa, key, id);
        const backing_id = try self.translate(at, backing);
        try self.types.fill(id, .{ .named = .{
            .named_type = .{ .module = nominal.owner_module.* },
            .def = .{
                .module = try self.names.internModuleIdentity(at.names.moduleIdentityBytes(nominal.origin_module)),
                .type_name = try self.names.internTypeName(at.names.typeNameText(nominal.name)),
                .source_decl = .some(nominal.source_decl),
            },
            .kind = if (nominal.is_opaque) .@"opaque" else .nominal,
            .builtin_owner = .of(if (nominal.builtin) |builtin_nominal| checked.builtinNominalOwner(builtin_nominal) else null),
            .args = try self.types.appendTypeSpan(&.{}),
            .backing = .some(.{ .ty = backing_id, .use = if (nominal.is_opaque) .runtime_layout_only else .inspectable, .authority = .checked_public }),
        } });
        return id;
    }

    fn onlyArg(nominal: checked.CheckedNominalType) checked.CheckedTypeId {
        if (nominal.args.len != 1) invariant("a List or Box type does not take one argument");
        return nominal.args[0];
    }

    /// A closed record, its fields in label order, as the emitter writes
    /// them.
    fn recordType(self: *TypeTranslator, at: At, start: checked.CheckedTypeId) Allocator.Error!ConstTypeId {
        var fields: std.ArrayList(Labeled(const_store.TypeField)) = .empty;
        defer fields.deinit(self.gpa);
        var row = start;
        while (true) switch (at.types.payload(row)) {
            .record => |record| {
                for (0..record.fields.len()) |index| {
                    const field = record.fields.get(index);
                    if (field.kind.tag != .required) invariant("a Code value's record has a field that is not required");
                    const text = at.names.recordFieldLabelText(field.name);
                    try fields.append(self.gpa, .{
                        .text = text,
                        .item = .{
                            .name = try self.names.internRecordFieldLabel(text),
                            .ty = undefined, // set below, once the row is read
                            .default = .none,
                        },
                        .source = field.ty,
                    });
                }
                row = record.ext;
            },
            .alias => |alias| row = alias.backing,
            .empty_record => break,
            .pending, .err, .flex, .rigid, .tuple, .nominal, .function, .tag_union, .empty_tag_union, .field_kind => invariant("a Code value's record is open"),
        };
        std.mem.sort(Labeled(const_store.TypeField), fields.items, {}, Labeled(const_store.TypeField).lessThan);
        const items = try self.gpa.alloc(const_store.TypeField, fields.items.len);
        defer self.gpa.free(items);
        for (fields.items, items) |field, *item| {
            item.* = field.item;
            item.ty = try self.translate(at, field.source);
        }
        return self.types.append(.{ .record = try self.types.appendFieldSpan(items) });
    }

    /// A closed tag union, its tags in name order: a tag's discriminant is
    /// its index.
    fn tagUnionType(self: *TypeTranslator, at: At, start: checked.CheckedTypeId) Allocator.Error!ConstTypeId {
        var tags: std.ArrayList(Labeled(checked.CheckedTag)) = .empty;
        defer tags.deinit(self.gpa);
        var row = start;
        while (true) switch (at.types.payload(row)) {
            .tag_union => |tag_union| {
                for (0..tag_union.tags.len()) |index| {
                    const tag = tag_union.tags.get(index);
                    try tags.append(self.gpa, .{ .text = at.names.tagLabelText(tag.name), .item = tag, .source = row });
                }
                row = tag_union.ext;
            },
            .alias => |alias| row = alias.backing,
            .empty_tag_union => break,
            .pending, .err, .flex, .rigid, .record, .tuple, .nominal, .function, .empty_record, .field_kind => invariant("a Code value's tag union is open"),
        };
        std.mem.sort(Labeled(checked.CheckedTag), tags.items, {}, Labeled(checked.CheckedTag).lessThan);
        const items = try self.gpa.alloc(const_store.TypeTag, tags.items.len);
        defer self.gpa.free(items);
        var payloads: std.ArrayList(ConstTypeId) = .empty;
        defer payloads.deinit(self.gpa);
        for (tags.items, items) |tag, *item| {
            payloads.clearRetainingCapacity();
            for (tag.item.args) |arg| try payloads.append(self.gpa, try self.translate(at, arg));
            const name = try self.names.internTagLabel(tag.text);
            item.* = .{ .name = name, .checked_name = name, .payloads = try self.types.appendTypeSpan(payloads.items) };
        }
        return self.types.append(.{ .tag_union = try self.types.appendTagSpan(items) });
    }

    /// A field or a tag with its label's text, which orders it.
    fn Labeled(comptime Item: type) type {
        return struct {
            text: []const u8,
            item: Item,
            source: checked.CheckedTypeId,

            fn lessThan(_: void, a: @This(), b: @This()) bool {
                return std.mem.order(u8, a.text, b.text) == .lt;
            }
        };
    }
};

/// Writes a tree's values as images of their stored types.
const ImageWriter = struct {
    gpa: Allocator,
    tree: *const Tree,
    types: *const const_store.ConstTypeStore,
    names: *const canonical.CanonicalNameStore,
    image_layouts: *static_data.ImageLayouts,
    pending: std.ArrayList(Part) = .empty,

    /// One part of the value: tree node `node` at type `ty`, written at
    /// `layout_idx` into `dest`.
    const Part = struct { node: TreeId, ty: ConstTypeId, layout_idx: layout.Idx, dest: Destination };

    fn deinit(self: *ImageWriter) void {
        self.pending.deinit(self.gpa);
    }

    fn layouts(self: *const ImageWriter) *const layout.Store {
        return &self.image_layouts.layouts;
    }

    /// Write the value `root` of type `ty` as the image of `node`.
    fn write(self: *ImageWriter, store: *const_store.ConstStore, node: ConstNodeId, root: TreeId, ty: ConstTypeId) Allocator.Error!void {
        const root_layout = try self.image_layouts.layoutOf(self.types, ty);
        var graph: Graph = .{ .allocator = self.gpa, .program = self.image_layouts };
        defer graph.deinit();
        const root_size = graph.size(root_layout);
        const dest = try graph.root(root_size, graph.alignment(root_layout));
        try self.pending.append(self.gpa, .{ .node = root, .ty = ty, .layout_idx = root_layout, .dest = dest });
        while (self.pending.pop()) |part| try self.writePart(&graph, part);
        const result = try graph.finish();
        try store.fillImage(node, .{
            .bytes = result.bytes,
            .pointers = result.pointers,
            .alignment = result.alignment,
            .root_size = @intCast(root_size),
            .root_type = ty,
            .layout_digest = try self.layouts().contentDigest(root_layout),
            .type_digest = try self.types.identityDigest(self.gpa, self.names, ty),
        });
    }

    fn push(self: *ImageWriter, part: Part) Allocator.Error!void {
        try self.pending.append(self.gpa, part);
    }

    fn writePart(self: *ImageWriter, graph: *Graph, start: Part) Allocator.Error!void {
        const layouts_ = self.layouts();
        var part = start;
        // A named type shares its backing's layout.
        while (true) switch (self.types.get(part.ty)) {
            .named => |named| part.ty = (named.backing.get() orelse invariant("a Code value's named type has no backing")).ty,
            .primitive, .record, .tuple, .tag_union, .list, .box, .func, .erased, .zst => break,
        };
        if (graph.size(part.layout_idx) == 0) return;
        // A recursive type's back edge is a box the image layout inserted,
        // which holds the part's own bytes.
        if (layouts_.getLayout(part.layout_idx).tag == .box and self.types.get(part.ty) != .box) {
            const abi = layouts_.builtinBoxAbi(part.layout_idx);
            const elem = abi.elem_layout_idx orelse layout.Idx.zst;
            const reserved = try graph.reserveAllocation(.{ .node = part.node, .ty = part.ty, .kind = .boxed }, graph.size(elem), graph.alignment(elem), abi.contains_refcounted, null);
            try graph.relocate(part.dest, reserved.dest);
            if (!reserved.fresh) return;
            part.dest = reserved.dest;
            part.layout_idx = elem;
            if (graph.size(elem) == 0) return;
        }
        const size = graph.size(part.layout_idx);
        switch (self.tree.get(part.node)) {
            .scalar => |scalar| {
                const primitive = switch (self.types.get(part.ty)) {
                    .primitive => |primitive| primitive,
                    .named, .record, .tuple, .tag_union, .list, .box, .func, .erased, .zst => invariant("a Code number's type is no number"),
                };
                writeScalar(graph.bytes(part.dest, size), primitive, scalar);
            },
            .str => |span| {
                switch (self.types.get(part.ty)) {
                    .primitive => |primitive| if (primitive != .str) invariant("a Code string's type is no Str"),
                    .named, .record, .tuple, .tag_union, .list, .box, .func, .erased, .zst => invariant("a Code string's type is no Str"),
                }
                try writeStr(graph, part, self.tree.byteSlice(span));
            },
            .bytes => |span| try self.writeList(graph, part, .{ .bytes = self.tree.byteSlice(span) }),
            .list => |span| try self.writeList(graph, part, .{ .items = self.tree.childSlice(span) }),
            .record => |span| {
                const fields = switch (self.types.get(part.ty)) {
                    .record => |range| self.types.fieldSpan(range),
                    .primitive, .named, .tuple, .tag_union, .list, .box, .func, .erased, .zst => invariant("a Code record's type is no record"),
                };
                const values = self.tree.childSlice(span);
                if (values.len != fields.len) invariant("a Code record has other fields than its type");
                const field_types = try self.gpa.alloc(ConstTypeId, fields.len);
                defer self.gpa.free(field_types);
                for (fields, field_types) |field, *field_ty| field_ty.* = field.ty;
                try self.pushStruct(part, values, field_types);
            },
            .tag => |tag| {
                const tags = switch (self.types.get(part.ty)) {
                    .tag_union => |range| self.types.tagSpan(range),
                    .primitive, .named, .record, .tuple, .list, .box, .func, .erased, .zst => invariant("a Code tag's type is no tag union"),
                };
                // The store interns each label once, so equal ids are equal labels.
                const label = self.names.lookupTagLabel(self.tree.byteSlice(tag.name)) orelse invariant("a Code tag names no tag of its type");
                const index: u32 = for (tags, 0..) |candidate, index| {
                    if (candidate.name == label) break @intCast(index);
                } else invariant("a Code tag names no tag of its type");
                const payload_types = self.types.typeSpan(tags[index].payloads);
                const payloads = self.tree.childSlice(tag.payloads);
                if (payloads.len != payload_types.len) invariant("a Code tag has other payloads than its type");
                const value_layout = layouts_.getLayout(part.layout_idx);
                const payload_layout: layout.Idx = switch (value_layout.tag) {
                    .tag_union => payload: {
                        const data = layouts_.getTagUnionData(value_layout.getTagUnion().idx);
                        data.writeDiscriminant(graph.bytes(part.dest, size).ptr, index, .u64);
                        break :payload layouts_.getTagUnionVariants(data).get(index).payload_layout;
                    },
                    // A union of one tag stores its payload alone.
                    .hole, .dynamic, .scalar, .box, .box_of_zst, .list, .list_of_zst, .struct_, .closure, .erased_callable, .ptr, .zst => part.layout_idx,
                };
                if (payloads.len == 0 or graph.size(payload_layout) == 0) return;
                const payload_part: Part = .{ .node = part.node, .ty = part.ty, .layout_idx = payload_layout, .dest = part.dest };
                if (payloads.len == 1) return self.push(.{ .node = payloads[0], .ty = payload_types[0], .layout_idx = payload_layout, .dest = part.dest });
                try self.pushStruct(payload_part, payloads, payload_types);
            },
        }
    }

    /// Push the components of a struct at `part`, each at its field.
    fn pushStruct(self: *ImageWriter, part: Part, values: []const TreeId, item_types: []const ConstTypeId) Allocator.Error!void {
        const layouts_ = self.layouts();
        const value_layout = layouts_.getLayout(part.layout_idx);
        if (value_layout.tag != .struct_) invariant("a Code product has no struct layout");
        const struct_idx = value_layout.getStruct().idx;
        for (values, item_types, 0..) |value, item_ty, index| {
            const field_layout = layouts_.getStructFieldLayoutByOriginalIndex(struct_idx, @intCast(index));
            if (layouts_.layoutSize(layouts_.getLayout(field_layout)) == 0) continue;
            try self.push(.{
                .node = value,
                .ty = item_ty,
                .layout_idx = field_layout,
                .dest = part.dest.offsetBy(layouts_.getStructFieldOffsetByOriginalIndex(struct_idx, @intCast(index))),
            });
        }
    }

    /// A `Str`: inline when it fits its descriptor, else its bytes behind
    /// a static header, with the descriptor's words bytes, capacity and
    /// length.
    fn writeStr(graph: *Graph, part: Part, text: []const u8) Allocator.Error!void {
        const descriptor_size = builtins.str.RocStr.word_count * graph.word();
        if (text.len < descriptor_size) {
            const descriptor = graph.bytes(part.dest, descriptor_size);
            @memcpy(descriptor[0..text.len], text);
            descriptor[descriptor_size - 1] = builtins.str.RocStr.smallStrFlagByte(text.len);
            return;
        }
        const reserved = try graph.reserveAllocation(.{ .node = part.node, .ty = part.ty, .kind = .str }, text.len, 1, false, null);
        if (reserved.fresh) @memcpy(graph.bytes(reserved.dest, text.len), text);
        try graph.relocate(part.dest, reserved.dest);
        try graph.writeWord(part.dest.offsetBy(graph.word()), builtins.str.RocStr.encodeCapacityForWidth(text.len));
        try graph.writeWord(part.dest.offsetBy(2 * graph.word()), text.len);
    }

    const ListItems = union(enum) { bytes: []const u8, items: []const TreeId };

    /// A `List`: the descriptor's words bytes, length and capacity, and the
    /// items behind a static header.
    fn writeList(self: *ImageWriter, graph: *Graph, part: Part, items: ListItems) Allocator.Error!void {
        const layouts_ = self.layouts();
        const elem_ty = switch (self.types.get(part.ty)) {
            .list => |elem| elem,
            .primitive, .named, .record, .tuple, .tag_union, .box, .func, .erased, .zst => invariant("a Code list's type is no list"),
        };
        const len = switch (items) {
            .bytes => |data| data.len,
            .items => |nodes| nodes.len,
        };
        try graph.writeWord(part.dest.offsetBy(graph.word()), len);
        try graph.writeWord(part.dest.offsetBy(2 * graph.word()), builtins.list.RocList.encodeCapacityForWidth(len));
        const physical = layouts_.getLayout(part.layout_idx);
        switch (physical.tag) {
            .list => {},
            .list_of_zst => return,
            .hole, .dynamic, .scalar, .box, .box_of_zst, .struct_, .closure, .erased_callable, .ptr, .zst, .tag_union => invariant("a Code list has no list layout"),
        }
        if (len == 0) return;
        const elem_layout = physical.getIdx();
        const elem_size = graph.size(elem_layout);
        const contains_refcounted = layouts_.layoutContainsRefcounted(layouts_.getLayout(elem_layout));
        const reserved = try graph.reserveAllocation(.{ .node = part.node, .ty = part.ty, .kind = .list }, elem_size * len, graph.alignment(elem_layout), contains_refcounted, len);
        try graph.relocate(part.dest, reserved.dest);
        if (!reserved.fresh) return;
        switch (items) {
            .bytes => |data| {
                if (elem_size != 1) invariant("a Code byte list's items are not bytes");
                @memcpy(graph.bytes(reserved.dest, len), data);
            },
            .items => |nodes| for (nodes, 0..) |item, index| try self.push(.{
                .node = item,
                .ty = elem_ty,
                .layout_idx = elem_layout,
                .dest = reserved.dest.offsetBy(index * elem_size),
            }),
        }
    }
};

/// Write `scalar` into `bytes`, little-endian, as a number of `primitive`.
fn writeScalar(bytes: []u8, primitive: const_store.Primitive, scalar: const_store.ConstScalar) void {
    switch (scalar) {
        inline .i8, .i16, .i32, .i64, .i128, .u8, .u16, .u32, .u64, .u128, .f32_bits, .f64_bits, .dec_bits => |value, tag| {
            const Int = @Int(.unsigned, @bitSizeOf(@TypeOf(value)));
            if (builtin.mode == .debug) {
                const expected: const_store.Primitive = switch (tag) {
                    .i8 => .i8,
                    .i16 => .i16,
                    .i32 => .i32,
                    .i64 => .i64,
                    .i128 => .i128,
                    .u8 => .u8,
                    .u16 => .u16,
                    .u32 => .u32,
                    .u64 => .u64,
                    .u128 => .u128,
                    .f32_bits => .f32,
                    .f64_bits => .f64,
                    .dec_bits => .dec,
                };
                if (expected != primitive) invariant("a Code number differs from its type");
            }
            if (bytes.len != @sizeOf(Int)) invariant("a Code number differs in size from its layout");
            std.mem.writeInt(Int, bytes[0..@sizeOf(Int)], @bitCast(value), .little);
        },
    }
}

fn invariant(comptime message: []const u8) noreturn {
    base.invariant("code image invariant violated: {s}", .{message});
}
