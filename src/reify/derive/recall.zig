//! Criterion 1 of the gate (`roc-reify-rule-derivation.md` 6.1), knockout
//! recall: each first-order row is knocked out in turn and steps 1 to 4
//! run without it at k = its left side's size + 1. The row counts as found
//! when the rules of the admissible groups join every term the row
//! rewrites, which is what the row's fires test asks of the admitted rule.
//! The runs start from an empty ledger: its entries were triaged with the
//! row on, and an open entry such as `switch_(x0, x1, x1) = x1` is the
//! equation of a row filed against it, which would hide the row's absence.
//! A run whose normal form ends in a driver round that does not lower the
//! measure stops, and that term is the row's result (design 19, (c)): a
//! knockout dependency when the full table normalizes it, and a compiler
//! measure gap when the full table fails on it too.

const std = @import("std");
const reify = @import("reify");
const term = @import("term.zig");
const sig_mod = @import("sig.zig");
const prove = @import("prove.zig");
const generalize = @import("generalize.zig");
const triage = @import("triage.zig");
const loop = @import("loop.zig");
const report = @import("report.zig");
const profile = @import("profile.zig");

const Allocator = std.mem.Allocator;
const Term = term.Term;
const Writer = std.Io.Writer;

/// What knocking out one row found.
pub const Row = struct {
    index: usize,
    /// The smallest left side over the row's first-order instances.
    size: u32,
    /// The size bound the row ran at.
    k: u32,
    /// Irreducible terms without the row that the full table rewrites.
    witnesses: usize,
    /// Witnesses the admissible groups' rules join.
    joined: usize,
    admissible: usize,
    groups: usize,
    /// A witness no admissible rule joins, as text.
    missed: ?[]const u8 = null,
    /// The first admissible rule, as text.
    rule: ?[]const u8 = null,
    /// The term whose normal form did not lower the measure, which stopped
    /// the row's run.
    broken: ?sig_mod.Broken = null,

    /// Whether the row counts as found.
    pub fn found(self: Row) bool {
        return self.witnesses > 0 and self.joined == self.witnesses;
    }
};

// The normal forms of a recall row's table without its knocked-out rows.
// The witnesses of a row step to many of the same terms, so each term's
// normal form is computed once per row and kept in `kept`. The compiler
// state of each normal form allocates in `instance`, reset after it.
const Knocked = struct {
    vars: *const sig_mod.Vars,
    knocked_out: []const bool,
    broken: *sig_mod.BrokenSlot,
    instance: *std.heap.ArenaAllocator,
    kept: Allocator,
    normals: Term.Map(?Term) = .empty,

    fn run(ctx: *anyopaque, arena: Allocator, t: Term) sig_mod.NormalError!?Term {
        const self: *Knocked = @ptrCast(@alignCast(ctx));
        if (self.normals.get(t)) |n| return n;
        const n = n: {
            defer _ = self.instance.reset(.retain_capacity);
            break :n try sig_mod.normalizeSorted(arena, self.instance.allocator(), self.vars.*, t, self.knocked_out, self.broken);
        };
        try self.normals.put(self.kept, try term.dupe(self.kept, t), if (n) |x| try term.dupe(self.kept, x) else null);
        return n;
    }
};

/// Knock out each first-order row from `first` to `last` and measure
/// recall, at a size bound of at most `k_max`, and write the table to `w`:
/// each row as soon as it is done, so a run that stops keeps the rows it
/// finished. Each row's prover shares the engine, `jobs`, `ahead` and `gen_ahead` of `limits`.
/// With `list_groups`, each row's group keys go to stderr, to compare runs.
pub fn run(arena: Allocator, gpa: Allocator, w: *Writer, sig: sig_mod.Signature, k_max: u32, extra_inputs: []const []const reify.eval.Value, first: usize, last: usize, limits: *const prove.Prover, list_groups: bool) (loop.Error || Writer.Error)![]Row {
    const none: [reify.rules.count]bool = @splat(false);
    var out: std.ArrayList(Row) = .empty;
    try writeHeader(w);
    try w.flush();
    for (reify.rules.rules[first .. last + 1], first..) |rule, i| {
        if (rule.tier != .first_order) continue;
        const row_profile = profile.beginRow(i);
        defer row_profile.end();
        // A row's run is large at k = 5; only its row of the table outlives it.
        var row_arena = std.heap.ArenaAllocator.init(profile.wrap(.result, gpa));
        defer row_arena.deinit();
        const ra = row_arena.allocator();
        var row_prover = prove.Prover.init(ra, gpa, limits.engine);
        defer row_prover.deinit();
        row_prover.jobs = limits.jobs;
        row_prover.ahead = limits.ahead;
        row_prover.gen_ahead = limits.gen_ahead;
        const prover = &row_prover;
        var size: u32 = std.math.maxInt(u32);
        for (try term.instances(ra, rule)) |inst| size = @min(size, generalize.size(inst.lhs));
        var knocked = none;
        knocked[i] = true;
        const k = @min(size + 1, k_max);
        var broken: sig_mod.BrokenSlot = .{ .arena = arena };
        const res = loop.run(ra, gpa, prover, sig, k, .{}, extra_inputs, &knocked, .none, &broken) catch |err| switch (err) {
            error.MeasureDidNotFall => {
                try out.append(arena, brokenRow(i, size, k, broken));
                try writeRow(w, out.items[out.items.len - 1]);
                try w.flush();
                continue;
            },
            else => |e| return e,
        };

        if (list_groups) for (res.groups.items) |g| std.debug.print("recall-group: row {d} {s} {s}\n", .{ i, @tagName(g.source), g.key });
        var row: Row = .{ .index = i, .size = size, .k = k, .witnesses = 0, .joined = 0, .admissible = 0, .groups = res.groups.items.len };
        var eqs: std.ArrayList(triage.Equation) = .empty;
        for (res.groups.items) |g| {
            const c = g.class orelse continue;
            switch (c) {
                .f_rule => |f| if (f.row != null) {
                    try eqs.append(ra, .{ .lhs = g.eq.lhs, .rhs = g.eq.rhs, .normalize = true, .conds = g.eq.conds });
                    if (row.rule == null) {
                        var text: Writer.Allocating = .init(arena);
                        try report.writeEq(&text.writer, g.eq);
                        row.rule = text.written();
                    }
                },
                .unoriented, .context, .out_of_scope, .unproved => {},
            }
        }
        row.admissible = eqs.items.len;
        const witness_phase = profile.begin("witness");
        countWitnesses(arena, gpa, &row, res.vars, res.explored.entries, eqs.items, &knocked, &broken) catch |err| switch (err) {
            error.MeasureDidNotFall => {
                witness_phase.end();
                try out.append(arena, brokenRow(i, size, k, broken));
                try writeRow(w, out.items[out.items.len - 1]);
                try w.flush();
                continue;
            },
            else => |e| return e,
        };
        profile.note("witnesses", row.witnesses, 0);
        witness_phase.end();
        try out.append(arena, row);
        try writeRow(w, row);
        try w.flush();
        std.debug.print("recall: row {d} {s}: {d} of {d} witnesses joined, {d} groups\n", .{ i, rule.step, row.joined, row.witnesses, row.groups });
    }
    _ = try writeSummary(w, out.items);
    return out.toOwnedSlice(arena);
}

// The result of row `index` whose run stopped at a normal form that did not
// lower the measure, whose term `broken` holds.
fn brokenRow(index: usize, size: u32, k: u32, broken: sig_mod.BrokenSlot) Row {
    const b = broken.kept.?; // every normal form that gives error.MeasureDidNotFall records its term first
    std.debug.print("recall: row {d} {s}: {s}: `{s}`\n", .{ index, reify.rules.rules[index].step, brokenText(b), b.text });
    return .{ .index = index, .size = size, .k = k, .witnesses = 0, .joined = 0, .admissible = 0, .groups = 0, .broken = b };
}

/// How the report names a broken term.
pub fn brokenText(b: sig_mod.Broken) []const u8 {
    return if (b.gap) "compiler measure gap: the full table fails on it too" else "knockout breaks the fall of another step";
}

/// Count in `row` the entries the full table rewrites (witnesses) and those
/// the rules of `eqs` join, the table without the `knocked_out` rows
/// normalizing between their steps. Each entry's normal forms and steps
/// allocate in a scratch arena reset after it; the normal forms without
/// the knocked-out rows are kept until the count ends, and the first
/// missed witness is kept as text in `arena`.
fn countWitnesses(arena: Allocator, gpa: Allocator, row: *Row, vars: sig_mod.Vars, entries: []const @import("enumerate.zig").Entry, eqs: []const triage.Equation, knocked_out: []const bool, broken: *sig_mod.BrokenSlot) loop.Error!void {
    const none: [reify.rules.count]bool = @splat(false);
    var instance = std.heap.ArenaAllocator.init(profile.wrap(.witness_scratch, gpa));
    defer instance.deinit();
    var kept = std.heap.ArenaAllocator.init(profile.wrap(.witness_normals, gpa));
    defer kept.deinit();
    var norm: Knocked = .{ .vars = &vars, .knocked_out = knocked_out, .broken = broken, .instance = &instance, .kept = kept.allocator() };
    const kn: triage.Normalizer = .{ .ctx = &norm, .run = Knocked.run };
    var scratch_state = std.heap.ArenaAllocator.init(profile.wrap(.witness_scratch, gpa));
    defer scratch_state.deinit();
    for (entries) |e| {
        _ = scratch_state.reset(.retain_capacity);
        const scratch = scratch_state.allocator();
        const full = full: {
            defer _ = instance.reset(.retain_capacity);
            break :full try sig_mod.normalize(scratch, instance.allocator(), vars, e.t, &none, broken);
        };
        if (full.eql(e.t)) continue;
        row.witnesses += 1;
        if (try triage.equalModulo(scratch, e.t, full, eqs, kn, loop.modulo_depth)) {
            row.joined += 1;
        } else if (row.missed == null) {
            var w: Writer.Allocating = .init(arena);
            try term.write(&w.writer, e.t);
            try w.writer.writeAll("` = `");
            try term.write(&w.writer, full);
            row.missed = w.written();
        }
    }
}

test "a witness the admissible rules join counts as joined, and the first one they miss is kept as text" {
    const testing = std.testing;
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    const a = arena_state.allocator();
    var vars = try sig_mod.Vars.base(testing.allocator, sig_mod.find("S1").?);
    defer vars.deinit(testing.allocator);
    // With N13h knocked out, `Bool.not(Bool.not(x0))` is irreducible and
    // the full table rewrites it to `x0`; `Bool.not(x0)` is no witness.
    var knocked: [reify.rules.count]bool = @splat(false);
    for (reify.rules.rules, 0..) |r, i| knocked[i] = std.mem.eql(u8, r.step, "N13h");
    const entries = [_]@import("enumerate.zig").Entry{
        .{ .t = try term.parse(a, "Bool.not(x0)"), .size = 2, .sort = .bool },
        .{ .t = try term.parse(a, "Bool.not(Bool.not(x0))"), .size = 3, .sort = .bool },
    };
    var joined: Row = .{ .index = 0, .size = 3, .k = 4, .witnesses = 0, .joined = 0, .admissible = 1, .groups = 1 };
    const rule = [_]triage.Equation{.{ .lhs = try term.parse(a, "Bool.not(Bool.not(x0))"), .rhs = try term.parse(a, "x0"), .normalize = true, .conds = &.{} }};
    // The count keeps nothing per entry in the arena it is given.
    var kept_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer kept_state.deinit();
    var broken: sig_mod.BrokenSlot = .{ .arena = a };
    try countWitnesses(kept_state.allocator(), testing.allocator, &joined, vars, &entries, &rule, &knocked, &broken);
    try testing.expectEqual(@as(usize, 0), kept_state.queryCapacity());
    try testing.expectEqual(@as(usize, 1), joined.witnesses);
    try testing.expectEqual(@as(usize, 1), joined.joined);
    try testing.expect(joined.found());
    var missed: Row = .{ .index = 0, .size = 3, .k = 4, .witnesses = 0, .joined = 0, .admissible = 0, .groups = 0 };
    try countWitnesses(a, testing.allocator, &missed, vars, &entries, &.{}, &knocked, &broken);
    try testing.expectEqual(@as(usize, 1), missed.witnesses);
    try testing.expectEqual(@as(usize, 0), missed.joined);
    try testing.expectEqualStrings("Bool.not(Bool.not(x0))` = `x0", missed.missed.?);
}

test "a recall row computes each knockout normal form once and keeps it until the count ends" {
    const testing = std.testing;
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    const a = arena_state.allocator();
    var vars = try sig_mod.Vars.base(testing.allocator, sig_mod.find("S1").?);
    defer vars.deinit(testing.allocator);
    var knocked: [reify.rules.count]bool = @splat(false);
    for (reify.rules.rules, 0..) |r, i| knocked[i] = std.mem.eql(u8, r.step, "N13h");
    var broken: sig_mod.BrokenSlot = .{ .arena = a };
    var instance = std.heap.ArenaAllocator.init(testing.allocator);
    defer instance.deinit();
    var kept = std.heap.ArenaAllocator.init(testing.allocator);
    defer kept.deinit();
    var norm: Knocked = .{ .vars = &vars, .knocked_out = &knocked, .broken = &broken, .instance = &instance, .kept = kept.allocator() };
    const texts = [_][]const u8{ "Bool.not(Bool.not(x0))", "Num.I64.plus(x2, 0)", "or_(x2, x2)" };
    for (0..2) |_| for (texts) |text| {
        // Each call gets its term in a fresh arena, which it frees before
        // the next call, so a kept normal form shares no memory with it.
        var scratch = std.heap.ArenaAllocator.init(testing.allocator);
        defer scratch.deinit();
        const t = try term.parse(scratch.allocator(), text);
        const got = try Knocked.run(&norm, scratch.allocator(), t);
        const want = try sig_mod.normalizeSorted(scratch.allocator(), testing.allocator, vars, t, &knocked, &broken);
        try testing.expectEqual(want == null, got == null);
        if (want) |w| try testing.expect(w.eql(got.?));
    };
    try testing.expectEqual(texts.len, norm.normals.count());
    // `or_(x2, x2)` is not well sorted: `x2` is an integer variable of S1.
    try testing.expect(norm.normals.get(try term.parse(a, "or_(x2, x2)")).? == null);
}

/// Write the recall table. Returns the number of rows found.
pub fn write(w: *Writer, rows: []const Row) Writer.Error!usize {
    try writeHeader(w);
    for (rows) |r| try writeRow(w, r);
    return writeSummary(w, rows);
}

fn writeHeader(w: *Writer) Writer.Error!void {
    try w.writeAll("# reify-rules knockout recall (criterion 1)\n\n| Row | Step | Left size | k | Witnesses | Joined | Admissible groups | Groups | Found | First admissible rule | Missed witness |\n|---|---|---|---|---|---|---|---|---|---|---|\n");
}

fn writeRow(w: *Writer, r: Row) Writer.Error!void {
    if (r.broken) |b| {
        try w.print("| {d} | {s} | {d} | {d} | | | | | no: {s} | | `{s}` |\n", .{ r.index, reify.rules.rules[r.index].step, r.size, r.k, brokenText(b), b.text });
        return;
    }
    try w.print("| {d} | {s} | {d} | {d} | {d} | {d} | {d} | {d} | {s} | ", .{ r.index, reify.rules.rules[r.index].step, r.size, r.k, r.witnesses, r.joined, r.admissible, r.groups, if (r.found()) "yes" else "no" });
    if (r.rule) |eq| try w.print("`{s}`", .{eq});
    try w.writeAll(" | ");
    if (r.missed) |m| try w.print("`{s}`", .{m});
    try w.writeAll(" |\n");
}

fn writeSummary(w: *Writer, rows: []const Row) Writer.Error!usize {
    var found: usize = 0;
    for (rows) |r| found += @intFromBool(r.found());
    try w.print("\n{d} of {d} rows found.\n", .{ found, rows.len });
    var gaps: usize = 0;
    for (rows) |r| if (r.broken) |b| if (b.gap) {
        if (gaps == 0) try w.writeAll("\n## Compiler measure gaps\n\nWith every row on, the normal form of each of these terms ends in a driver round that does not lower the measure: a compiler bug.\n\n");
        gaps += 1;
        try w.print("- row {d} {s}: `{s}`\n", .{ r.index, reify.rules.rules[r.index].step, b.text });
    };
    return found;
}

test "a knockout term whose normal form does not lower the measure is a knockout dependency when the full table normalizes it" {
    const testing = std.testing;
    var arena_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena_state.deinit();
    const a = arena_state.allocator();
    var vars = try sig_mod.Vars.base(testing.allocator, sig_mod.find("S1").?);
    defer vars.deinit(testing.allocator);
    // With N13t's tag switch row knocked out, N13v sinks the chain under its
    // `Bool.not` into a tag switch, which only that row pushes the negation
    // into: `negated_connectives` rises in the round.
    var knocked: [reify.rules.count]bool = @splat(false);
    knocked[16] = true;
    try testing.expectEqualStrings("N13t", reify.rules.rules[16].step);
    const text = "Bool.is_eq(switch_(x5, x1, True), or_(Bool.not(x0), switch_(x5, x1, True)))";
    const t = try term.parse(a, text);
    var broken: sig_mod.BrokenSlot = .{ .arena = a };
    try testing.expectError(error.MeasureDidNotFall, sig_mod.normalize(a, testing.allocator, vars, t, &knocked, &broken));
    const b = broken.kept.?;
    try testing.expectEqualStrings(text, b.text);
    try testing.expect(!b.gap);
    const none: [reify.rules.count]bool = @splat(false);
    var clean: sig_mod.BrokenSlot = .{ .arena = a };
    _ = try sig_mod.normalize(a, testing.allocator, vars, t, &none, &clean);
    try testing.expect(clean.kept == null);
}

test "the recall table gives a broken row its result, and a compiler measure gap its own section" {
    const testing = std.testing;
    var w: Writer.Allocating = .init(testing.allocator);
    defer w.deinit();
    const rows = [_]Row{
        .{ .index = 16, .size = 3, .k = 4, .witnesses = 0, .joined = 0, .admissible = 0, .groups = 0, .broken = .{ .text = "t1", .gap = false } },
        .{ .index = 32, .size = 3, .k = 4, .witnesses = 0, .joined = 0, .admissible = 0, .groups = 0, .broken = .{ .text = "t2", .gap = true } },
    };
    try testing.expectEqual(@as(usize, 0), try write(&w.writer, &rows));
    const out = w.written();
    try testing.expect(std.mem.find(u8, out, "| 16 | N13t | 3 | 4 | | | | | no: knockout breaks the fall of another step | | `t1` |") != null);
    try testing.expect(std.mem.find(u8, out, "| 32 | N13o | 3 | 4 | | | | | no: compiler measure gap: the full table fails on it too | | `t2` |") != null);
    try testing.expect(std.mem.find(u8, out, "## Compiler measure gaps") != null);
    try testing.expect(std.mem.find(u8, out, "- row 32 N13o: `t2`") != null);
    try testing.expect(std.mem.find(u8, out, "- row 16") == null);
}
