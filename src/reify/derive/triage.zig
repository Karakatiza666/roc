//! Triage (`roc-reify-rule-derivation.md` 3.5 and 3.6): the ledger at run
//! time, the search that drops a pair equal modulo the ledger's equations,
//! and the three commands that write the table and the ledger.

const std = @import("std");
const reify = @import("reify");
const term = @import("term.zig");
const generalize = @import("generalize.zig");
const sig_mod = @import("sig.zig");
const prove = @import("prove.zig");

const Allocator = std.mem.Allocator;
const Term = term.Term;
const Ledger = reify.ledger.Ledger;
const Entry = reify.ledger.Entry;

/// Where the triage commands write the ledger, relative to the repository root.
pub const ledger_path = "src/reify/rules/ledger.zon";
/// Where `--admit` writes a row, relative to the repository root.
pub const table_path = "src/reify/rules/table.zig";

/// An equation of the ledger, parsed.
pub const Equation = struct {
    lhs: Term,
    rhs: Term,
    /// Whether a step by the equation is normalized after. A rejected entry
    /// relates normal forms that deliberately differ, so its step must land
    /// on a normal form: where the table rewrites the result, the table
    /// misses a row for the other side, such as `plus(x, 0) = x` beside
    /// `plus(0, x) = x` under the rejected commutativity of `plus`. An open
    /// entry stands for an algorithm still to come, which normalizes.
    normalize: bool,
    /// The conditions a step checks on the match (`Entry.conds`).
    conds: []const generalize.Cond = &.{},
};

/// The equations of the rejected and open entries from `sources`. A
/// signature's entries name its sorts' members, such as `tag#1` for `B`, so
/// they do not apply to step 1's pattern terms.
pub fn equations(arena: Allocator, ledger: Ledger, sources: []const []const u8) term.ParseError![]const Equation {
    var out: std.ArrayList(Equation) = .empty;
    for ([_][]const Entry{ ledger.rejected, ledger.open }, [_]bool{ false, true }) |list, normalize| for (list) |e| {
        for (sources) |src| {
            if (std.mem.eql(u8, src, e.source)) break;
        } else continue;
        const conds = if (e.conds.len == 0) &.{} else (try parseConds(arena, e.conds)).conds;
        try out.append(arena, .{ .lhs = try term.parse(arena, e.lhs), .rhs = try term.parse(arena, e.rhs), .normalize = normalize, .conds = conds });
    };
    return out.toOwnedSlice(arena);
}

/// The conditions of a ledger entry and the sorts of its variables
/// (`Entry.conds`).
pub const EntryConds = struct {
    conds: []const generalize.Cond,
    /// The sort of variable `xi` at index `i`.
    sorts: []const sig_mod.Sort,
};

/// The text `Entry.conds` holds for `conds` over the variables `order`, in
/// the order the entry's sides rename them, whose sorts `vars` gives.
pub fn writeConds(arena: Allocator, conds: []const generalize.Cond, order: []const term.Var, vars: sig_mod.Vars) Allocator.Error![]const u8 {
    var out: std.Io.Writer.Allocating = .init(arena);
    const w = &out.writer;
    for (conds) |c| {
        switch (c) {
            .int_owner => w.writeAll("[o0 integer] ") catch return error.OutOfMemory,
            .speculatable, .is_lit, .nonzero_lit => |v| w.print("[x{d} {t}] ", .{ std.mem.findScalar(term.Var, order, v).?, c }) catch return error.OutOfMemory,
        }
    }
    w.writeAll(":") catch return error.OutOfMemory;
    for (order, 0..) |v, i| w.print(" x{d}:{t}", .{ i, vars.of(v) }) catch return error.OutOfMemory;
    return out.written();
}

/// Parse the text `writeConds` writes.
pub fn parseConds(arena: Allocator, text: []const u8) term.ParseError!EntryConds {
    var conds: std.ArrayList(generalize.Cond) = .empty;
    var sorts: std.ArrayList(sig_mod.Sort) = .empty;
    const colon = std.mem.findScalar(u8, text, ':') orelse return error.InvalidTerm;
    var it = std.mem.tokenizeScalar(u8, text[0..colon], ']');
    while (it.next()) |raw| {
        const c = std.mem.trim(u8, raw, " [");
        if (c.len == 0) continue;
        if (std.mem.eql(u8, c, "o0 integer")) {
            try conds.append(arena, .int_owner);
            continue;
        }
        const space = std.mem.findScalar(u8, c, ' ') orelse return error.InvalidTerm;
        const v = try varOf(c[0..space]);
        const kind = std.meta.stringToEnum(std.meta.Tag(generalize.Cond), c[space + 1 ..]) orelse return error.InvalidTerm;
        try conds.append(arena, switch (kind) {
            .speculatable => .{ .speculatable = v },
            .is_lit => .{ .is_lit = v },
            .nonzero_lit => .{ .nonzero_lit = v },
            .int_owner => return error.InvalidTerm,
        });
    }
    var vs = std.mem.tokenizeScalar(u8, text[colon + 1 ..], ' ');
    while (vs.next()) |pair| {
        const sep = std.mem.findScalar(u8, pair, ':') orelse return error.InvalidTerm;
        if (try varOf(pair[0..sep]) != sorts.items.len) return error.InvalidTerm;
        try sorts.append(arena, std.meta.stringToEnum(sig_mod.Sort, pair[sep + 1 ..]) orelse return error.InvalidTerm);
    }
    for (conds.items) |c| switch (c) {
        .int_owner => {},
        .speculatable, .is_lit, .nonzero_lit => |v| if (v >= sorts.items.len) return error.InvalidTerm,
    };
    return .{ .conds = try conds.toOwnedSlice(arena), .sorts = try sorts.toOwnedSlice(arena) };
}

fn varOf(text: []const u8) term.ParseError!term.Var {
    if (text.len < 2 or text[0] != 'x') return error.InvalidTerm;
    return std.fmt.parseInt(term.Var, text[1..], 10) catch error.InvalidTerm;
}

/// The first conditional entry of `ledger` from `sources` whose equation
/// `prover` does not prove under its conditions, or null: a stored
/// condition is proved on every run, not trusted.
pub fn unprovedConds(arena: Allocator, prover: *prove.Prover, ledger: Ledger, sources: []const []const u8) prove.Error!?Entry {
    // Every entry's queries go to the engine first, so they run in
    // parallel; the proofs then read them in order.
    var hints: prove.Prover.Hints = .{};
    defer prover.releaseHints(&hints);
    for ([_]bool{ true, false }) |hint| for ([_][]const Entry{ ledger.rejected, ledger.open }) |list| for (list) |e| {
        if (e.conds.len == 0) continue;
        for (sources) |src| {
            if (std.mem.eql(u8, src, e.source)) break;
        } else continue;
        const claim = (try condClaim(arena, e)) orelse return e;
        if (hint) {
            try prover.hint(&hints, claim.vars, &.{claim.claim});
            continue;
        }
        switch (try prover.equation(claim.vars, claim.claim.l, claim.claim.r, claim.claim.assume, claim.claim.widths)) {
            .proved => {},
            .refuted, .unknown => return e,
        }
    };
    return null;
}

// The claim of a conditional entry, or null when the entry does not parse.
fn condClaim(arena: Allocator, e: Entry) Allocator.Error!?struct { vars: sig_mod.Vars, claim: prove.Prover.Claim } {
    const parsed = parseConds(arena, e.conds) catch return null;
    var vars: sig_mod.Vars = .{};
    try vars.sorts.appendSlice(arena, parsed.sorts);
    const eq: generalize.Equation = .{ .lhs = term.parse(arena, e.lhs) catch return null, .rhs = term.parse(arena, e.rhs) catch return null, .conds = parsed.conds };
    const widths: prove.Widths = for (parsed.conds) |c| {
        if (c == .int_owner) break .every_int;
    } else .i64_only;
    return .{ .vars = vars, .claim = .{ .l = eq.lhs, .r = eq.rhs, .assume = try eq.assumptions(arena), .widths = widths } };
}

/// Normalizes a term of one source.
pub const Normalizer = struct {
    ctx: *anyopaque,
    /// The normal form of `t`, or null when `t` is not well sorted in the
    /// source. An equation side that is a variable matches a subterm of any
    /// sort, so a step can put the other side where its sort does not fit,
    /// such as `or_(x, x)` for a union `x` by `or_(x0, x0) = x0`.
    run: *const fn (ctx: *anyopaque, arena: Allocator, t: Term) sig_mod.NormalError!?Term,
};

const Match = struct {
    map: std.ArrayList(?Term) = .empty,
    owners: [term.owner_bound]?reify.prims.Owner = @splat(null),

    // Forget every binding, keeping the map's capacity.
    fn clear(self: *Match) void {
        self.map.clearRetainingCapacity();
        self.owners = @splat(null);
    }

    fn bind(self: *Match, arena: Allocator, v: term.Var, t: Term) Allocator.Error!bool {
        while (self.map.items.len <= v) try self.map.append(arena, null);
        if (self.map.items[v]) |b| return b.eql(t);
        self.map.items[v] = t;
        return true;
    }
};

// One-way matching of an equation side against a term.
fn match(arena: Allocator, m: *Match, pat: Term, t: Term) Allocator.Error!bool {
    const p = switch (pat) {
        .var_ => |v| return m.bind(arena, v, t),
        .app => |p| p,
    };
    const x = switch (t) {
        .var_ => return false,
        .app => |x| x,
    };
    if (p.sym.op != x.sym.op or p.sym.method != x.sym.method or p.sym.lit != x.sym.lit or p.sym.int != x.sym.int or p.sym.index != x.sym.index) return false;
    if (p.sym.owner) |po| {
        const xo = x.sym.owner orelse return false;
        const concrete = switch (xo) {
            .fixed => |o| o,
            .bind => return false,
        };
        switch (po) {
            .fixed => |o| if (o != concrete) return false,
            .bind => |k| {
                if (m.owners[k]) |b| {
                    if (b != concrete) return false;
                } else m.owners[k] = concrete;
            },
        }
    }
    if (p.args.len != x.args.len) return false;
    for (p.args, x.args) |a, b| if (!try match(arena, m, a, b)) return false;
    return true;
}

// `t` with the match applied; null when `t` reads a variable the match did not bind.
fn instantiate(arena: Allocator, m: *const Match, t: Term) Allocator.Error!?Term {
    const x = switch (t) {
        .var_ => |v| return if (v < m.map.items.len) m.map.items[v] else null,
        .app => |x| x,
    };
    var sym = x.sym;
    if (sym.owner) |o| switch (o) {
        .bind => |k| sym.owner = .{ .fixed = m.owners[k] orelse return null },
        .fixed => {},
    };
    const args = try arena.alloc(Term, x.args.len);
    for (x.args, args) |a, *o| o.* = (try instantiate(arena, m, a)) orelse return null;
    return .{ .app = .{ .sym = sym, .args = args } };
}

fn condsHold(m: *const Match, conds: []const generalize.Cond) bool {
    for (conds) |c| {
        const holds = switch (c) {
            // After a step is built, owner 0 is unbound only when no side names
            // it, as in a literal switch's equation: the condition then fixes
            // no owner and holds of every match (`main.zig` entryOf).
            .int_owner => if (m.owners[0]) |o| o.int() != null else true,
            // A variable the matched side does not read leaves the step unbuilt.
            .is_lit, .nonzero_lit, .speculatable => |v| if (boundTo(m, v)) |t| switch (c) {
                .is_lit => isLit(t),
                .nonzero_lit => isLit(t) and (t.app.sym.int orelse 0) != 0,
                .speculatable => speculatable(t),
                .int_owner => unreachable, // the outer prong selects only these three conditions
            } else false,
        };
        if (!holds) return false;
    }
    return true;
}

fn boundTo(m: *const Match, v: term.Var) ?Term {
    return if (v < m.map.items.len) m.map.items[v] else null;
}

fn isLit(t: Term) bool {
    return t == .app and t.app.sym.op == .lit;
}

// Whether `t` never crashes, as the builder's speculatable flag has it: a
// variable is assumed speculatable, and only a builtin can crash in a signature term.
fn speculatable(t: Term) bool {
    const x = switch (t) {
        .var_ => return true,
        .app => |x| x,
    };
    if (x.sym.op == .prim) {
        const owner = switch (x.sym.owner.?) {
            .fixed => |o| o,
            .bind => unreachable, // signature prims carry a fixed owner, never a bound owner variable
        };
        if (!reify.prims.get(reify.prims.find(owner, x.sym.method.?).?).speculatable) return false;
    }
    for (x.args) |a| if (!speculatable(a)) return false;
    return true;
}

// The subterm of `t` at `path`, or null where `t` has no such position.
fn subterm(t: Term, path: []const u8) ?Term {
    var cur = t;
    for (path) |i| {
        const x = switch (cur) {
            .var_ => return null,
            .app => |x| x,
        };
        if (i >= x.args.len) return null;
        cur = x.args[i];
    }
    return cur;
}

fn positions(arena: Allocator, t: Term, prefix: []const u8, out: *std.ArrayList([]const u8)) Allocator.Error!void {
    const x = switch (t) {
        .var_ => return,
        .app => |x| x,
    };
    try out.append(arena, prefix);
    for (x.args, 0..) |a, i| {
        const p = try arena.alloc(u8, prefix.len + 1);
        @memcpy(p[0..prefix.len], prefix);
        p[prefix.len] = @intCast(i);
        try positions(arena, a, p, out);
    }
}

/// Whether the normal forms `a` and `b` are equal modulo `eqs`: the terms
/// one ledger step in either direction reaches from `a`, each normalized
/// (or, for a rejected entry, required to be normal already),
/// searched to `depth` steps and to a size bound, which keeps the search
/// finite. The search runs from each side, because normalizing after a step
/// cannot undo a rewrite, so a step can apply to one side and not the other.
pub fn equalModulo(arena: Allocator, a: Term, b: Term, eqs: []const Equation, norm: Normalizer, depth: u32) sig_mod.NormalError!bool {
    if (a.eql(b)) return true;
    if (eqs.len == 0) return false;
    // A normal form is a function of its term, and the two searches step to
    // many of the same terms, so each is normalized once.
    var normals: Term.Map(?Term) = .empty;
    return try reaches(arena, a, b, eqs, norm, depth, &normals) or try reaches(arena, b, a, eqs, norm, depth, &normals);
}

fn reaches(arena: Allocator, a: Term, b: Term, eqs: []const Equation, norm: Normalizer, depth: u32, normals: *Term.Map(?Term)) sig_mod.NormalError!bool {
    const bound = @max(generalize.size(a), generalize.size(b)) + 3;
    var frontier: std.ArrayList(Term) = .empty;
    var seen: Term.Map(void) = .empty;
    try frontier.append(arena, a);
    try seen.put(arena, a, {});
    // One match state serves every try: a step copies what it reads out of it.
    var m: Match = .{};
    var step: u32 = 0;
    while (step < depth and frontier.items.len > 0) : (step += 1) {
        var next: std.ArrayList(Term) = .empty;
        for (frontier.items) |t| {
            var paths: std.ArrayList([]const u8) = .empty;
            try positions(arena, t, &.{}, &paths);
            for (paths.items) |path| for (eqs) |eq| for ([2][2]Term{ .{ eq.lhs, eq.rhs }, .{ eq.rhs, eq.lhs } }) |dir| {
                m.clear();
                if (!try match(arena, &m, dir[0], term.at(t, path))) continue;
                const with = (try instantiate(arena, &m, dir[1])) orelse blk: {
                    // A variable only the target side reads, as in
                    // `div_trunc(x0, 0) = div_trunc(x1, 0)`, takes the goal's subterm there.
                    const goal = subterm(b, path) orelse continue;
                    if (!try match(arena, &m, dir[1], goal)) continue;
                    break :blk (try instantiate(arena, &m, dir[1])).?;
                };
                if (!condsHold(&m, eq.conds)) continue;
                const replaced = try term.replaceAt(arena, t, path, with);
                const normal = normals.get(replaced) orelse fresh: {
                    const computed = try norm.run(norm.ctx, arena, replaced);
                    try normals.put(arena, replaced, computed);
                    break :fresh computed;
                };
                const n = normal orelse continue;
                if (!eq.normalize and !n.eql(replaced)) continue;
                if (n.eql(b)) return true;
                if (generalize.size(n) > bound) continue;
                if ((try seen.getOrPut(arena, n)).found_existing) continue;
                try next.append(arena, n);
            };
        }
        frontier = next;
    }
    return false;
}

/// What reading and writing the tool's files can fail with.
pub const FileError = std.Io.Dir.ReadFileAllocError || std.Io.Dir.WriteFileError || std.Io.Writer.Error || error{ ParseZon, TableNotFound };

/// Parse ZON `text` into the arena.
fn parseZon(comptime T: type, arena: Allocator, text: [:0]const u8) error{ OutOfMemory, ParseZon }!T {
    var diagnostics: std.zon.parse.Diagnostics = .{ .errors = &.{} };
    return std.zon.parse.fromSlice(T, .{ .gpa = arena, .arena = arena, .source = text, .diagnostics = &diagnostics });
}

/// Read the ledger from `ledger_path`.
pub fn load(arena: Allocator, io: std.Io) FileError!Ledger {
    const text = try std.Io.Dir.cwd().readFileAllocOptions(io, ledger_path, arena, .limited(1 << 24), .of(u8), 0);
    return parseZon(Ledger, arena, text);
}

/// Write `ledger` to `ledger_path`.
pub fn save(arena: Allocator, io: std.Io, ledger: Ledger) FileError!void {
    var out: std.Io.Writer.Allocating = .init(arena);
    try out.writer.writeAll("// Written by `zig build reify-rules -- --admit|--ledger|--file`; see ledger.zig.\n");
    try std.zon.stringify.serialize(ledger, .{}, &out.writer);
    try out.writer.writeAll("\n");
    try std.Io.Dir.cwd().writeFile(io, .{ .sub_path = ledger_path, .data = out.written() });
}

/// A list of the ledger that takes entries.
pub const List = enum { rejected, open };

/// `ledger` with `entry` appended to its rejected or open list.
pub fn withEntry(arena: Allocator, ledger: Ledger, list: List, entry: Entry) Allocator.Error!Ledger {
    var out = ledger;
    switch (list) {
        .rejected => out.rejected = try std.mem.concat(arena, Entry, &.{ ledger.rejected, &.{entry} }),
        .open => out.open = try std.mem.concat(arena, Entry, &.{ ledger.open, &.{entry} }),
    }
    return out;
}

/// Insert `row` as the last row of the table in `table_path`.
pub fn admitRow(arena: Allocator, io: std.Io, row: []const u8) FileError!void {
    const text = try std.Io.Dir.cwd().readFileAlloc(io, table_path, arena, .limited(1 << 24));
    const start = std.mem.find(u8, text, "pub const rules = [_]Rule{") orelse return error.TableNotFound;
    const close = std.mem.findPos(u8, text, start, "\n};\n") orelse return error.TableNotFound;
    const out = try std.mem.concat(arena, u8, &.{ text[0 .. close + 1], row, text[close + 1 ..] });
    try std.Io.Dir.cwd().writeFile(io, .{ .sub_path = table_path, .data = out });
}

/// Where `--admit` records the witness each admitted row's tests build.
pub const derived_path = "src/reify/derive/derived.zon";

/// The witness of one admitted row (`derived_test.zig`).
pub const DerivedTest = struct {
    step: []const u8,
    signature: []const u8,
    /// A term the row rewrites, over the signature's base variables.
    lhs: []const u8,
    /// A term with the same normal form.
    rhs: []const u8,
};

/// Append `t` to `derived_path`.
pub fn addDerivedTest(arena: Allocator, io: std.Io, t: DerivedTest) FileError!void {
    const source = try std.Io.Dir.cwd().readFileAllocOptions(io, derived_path, arena, .limited(1 << 24), .of(u8), 0);
    const old = try parseZon([]const DerivedTest, arena, source);
    var out: std.Io.Writer.Allocating = .init(arena);
    try out.writer.writeAll("// The witnesses of admitted rows, appended by `--admit`; see derived_test.zig.\n");
    try std.zon.stringify.serialize(try std.mem.concat(arena, DerivedTest, &.{ old, &.{t} }), .{}, &out.writer);
    try out.writer.writeAll("\n");
    try std.Io.Dir.cwd().writeFile(io, .{ .sub_path = derived_path, .data = out.written() });
}

/// Where counterexamples accumulate (3.3).
pub const inputs_path = "src/reify/derive/inputs.zon";

/// One assignment of `inputs.zon`: a value per base variable of the signature.
pub const Input = struct {
    signature: []const u8,
    values: []const []const u8,
};

/// Read `inputs_path`.
pub fn loadInputs(arena: Allocator, io: std.Io) FileError![]const Input {
    const text = try std.Io.Dir.cwd().readFileAllocOptions(io, inputs_path, arena, .limited(1 << 24), .of(u8), 0);
    return parseZon([]const Input, arena, text);
}

/// Write `inputs` to `inputs_path`.
pub fn saveInputs(arena: Allocator, io: std.Io, inputs: []const Input) FileError!void {
    var out: std.Io.Writer.Allocating = .init(arena);
    try out.writer.writeAll("// Counterexamples step 3 found, appended by `zig build reify-rules`; see fingerprint.zig.\n");
    try std.zon.stringify.serialize(inputs, .{}, &out.writer);
    try out.writer.writeAll("\n");
    try std.Io.Dir.cwd().writeFile(io, .{ .sub_path = inputs_path, .data = out.written() });
}

/// The two sides of `eq` as text, with variables renamed in order of first occurrence.
pub fn sides(arena: Allocator, lhs: Term, rhs: Term) Allocator.Error![2][]const u8 {
    var order: std.ArrayList(term.Var) = .empty;
    try occurrences(arena, lhs, &order);
    try occurrences(arena, rhs, &order);
    var out: [2][]const u8 = undefined;
    for (&out, [2]Term{ lhs, rhs }) |*o, t| {
        var w: std.Io.Writer.Allocating = .init(arena);
        term.writeRenamed(&w.writer, t, order.items) catch return error.OutOfMemory;
        o.* = w.written();
    }
    return out;
}

/// The variables of `lhs` and `rhs` in the order `sides` renames them.
pub fn varOrder(arena: Allocator, lhs: Term, rhs: Term) Allocator.Error![]const term.Var {
    var out: std.ArrayList(term.Var) = .empty;
    try occurrences(arena, lhs, &out);
    try occurrences(arena, rhs, &out);
    return out.items;
}

fn occurrences(arena: Allocator, t: Term, order: *std.ArrayList(term.Var)) Allocator.Error!void {
    switch (t) {
        .var_ => |v| if (std.mem.findScalar(term.Var, order.items, v) == null) try order.append(arena, v),
        .app => |x| for (x.args) |a| try occurrences(arena, a, order),
    }
}

/// The text of a term.
pub fn textOf(arena: Allocator, t: Term) Allocator.Error![]const u8 {
    var w: std.Io.Writer.Allocating = .init(arena);
    term.write(&w.writer, t) catch return error.OutOfMemory;
    return w.written();
}

const testing = std.testing;

test "a commutativity pair is equal modulo the ledger's commutativity equation, at any position" {
    // The normal form keeps operand order (normal-form 7.2), so the
    // equation is the ledger's to state.
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const eqs = [_]Equation{.{ .lhs = try term.parse(a, "and_(x0, x1)"), .rhs = try term.parse(a, "and_(x1, x0)"), .normalize = false }};
    var dummy: u8 = 0;
    const norm: Normalizer = .{ .ctx = &dummy, .run = tableNorm };
    const l = try term.parse(a, "switch_(and_(x0, x66), x130, x131)");
    const r = try term.parse(a, "switch_(and_(x66, x0), x130, x131)");
    try testing.expect(try equalModulo(a, l, r, &eqs, norm, 2));
    try testing.expect(!try equalModulo(a, l, r, &.{}, norm, 2));
}

test "a step binds a variable only its target side reads to the goal's subterm there" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const eqs = [_]Equation{.{ .lhs = try term.parse(a, "o0.div_trunc(x0, 0)"), .rhs = try term.parse(a, "o0.div_trunc(x1, 0)"), .normalize = false }};
    const Same = struct {
        fn run(_: *anyopaque, _: Allocator, t: Term) sig_mod.NormalError!?Term {
            return t;
        }
    };
    var dummy: u8 = 0;
    const norm: Normalizer = .{ .ctx = &dummy, .run = Same.run };
    const l = try term.parse(a, "Num.I64.plus(Num.I64.div_trunc(x2, 0), x3)");
    try testing.expect(try equalModulo(a, l, try term.parse(a, "Num.I64.plus(Num.I64.div_trunc(Num.I64.times(x2, x3), 0), x3)"), &eqs, norm, 1));
    try testing.expect(!try equalModulo(a, l, try term.parse(a, "Num.I64.plus(Num.I64.div_trunc(x2, 1), x3)"), &eqs, norm, 1));
}

test "a step that applies to one side only is found from that side" {
    // The equation's right side drops `x1`, so it rewrites only left to
    // right, and only `and_(x2, x3)` has a position it matches.
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const eqs = [_]Equation{.{ .lhs = try term.parse(a, "and_(x0, x1)"), .rhs = try term.parse(a, "x0"), .normalize = true }};
    var dummy: u8 = 0;
    const norm: Normalizer = .{ .ctx = &dummy, .run = tableNorm };
    try testing.expect(try equalModulo(a, try term.parse(a, "x2"), try term.parse(a, "and_(x2, x3)"), &eqs, norm, 2));
}

test "a rejected step must land on a normal form" {
    // T1.9 folds `plus(0, x)` only, so `plus(x, 0)` reaches `x` through the
    // rejected commutativity only by normalizing after it.
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var dummy: u8 = 0;
    const norm: Normalizer = .{ .ctx = &dummy, .run = tableNorm };
    const l = try term.parse(a, "Num.I64.plus(x2, 0)");
    const r = try term.parse(a, "x2");
    const lhs = try term.parse(a, "o0.plus(x0, x1)");
    const rhs = try term.parse(a, "o0.plus(x1, x0)");
    try testing.expect(!try equalModulo(a, l, r, &.{.{ .lhs = lhs, .rhs = rhs, .normalize = false }}, norm, 2));
    try testing.expect(try equalModulo(a, l, r, &.{.{ .lhs = lhs, .rhs = rhs, .normalize = true }}, norm, 2));
}

test "a step that puts a side where its sort does not fit is not taken" {
    // `x0 -> or_(x0, x0)` matches the union `tag#1()`, and `payload#0(or_(tag#1(), tag#1()))` does not build.
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const Norm = struct {
        vars: sig_mod.Vars,
        fn run(ctx: *anyopaque, ar: Allocator, t: Term) sig_mod.NormalError!?Term {
            const self: *@This() = @ptrCast(@alignCast(ctx));
            const none: [reify.rules.count]bool = @splat(false);
            var broken: sig_mod.BrokenSlot = .{ .arena = ar };
            return sig_mod.normalizeSorted(ar, testing.allocator, self.vars, t, &none, &broken);
        }
    };
    var n: Norm = .{ .vars = try sig_mod.Vars.base(a, sig_mod.find("S1").?) };
    const norm: Normalizer = .{ .ctx = &n, .run = Norm.run };
    const eqs = [_]Equation{.{ .lhs = try term.parse(a, "or_(x0, x0)"), .rhs = try term.parse(a, "x0"), .normalize = true }};
    try testing.expect(!try equalModulo(a, try term.parse(a, "payload#0(tag#1())"), try term.parse(a, "x2"), &eqs, norm, 2));
    try testing.expect(try equalModulo(a, try term.parse(a, "or_(x0, x0)"), try term.parse(a, "x0"), &eqs, norm, 2));
}

test "a step by a conditional equation is taken only where its conditions hold" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const Same = struct {
        fn run(_: *anyopaque, _: Allocator, t: Term) sig_mod.NormalError!?Term {
            return t;
        }
    };
    var dummy: u8 = 0;
    const norm: Normalizer = .{ .ctx = &dummy, .run = Same.run };
    const eqs = [_]Equation{.{ .lhs = try term.parse(a, "o0.minus(x0, x0)"), .rhs = try term.parse(a, "0"), .normalize = true, .conds = &.{ .{ .speculatable = 0 }, .int_owner } }};
    const zero = try term.parse(a, "0");
    try testing.expect(try equalModulo(a, try term.parse(a, "Num.I64.minus(x2, x2)"), zero, &eqs, norm, 1));
    // `plus` crashes on overflow, so its difference with itself is not always 0.
    try testing.expect(!try equalModulo(a, try term.parse(a, "Num.I64.minus(Num.I64.plus(x2, 1), Num.I64.plus(x2, 1))"), zero, &eqs, norm, 1));
}

test "an integer-owner equation whose sides name no owner, as a literal switch's, steps" {
    // Recall row 24 (N13g) on S2: generalization adds the condition for a
    // literal switch, whose term has no owner symbol to bind.
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const Same = struct {
        fn run(_: *anyopaque, _: Allocator, t: Term) sig_mod.NormalError!?Term {
            return t;
        }
    };
    var dummy: u8 = 0;
    const norm: Normalizer = .{ .ctx = &dummy, .run = Same.run };
    const eqs = [_]Equation{.{ .lhs = try term.parse(a, "switch_#1(x2, x5, x0, x0)"), .rhs = try term.parse(a, "x0"), .normalize = true, .conds = &.{.int_owner} }};
    try testing.expect(try equalModulo(a, try term.parse(a, "switch_#1(x3, 0, x1, x1)"), try term.parse(a, "x1"), &eqs, norm, 1));
}

fn tableNorm(_: *anyopaque, ar: Allocator, t: Term) sig_mod.NormalError!?Term {
    const cp = @import("cp.zig");
    const none: [reify.rules.count]bool = @splat(false);
    var broken: sig_mod.BrokenSlot = .{ .arena = ar };
    return cp.normalizeTyped(ar, testing.allocator, t, &none, &broken);
}

test "step 1 on the current table: every unjoined critical pair is equal modulo the ledger" {
    // `roc-reify-rule-derivation.md` 4: the check every `zig build test` runs.
    const cp = @import("cp.zig");
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const none: [reify.rules.count]bool = @splat(false);
    const eqs = try equations(a, reify.ledger.current, &.{"step1"});
    var dummy: u8 = 0;
    const norm: Normalizer = .{ .ctx = &dummy, .run = tableNorm };
    var broken: sig_mod.BrokenSlot = .{ .arena = a };
    const pairs = try cp.all(a, testing.allocator, &none, &broken);
    try testing.expect(pairs.len > 0);
    var left: usize = 0;
    for (pairs) |p| {
        if (p.status != .unjoined) continue;
        if (try equalModulo(a, p.normal[0], p.normal[1], eqs, norm, 2)) continue;
        std.debug.print("unjoined, and not in the ledger: {s} = {s}\n", .{ try textOf(a, p.normal[0]), try textOf(a, p.normal[1]) });
        left += 1;
    }
    try testing.expectEqual(@as(usize, 0), left);
}

test "each term a step reaches is normalized once, from either side" {
    // `Bool.not(Bool.not(x0)) = x0` steps `Bool.not(Bool.not(Bool.not(x1)))`
    // to `Bool.not(x1)` at its root and at its first argument, and its right
    // side steps every position up; the search from each side meets terms
    // the other met.
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const Counting = struct {
        arena: Allocator,
        asked: std.ArrayList(Term) = .empty,

        fn run(ctx: *anyopaque, _: Allocator, t: Term) sig_mod.NormalError!?Term {
            const self: *@This() = @ptrCast(@alignCast(ctx));
            try self.asked.append(self.arena, t);
            return t;
        }
    };
    const eqs = [_]Equation{.{ .lhs = try term.parse(a, "Bool.not(Bool.not(x0))"), .rhs = try term.parse(a, "x0"), .normalize = true }};
    const l = try term.parse(a, "Bool.not(Bool.not(Bool.not(x1)))");
    for ([_][]const u8{ "Bool.not(x2)", "Bool.not(Bool.not(Bool.not(Bool.not(Bool.not(x1)))))" }, [_]bool{ false, true }) |text, joins| {
        var counting: Counting = .{ .arena = a };
        const norm: Normalizer = .{ .ctx = &counting, .run = Counting.run };
        try testing.expectEqual(joins, try equalModulo(a, l, try term.parse(a, text), &eqs, norm, 2));
        try testing.expect(counting.asked.items.len > 0);
        for (counting.asked.items, 0..) |t, i| for (counting.asked.items[0..i]) |u| try testing.expect(!t.eql(u));
    }
}

test "every rejected and open entry's witnesses still normalize apart" {
    // L3 for the rejected list; for the open list, a pair that now meets
    // names the entry the change that joined it must remove.
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const none: [reify.rules.count]bool = @splat(false);
    for ([_][]const Entry{ reify.ledger.current.rejected, reify.ledger.current.open }, [_][]const u8{ "rejected", "open" }) |list, name| for (list) |e| {
        const l = try term.parse(a, e.witness_left);
        const r = try term.parse(a, e.witness_right);
        const same = if (std.mem.eql(u8, e.source, "step1"))
            (try tableNorm(undefined, a, l)).?.eql((try tableNorm(undefined, a, r)).?)
        else blk: {
            const vars = try sig_mod.Vars.base(a, sig_mod.find(e.source).?);
            var broken: sig_mod.BrokenSlot = .{ .arena = a };
            break :blk (try sig_mod.normalize(a, testing.allocator, vars, l, &none, &broken)).eql(try sig_mod.normalize(a, testing.allocator, vars, r, &none, &broken));
        };
        if (same) {
            std.debug.print("the {s} entry `{s} = {s}` now joins; remove it from the ledger\n", .{ name, e.lhs, e.rhs });
            return error.TestUnexpectedResult;
        }
    };
}

test "a ledger entry's conditions read back as written, and a malformed text is refused" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var vars: sig_mod.Vars = .{};
    try vars.sorts.appendSlice(a, &.{ .i64, .bool, .union_ab });
    const conds = [_]generalize.Cond{ .{ .speculatable = 2 }, .{ .is_lit = 0 }, .int_owner };
    // The entry's sides name variable 2 first, then 0 and 1.
    const text = try writeConds(a, &conds, &.{ 2, 0, 1 }, vars);
    try testing.expectEqualStrings("[x0 speculatable] [x1 is_lit] [o0 integer] : x0:union_ab x1:i64 x2:bool", text);
    const back = try parseConds(a, text);
    try testing.expectEqualSlices(sig_mod.Sort, &.{ .union_ab, .i64, .bool }, back.sorts);
    try testing.expectEqual(@as(usize, 3), back.conds.len);
    try testing.expectEqual(generalize.Cond{ .speculatable = 0 }, back.conds[0]);
    try testing.expectEqual(generalize.Cond{ .is_lit = 1 }, back.conds[1]);
    try testing.expectEqual(generalize.Cond.int_owner, back.conds[2]);
    for ([_][]const u8{ "[x0 speculatable]", "[x3 speculatable] : x0:bool", "[x0 fast] : x0:bool", ": x1:bool", ": x0:float" }) |bad| {
        try testing.expectError(error.InvalidTerm, parseConds(a, bad));
    }
}
