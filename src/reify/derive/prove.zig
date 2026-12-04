//! Step 3 of the loop and the speculation check of 2.2
//! (`roc-reify-rule-derivation.md` 3.3).
//!
//! | Variables | Proof |
//! |---|---|
//! | `Bool` only | exhaustive over every assignment, ⊥ included: a full proof |
//! | with integers | exhaustive at 8-bit width when at most two integers occur, as a filter; then `z3` at each width asked for |
//!
//! A claim that `z3` leaves unknown at `I64` alone is checked again at the
//! narrow widths (`narrow_widths`). A counterexample found there refutes the
//! claim only when its lift (`lift`) also separates the sides at `I64`
//! through `eval.zig`. A claim that holds at the narrow widths stays unknown.
//!
//! The exhaustive check runs `eval.zig` in both modes; `z3` gets the
//! encoding of `smt.zig`. An answer of `unknown` at the `rlimit`, or a
//! missing `z3` of the pinned version, leaves the pair unproved, never proved.
//!
//! An answer depends only on its script, so the prover asks the engine
//! (`engine.zig`) ahead of time for the scripts a caller will need
//! (`prefetch`), and the engine answers them on its workers in parallel.
//! The loop reads the answers in its own order, so a run's report does not
//! depend on the number of workers.
//!
//! Memory is bounded per worker: each `z3` runs under `-memory`, and a query
//! that reaches it on a fresh worker ends the worker with no answer, which
//! leaves the pair unproved. The prover allocates its scripts and outcomes
//! in `arena`, which the loop resets after every candidate.

const std = @import("std");
const reify = @import("reify");
const term = @import("term.zig");
const sig_mod = @import("sig.zig");
const smt = @import("smt.zig");
const profile = @import("profile.zig");
const engine_mod = @import("engine.zig");
const Engine = engine_mod.Engine;

const Allocator = std.mem.Allocator;
const Term = term.Term;
const Value = reify.eval.Value;
const IntTy = reify.types.IntTy;

/// What a proof can fail with, other than an answer of `unknown`.
pub const Error = smt.Error || reify.eval.Error || engine_mod.Error;

/// What one check found.
pub const Outcome = union(enum) {
    proved,
    /// An assignment of every variable of the run, at `width`.
    refuted: struct { width: IntTy, values: []const Value },
    /// Why the check could not decide.
    unknown: []const u8,
};

/// The widths an integer claim is proved at: `I64` for a pair of `S1`
/// terms, every builtin width once the owner is generalized.
pub const Widths = enum {
    i64_only,
    every_int,

    fn list(self: Widths) []const IntTy {
        return switch (self) {
            .i64_only => &.{.i64},
            .every_int => std.enums.values(IntTy),
        };
    }
};

/// The windows of claims the candidate loop hints past the window it asked
/// (`--ahead`). On S2 recall row 60 at W = 6, 8 windows are as fast as 16
/// and hold half the hinted answers.
pub const default_ahead: usize = 8;

/// The most windows `--ahead` takes: the hinted answers that wait are those
/// of at most `max_ahead` windows of claims.
pub const max_ahead: usize = 16;

/// The generalizations the candidate loop runs ahead (`--gen-ahead`). On
/// S2 recall row 60 at W = 6, 32 cut the loop from 342 s to 239 s; 64 is
/// no faster, because the loop's own proofs then wait behind the tasks'.
pub const default_gen_ahead: usize = 32;

/// The most generalizations `--gen-ahead` takes: each holds a thread of
/// the engine's `io` while it waits.
pub const max_gen_ahead: usize = 64;

/// The widths a claim that `z3` leaves unknown at `I64` is checked at, in order.
pub const narrow_widths = [_]IntTy{ .i8, .i16 };

/// The `I64` assignment that replays a counterexample found at the narrow
/// `width`: the least and greatest values of `width` become those of `I64`,
/// and every other value stays. A counterexample is width-uniform when its
/// lift also separates the sides at `I64`; only that replay refutes.
pub fn lift(arena: Allocator, values: []const Value, width: IntTy) Allocator.Error![]const Value {
    const out = try arena.alloc(Value, values.len);
    for (out, values) |*o, v| o.* = try liftValue(arena, v, width);
    return out;
}

fn liftValue(arena: Allocator, v: Value, width: IntTy) Allocator.Error!Value {
    return switch (v) {
        .int => |n| .{ .int = if (n == width.min()) IntTy.i64.min() else if (n == width.max()) IntTy.i64.max() else n },
        .agg => |xs| .{ .agg = try lift(arena, xs, width) },
        .tag => |t| .{ .tag = .{ .name = t.name, .payload = try lift(arena, t.payload, width) } },
        .bottom, .bool_ => v,
        .float, .str, .list, .closure, .numeral => unreachable, // the encoder rejects f64, str, union_abc and list_i64 signatures, so no such value reaches a model or the 8-bit domains
    };
}

/// The prover of one producer: a step 1 task, the candidate loop, or a
/// recall row. Its queries go to the process's `engine.Engine`, which
/// answers them on its workers, in parallel, in any order; the prover reads
/// each answer in its own order, so a report does not depend on the engine.
///
/// The counts a report prints (`queries`) are those of the prover alone:
/// a script counts once each time it is asked while the prover does not
/// hold it already, whether the engine answers it, shares it or finds it in
/// its cache.
pub const Prover = struct {
    /// Scripts, models and reasons; the caller may reset or replace it
    /// between proofs, after copying the outcomes it keeps.
    arena: Allocator,
    gpa: Allocator,
    engine: *Engine,
    /// Why `z3` is unavailable, or null when the pinned release answered.
    z3_missing: ?[]const u8,
    /// Orders this prover's queries against those of other producers:
    /// a lower lane is answered first.
    lane: u64 = 0,
    queries: usize = 0,
    /// Claims left unknown, the narrow widths included.
    timeouts: usize = 0,
    /// Claims unknown to `z3` at `I64` that a lifted narrow counterexample refutes.
    narrow_refuted: usize = 0,
    /// How many step 1 tasks a run starts.
    jobs: usize = 12,
    /// How many windows of claims the candidate loop hints past the window
    /// it asked (`loop.Ahead`); the report does not depend on it.
    ahead: usize = default_ahead,
    /// How many generalizations of later candidates the candidate loop
    /// runs ahead of the candidate it reads (`loop.GenAhead`); the report
    /// does not depend on it.
    gen_ahead: usize = default_gen_ahead,
    /// Where the generalizations of this prover wait (`--profile`), or null.
    splits: ?*profile.GeneralizeSplits = null,
    /// The queries asked and not read yet, by `Key`.
    pending: std.AutoHashMapUnmanaged(Key, *engine_mod.Query) = .empty,

    /// Queries sent ahead without being asked (`hint`), oldest first, which
    /// their caller holds until `releaseHints` or `releaseOldestHints`.
    pub const Hints = struct {
        queries: std.ArrayList(*engine_mod.Query) = .empty,
    };

    /// One claim of `equation`, for `prefetch`.
    pub const Claim = struct { l: Term, r: Term, assume: []const smt.Assume, widths: Widths };

    /// What identifies a query to the prover: its script and the variables
    /// its names stand for, which together give the script the encoding
    /// had before canonical names. The engine shares a script over renamings.
    const Key = engine_mod.Digest;

    /// A prover over `engine`.
    pub fn init(arena: Allocator, gpa: Allocator, engine: *Engine) Prover {
        return .{ .arena = arena, .gpa = gpa, .engine = engine, .z3_missing = engine.z3_missing };
    }

    /// Release every query the prover holds.
    pub fn deinit(self: *Prover) void {
        var it = self.pending.valueIterator();
        while (it.next()) |q| self.engine.release(q.*);
        self.pending.deinit(self.gpa);
    }

    /// Whether `l = r` under `assume` in the most-defined semantics.
    pub fn equation(self: *Prover, vars: sig_mod.Vars, l: Term, r: Term, assume: []const smt.Assume, widths: Widths) Error!Outcome {
        return self.check(vars, l, r, assume, widths, .differ);
    }

    /// Whether strict evaluation of `r` never crashes where that of `l` does not.
    pub fn speculation(self: *Prover, vars: sig_mod.Vars, l: Term, r: Term, assume: []const smt.Assume, widths: Widths) Error!Outcome {
        return self.check(vars, l, r, assume, widths, .crashes_more);
    }

    /// Ask, ahead of time, every query `equation` would send for each of
    /// `claims`, so that the calls that follow read their answers. It
    /// returns at once.
    pub fn prefetch(self: *Prover, vars: sig_mod.Vars, claims: []const Claim) Error!void {
        if (self.z3_missing != null) return;
        for (claims) |c| {
            if (try intAtoms(self.arena, vars, c.l, c.r) == 0) continue;
            for (c.widths.list()) |w| try self.ask(try smt.script(self.arena, vars, c.l, c.r, c.assume, w, .differ), .ahead);
        }
    }

    /// Drop the queries `prefetch` asked for `claims` that no proof read.
    pub fn release(self: *Prover, vars: sig_mod.Vars, claims: []const Claim) Error!void {
        if (self.z3_missing != null) return;
        for (claims) |c| {
            if (try intAtoms(self.arena, vars, c.l, c.r) == 0) continue;
            for (c.widths.list()) |w| self.drop(try smt.script(self.arena, vars, c.l, c.r, c.assume, w, .differ));
        }
    }

    /// Send the engine, ahead of time, the queries `prefetch` would ask for
    /// `claims`, without asking them: the counts do not change, and a later
    /// `prefetch` or proof finds them answered or running. They join
    /// `hints`, which `releaseHints` lets go.
    pub fn hint(self: *Prover, hints: *Hints, vars: sig_mod.Vars, claims: []const Claim) Error!void {
        if (self.z3_missing != null) return;
        for (claims) |c| {
            if (try intAtoms(self.arena, vars, c.l, c.r) == 0) continue;
            for (c.widths.list()) |w| {
                const s = try smt.script(self.arena, vars, c.l, c.r, c.assume, w, .differ);
                try hints.queries.ensureUnusedCapacity(self.gpa, 1);
                hints.queries.appendAssumeCapacity(try self.engine.submit(s.text, .ahead, self.lane));
            }
        }
    }

    /// Let go of every query of `hints` and free its list; `hints` can
    /// take new hints after.
    pub fn releaseHints(self: *Prover, hints: *Hints) void {
        self.releaseOldestHints(hints, hints.queries.items.len);
        hints.queries.clearAndFree(self.gpa);
    }

    /// Let go of the first `n` queries of `hints`.
    pub fn releaseOldestHints(self: *Prover, hints: *Hints, n: usize) void {
        std.debug.assert(n <= hints.queries.items.len); // a caller releases only hints it sent
        for (hints.queries.items[0..n]) |q| self.engine.release(q);
        hints.queries.replaceRangeAssumeCapacity(0, n, &.{});
    }

    fn keyOf(s: smt.Script) Key {
        var h = std.crypto.hash.sha2.Sha256.init(.{});
        h.update(s.text);
        h.update(std.mem.sliceAsBytes(s.order));
        var k: Key = undefined;
        h.final(&k);
        return k;
    }

    // Ask the query of `s` unless the prover holds it already.
    fn ask(self: *Prover, s: smt.Script, class: engine_mod.Class) Error!void {
        const gop = try self.pending.getOrPut(self.gpa, keyOf(s));
        if (gop.found_existing) return;
        errdefer _ = self.pending.remove(gop.key_ptr.*);
        gop.value_ptr.* = try self.engine.submit(s.text, class, self.lane);
        self.queries += 1;
        profile.z3Queried();
    }

    fn drop(self: *Prover, s: smt.Script) void {
        if (self.pending.fetchRemove(keyOf(s))) |kv| self.engine.release(kv.value);
    }

    // The answer to `s`, read once: it leaves the prover, copied to `arena`.
    fn take(self: *Prover, s: smt.Script) Error![]const u8 {
        try self.ask(s, .blocking);
        const q = self.pending.fetchRemove(keyOf(s)).?.value; // `ask` just made sure the prover holds it
        defer self.engine.release(q);
        const wait_start = profile.now();
        const answer = try self.engine.wait(q);
        profile.z3Waited(wait_start);
        return self.arena.dupe(u8, answer);
    }

    fn check(self: *Prover, vars: sig_mod.Vars, l: Term, r: Term, assume: []const smt.Assume, widths: Widths, query: smt.Query) Error!Outcome {
        const used = try smt.varsOf(self.arena, vars, l, r);
        const int_atoms = try intAtoms(self.arena, vars, l, r);
        if (int_atoms == 0) return self.exhaustive(vars, l, r, used, assume, query, null);
        // A variable key is an integer atom, and a term with one has no row
        // to evaluate, so `z3` alone decides it.
        if (int_atoms <= 2 and !term.hasVarKey(l) and !term.hasVarKey(r)) {
            const small = try self.exhaustive(vars, l, r, used, assume, query, null);
            // 8 bits is one of every width, but a refutation there need not
            // hold at 64 bits, where `z3` decides.
            if (small == .refuted and widths == .every_int) return small;
        }
        var scripts: std.ArrayList(smt.Script) = .empty;
        if (self.z3_missing == null) {
            for (widths.list()) |w| try scripts.append(self.arena, try smt.script(self.arena, vars, l, r, assume, w, query));
            for (scripts.items) |sc| try self.ask(sc, .ahead);
        }
        widths: for (widths.list(), 0..) |w, i| {
            // A width whose script an earlier width sent is proved with it.
            if (i < scripts.items.len) for (scripts.items[0..i]) |t| {
                if (std.mem.eql(u8, t.text, scripts.items[i].text) and std.mem.eql(term.Var, t.order, scripts.items[i].order)) continue :widths;
            };
            const o = try self.z3(vars, l, r, assume, w, query);
            if (o != .proved) {
                if (scripts.items.len > i + 1) for (scripts.items[i + 1 ..]) |sc| self.drop(sc);
                // At every width, the narrow widths were asked before `I64`.
                const out = if (o == .unknown and widths == .i64_only) try self.narrow(vars, l, r, used, int_atoms, assume, query, o.unknown) else o;
                if (out == .unknown and self.z3_missing == null) self.timeouts += 1;
                return out;
            }
        }
        return .proved;
    }

    // A claim `z3` leaves unknown at `I64`, at each of `narrow_widths`: by
    // the exhaustive check where it applies, else by `z3`. A counterexample
    // refutes only through its lift at `I64`.
    fn narrow(self: *Prover, vars: sig_mod.Vars, l: Term, r: Term, used: []const term.Var, int_atoms: usize, assume: []const smt.Assume, query: smt.Query, why: []const u8) Error!Outcome {
        // A variable key leaves no row to evaluate, so no replay at `I64` exists.
        if (term.hasVarKey(l) or term.hasVarKey(r)) return .{ .unknown = why };
        const exhaustive_ok = int_atoms <= 2;
        if (self.z3_missing == null) for (narrow_widths) |w| {
            if (w == .i8 and exhaustive_ok) continue;
            try self.ask(try smt.script(self.arena, vars, l, r, assume, w, query), .ahead);
        };
        var wide: Sides = undefined;
        try wide.init(self.gpa, vars, l, r, .i64);
        defer wide.deinit();
        var reasons: std.Io.Writer.Allocating = .init(self.arena);
        try reasons.writer.writeAll(why);
        for (narrow_widths, 0..) |w, i| {
            const by_exhaustive = w == .i8 and exhaustive_ok;
            const o = if (by_exhaustive)
                try self.exhaustive(vars, l, r, used, assume, query, &wide)
            else
                try self.z3(vars, l, r, assume, w, query);
            const found: ?[]const Value = switch (o) {
                .proved => {
                    try reasons.writer.print("; it holds at {s}", .{@tagName(w)});
                    continue;
                },
                .unknown => |u| {
                    try reasons.writer.print("; {s}", .{u});
                    continue;
                },
                // The exhaustive check already tried the lift of each counterexample.
                .refuted => |c| if (by_exhaustive) (if (c.width == .i64) c.values else null) else blk: {
                    const lifted = try lift(self.arena, c.values, w);
                    break :blk if (try wide.differs(self.arena, lifted, query)) lifted else null;
                },
            };
            if (found) |values| {
                for (narrow_widths[i + 1 ..]) |rest| if (!(rest == .i8 and exhaustive_ok) and self.z3_missing == null)
                    self.drop(try smt.script(self.arena, vars, l, r, assume, rest, query));
                self.narrow_refuted += 1;
                return .{ .refuted = .{ .width = .i64, .values = values } };
            }
            try reasons.writer.print("; no counterexample at {s} replays at i64", .{@tagName(w)});
        }
        return .{ .unknown = reasons.written() };
    }

    fn z3(self: *Prover, vars: sig_mod.Vars, l: Term, r: Term, assume: []const smt.Assume, width: IntTy, query: smt.Query) Error!Outcome {
        if (self.z3_missing) |why| return .{ .unknown = why };
        const s = try smt.script(self.arena, vars, l, r, assume, width, query);
        const answer = try self.take(s);
        const first = std.mem.trim(u8, answer[0 .. std.mem.findScalar(u8, answer, '\n') orelse answer.len], " \r");
        if (std.mem.eql(u8, first, "unsat")) return .proved;
        if (std.mem.eql(u8, first, "sat")) return .{ .refuted = .{ .width = width, .values = try self.model(vars, s, answer, width) } };
        // Past its memory limit `z3` answers `(error "out of memory")`, or nothing when it cannot start.
        if (first.len == 0) return .{ .unknown = try std.fmt.allocPrint(self.arena, "z3 gave no answer at {s}", .{@tagName(width)}) };
        return .{ .unknown = try std.fmt.allocPrint(self.arena, "z3 answered `{s}` at {s}", .{ first, @tagName(width) }) };
    }

    // The counterexample of a `get-value` answer, over every variable of the
    // run; a variable the terms do not read keeps a defined default.
    fn model(self: *Prover, vars: sig_mod.Vars, s: smt.Script, answer: []const u8, width: IntTy) Error![]const Value {
        const n = vars.sorts.items.len;
        const parts = try self.arena.alloc([5]?Atom, n);
        @memset(parts, @splat(null));
        var it = std.mem.tokenizeAny(u8, answer, "() \n\r\t");
        _ = it.next();
        while (it.next()) |name| {
            const value = it.next() orelse break;
            if (name.len < 2 or name[0] != 'a') continue;
            const us = std.mem.findScalar(u8, name, '_') orelse continue;
            const i = std.fmt.parseInt(usize, name[1..us], 10) catch continue;
            const part: usize = if (name[us + 1] == 'd') 0 else 1 + (std.fmt.parseInt(usize, name[us + 1 ..], 10) catch continue);
            if (i < s.used) parts[s.order[i]][part] = atomOf(value, width);
        }
        const out = try self.arena.alloc(Value, n);
        for (out, vars.sorts.items, parts) |*v, sort, p| v.* = try self.valueOf(sort, p);
        return out;
    }

    const Atom = union(enum) { b: bool, int: i256 };

    fn atomOf(text: []const u8, width: IntTy) ?Atom {
        if (std.mem.eql(u8, text, "true")) return .{ .b = true };
        if (std.mem.eql(u8, text, "false")) return .{ .b = false };
        const raw: u128 = if (std.mem.startsWith(u8, text, "#x"))
            std.fmt.parseInt(u128, text[2..], 16) catch return null
        else if (std.mem.startsWith(u8, text, "#b"))
            std.fmt.parseInt(u128, text[2..], 2) catch return null
        else
            return null;
        var v: i256 = raw;
        if (width.signed() and v > width.max()) v -= @as(i256, 1) << width.bits();
        return .{ .int = v };
    }

    fn valueOf(self: *Prover, sort: sig_mod.Sort, p: [5]?Atom) Allocator.Error!Value {
        const b = struct {
            fn get(a: ?Atom, default: bool) bool {
                return if (a) |x| x.b else default;
            }
            fn int(a: ?Atom) i256 {
                return if (a) |x| x.int else 0;
            }
        };
        if (!b.get(p[0], true)) return .bottom;
        return switch (sort) {
            .bool => .{ .bool_ = b.get(p[1], false) },
            .i64, .nominal_i64 => .{ .int = b.int(p[1]) },
            .union_ab => if (b.get(p[1], false))
                .{ .tag = .{ .name = sig_mod.tag_a, .payload = try self.arena.dupe(Value, &.{if (b.get(p[2], true)) Value{ .int = b.int(p[3]) } else .bottom}) } }
            else
                .{ .tag = .{ .name = sig_mod.tag_b, .payload = &.{} } },
            .record_xy, .tuple_ib => .{ .agg = try self.arena.dupe(Value, &.{
                if (b.get(p[1], true)) Value{ .int = b.int(p[2]) } else .bottom,
                if (b.get(p[3], true)) Value{ .bool_ = b.get(p[4], false) } else .bottom,
            }) },
            .f64, .str, .union_abc, .list_i64 => unreachable, // the encoder rejects f64, str, union_abc and list_i64 signatures
        };
    }

    // Every assignment of the used variables at 8 bits, ⊥ included. With
    // `wide`, an assignment that separates the sides refutes at `I64` when
    // its lift separates them there too; when none does, the first
    // assignment found is returned at 8 bits.
    fn exhaustive(self: *Prover, vars: sig_mod.Vars, l: Term, r: Term, used: []const term.Var, assume: []const smt.Assume, query: smt.Query, wide: ?*Sides) Error!Outcome {
        var small: Sides = undefined;
        try small.init(self.gpa, vars, l, r, .i8);
        defer small.deinit();
        var scratch = std.heap.ArenaAllocator.init(self.gpa);
        defer scratch.deinit();

        const domains = try self.arena.alloc([]const Value, used.len);
        for (domains, used) |*d, v| d.* = try domain(self.arena, vars.of(v));
        // A variable the terms do not read takes the first defined value of
        // its sort's domain, built once per sort, so the check allocates one
        // value per variable and not one domain.
        var defaults: std.EnumArray(sig_mod.Sort, ?Value) = .initFill(null);
        const args = try self.arena.alloc(Value, vars.sorts.items.len);
        for (args, vars.sorts.items) |*a, s| a.* = defaults.get(s) orelse blk: {
            const v = (try domain(self.arena, s))[1];
            defaults.set(s, v);
            break :blk v;
        };
        const index = try self.arena.alloc(usize, used.len);
        @memset(index, 0);
        var first: ?[]const Value = null;
        while (true) {
            for (used, index, domains) |v, i, d| args[v] = d[i];
            if (holds(assume, args)) {
                _ = scratch.reset(.retain_capacity);
                const a = scratch.allocator();
                if (try small.differs(a, args, query)) {
                    const w = wide orelse return .{ .refuted = .{ .width = .i8, .values = try self.arena.dupe(Value, args) } };
                    if (first == null) first = try self.arena.dupe(Value, args);
                    const lifted = try lift(a, args, .i8);
                    if (try w.differs(a, lifted, query)) return .{ .refuted = .{ .width = .i64, .values = try lift(self.arena, args, .i8) } };
                }
            }
            var k: usize = 0;
            while (k < index.len) : (k += 1) {
                index[k] += 1;
                if (index[k] < domains[k].len) break;
                index[k] = 0;
            }
            if (k == index.len) return if (first) |f| .{ .refuted = .{ .width = .i8, .values = f } } else .proved;
        }
    }
};

/// Both sides of a claim built at one width, with no rule on, for `eval.zig`.
const Sides = struct {
    l: sig_mod.Instance,
    r: sig_mod.Instance,

    fn init(self: *Sides, gpa: Allocator, vars: sig_mod.Vars, l: Term, r: Term, width: IntTy) Allocator.Error!void {
        try self.l.initRulesOff(gpa, vars, l, width);
        errdefer self.l.deinit();
        try self.r.initRulesOff(gpa, vars, r, width);
    }

    fn deinit(self: *Sides) void {
        self.r.deinit();
        self.l.deinit();
    }

    // Whether `args` separates the sides: by value, or for `crashes_more`
    // by a strict run of the left side and a crash of the right.
    fn differs(self: *Sides, a: Allocator, args: []const Value, query: smt.Query) Error!bool {
        return switch (query) {
            .differ => blk: {
                var el = try reify.eval.Evaluator.init(a, &self.l.store, &self.l.types, .most_defined);
                var er = try reify.eval.Evaluator.init(a, &self.r.store, &self.r.types, .most_defined);
                break :blk !(try el.run(self.l.row, args)).eql(try er.run(self.r.row, args));
            },
            .crashes_more => (try strictRuns(a, &self.l, args)) and !(try strictRuns(a, &self.r, args)),
        };
    }
};

// How many integer atoms the variables of `l` and `r` hold, which picks the proof.
fn intAtoms(arena: Allocator, vars: sig_mod.Vars, l: Term, r: Term) Allocator.Error!usize {
    var n: usize = 0;
    for (try smt.varsOf(arena, vars, l, r)) |v| n += switch (vars.of(v)) {
        .bool => 0,
        .i64, .union_ab, .record_xy, .tuple_ib, .nominal_i64 => 1,
        .f64, .str, .union_abc, .list_i64 => unreachable, // the encoder rejects f64, str, union_abc and list_i64 signatures
    };
    return n;
}

fn strictRuns(a: Allocator, inst: *sig_mod.Instance, args: []const Value) Error!bool {
    var ev = try reify.eval.Evaluator.init(a, &inst.store, &inst.types, .strict);
    _ = ev.run(inst.row, args) catch |err| switch (err) {
        error.Crash => return false,
        else => return err,
    };
    return true;
}

fn holds(assume: []const smt.Assume, args: []const Value) bool {
    for (assume) |c| switch (c) {
        .defined => |k| if (args[k].hasBottom()) return false,
        .nonzero => |k| if (args[k].hasBottom() or args[k].int == 0) return false,
    };
    return true;
}

// The values of `sort` at 8 bits, ⊥ first.
fn domain(arena: Allocator, sort: sig_mod.Sort) Allocator.Error![]const Value {
    var out: std.ArrayList(Value) = .empty;
    try out.append(arena, .bottom);
    switch (sort) {
        .bool => try out.appendSlice(arena, &.{ .{ .bool_ = false }, .{ .bool_ = true } }),
        .i64 => {
            var i: i256 = -128;
            while (i < 128) : (i += 1) try out.append(arena, .{ .int = i });
        },
        .union_ab => {
            try out.append(arena, .{ .tag = .{ .name = sig_mod.tag_b, .payload = &.{} } });
            for (try domain(arena, .i64)) |v| try out.append(arena, .{ .tag = .{ .name = sig_mod.tag_a, .payload = try arena.dupe(Value, &.{v}) } });
        },
        .nominal_i64 => try out.appendSlice(arena, (try domain(arena, .i64))[1..]),
        .record_xy, .tuple_ib => for (try domain(arena, .i64)) |x| for (try domain(arena, .bool)) |y| {
            try out.append(arena, .{ .agg = try arena.dupe(Value, &.{ x, y }) });
        },
        .f64, .str, .union_abc, .list_i64 => unreachable, // the encoder rejects f64, str, union_abc and list_i64 signatures
    }
    return out.toOwnedSlice(arena);
}

const testing = std.testing;

/// An engine for a test, with `workers` workers of `cap_mb` megabytes each.
pub fn testEngine(workers: usize, cap_mb: u32) engine_mod.Error!*Engine {
    return Engine.create(testing.allocator, testing.io, .{ .workers = workers, .cap_mb = cap_mb });
}

fn parseAll(a: Allocator, l: []const u8, r: []const u8) term.ParseError![2]Term {
    return .{ try term.parse(a, l), try term.parse(a, r) };
}

test "exhaustive checks decide Bool equations with bottom among the values" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var vars = try sig_mod.Vars.base(testing.allocator, sig_mod.find("S1").?);
    defer vars.deinit(testing.allocator);
    const engine = try testEngine(2, 2048);
    defer engine.destroy();
    var p = Prover.init(a, testing.allocator, engine);
    defer p.deinit();
    // Parallel And: And(x, False) is False even when x is bottom.
    const t = try parseAll(a, "and_(x0, False)", "False");
    try testing.expectEqual(Outcome.proved, try p.equation(vars, t[0], t[1], &.{}, .i64_only));
    // Bool.is_eq(x, x) is True only where x is defined.
    const u = try parseAll(a, "Bool.is_eq(x0, x0)", "True");
    try testing.expect(try p.equation(vars, u[0], u[1], &.{}, .i64_only) == .refuted);
    try testing.expectEqual(Outcome.proved, try p.equation(vars, u[0], u[1], &.{.{ .defined = 0 }}, .i64_only));
    // Strict And(x, False) crashes at x = bottom; False never does.
    try testing.expectEqual(Outcome.proved, try p.speculation(vars, t[0], t[1], &.{}, .i64_only));
    try testing.expect(try p.speculation(vars, t[1], t[0], &.{}, .i64_only) == .refuted);
}

test "z3 proves an identity at 64 bits and refutes one that overflows" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var vars = try sig_mod.Vars.base(testing.allocator, sig_mod.find("S1").?);
    defer vars.deinit(testing.allocator);
    const engine = try testEngine(2, 2048);
    defer engine.destroy();
    var p = Prover.init(a, testing.allocator, engine);
    defer p.deinit();
    if (p.z3_missing != null) return error.SkipZigTest;
    const t = try parseAll(a, "Num.I64.plus(x2, 0)", "x2");
    try testing.expectEqual(Outcome.proved, try p.equation(vars, t[0], t[1], &.{}, .every_int));
    // (x + 1) - 1 is x only where x + 1 does not overflow.
    const u = try parseAll(a, "Num.I64.minus(Num.I64.plus(x2, 1), 1)", "x2");
    const o = try p.equation(vars, u[0], u[1], &.{}, .i64_only);
    try testing.expect(o == .refuted);
    try testing.expectEqual(@as(i256, std.math.maxInt(i64)), o.refuted.values[2].int);
    // `x * 2` and `x + x` overflow at the same `x`; so do `x // -1` and `0 - x`, at the minimum.
    const m = try parseAll(a, "Num.I64.times(x2, 2)", "Num.I64.plus(x2, x2)");
    try testing.expectEqual(Outcome.proved, try p.equation(vars, m[0], m[1], &.{}, .i64_only));
    const d = try parseAll(a, "Num.I64.div_trunc(x2, -1)", "Num.I64.minus(0, x2)");
    try testing.expectEqual(Outcome.proved, try p.equation(vars, d[0], d[1], &.{}, .i64_only));
    // `x // (y & 2)` fails only where the divisor, 0 or 2, is 0.
    const z = try parseAll(a, "Num.I64.times(Num.I64.div_trunc(x2, Num.I64.bitwise_and(x3, 2)), 0)", "0");
    const zo = try p.equation(vars, z[0], z[1], &.{ .{ .defined = 2 }, .{ .defined = 3 } }, .i64_only);
    try testing.expect(zo == .refuted);
    try testing.expectEqual(@as(i256, 0), zo.refuted.values[3].int & 2);
    // A chain reads all its operands (N15a): a defined x ^ y ^ x is y, and x ^ y ^ y is not y.
    const c = try parseAll(a, "Num.I64.bitwise_xor(x2, x3, x2)", "x3");
    try testing.expectEqual(Outcome.proved, try p.equation(vars, c[0], c[1], &.{.{ .defined = 2 }}, .i64_only));
    const e = try parseAll(a, "Num.I64.bitwise_xor(x2, x3, x3)", "x3");
    try testing.expect(try p.equation(vars, e[0], e[1], &.{.{ .defined = 2 }}, .i64_only) == .refuted);
}

test "z3 proves a flat chain of 3 or 4 operands equal to its binary nesting" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var vars = try sig_mod.Vars.base(testing.allocator, sig_mod.find("S2").?);
    defer vars.deinit(testing.allocator);
    const engine = try testEngine(2, 2048);
    defer engine.destroy();
    var p = Prover.init(a, testing.allocator, engine);
    defer p.deinit();
    if (p.z3_missing != null) return error.SkipZigTest;
    for ([_][2][]const u8{
        .{ "Num.I64.plus_wrap(x2, Num.I64.plus_wrap(x3, x2))", "Num.I64.plus_wrap(x2, x3, x2)" },
        .{ "Num.I64.times_wrap(Num.I64.times_wrap(x2, x3), x2)", "Num.I64.times_wrap(x2, x3, x2)" },
        .{ "Num.I64.bitwise_xor(Num.I64.bitwise_xor(x2, x3), Num.I64.bitwise_xor(x3, x2))", "Num.I64.bitwise_xor(x2, x3, x3, x2)" },
        .{ "Num.I64.bitwise_and(x2, Num.I64.bitwise_and(x3, Num.I64.bitwise_and(x2, 1)))", "Num.I64.bitwise_and(x2, x3, x2, 1)" },
    }) |c| {
        const t = try parseAll(a, c[0], c[1]);
        try testing.expectEqual(Outcome.proved, try p.equation(vars, t[0], t[1], &.{}, .every_int));
    }
    // The flat chain reads every operand: dropping one changes the value.
    const d = try parseAll(a, "Num.I64.plus_wrap(x2, x3, x2)", "Num.I64.plus_wrap(x2, x3)");
    try testing.expect(try p.equation(vars, d[0], d[1], &.{}, .i64_only) == .refuted);
}

test "prefetched claims are answered in parallel, and the proofs that follow read the answers" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var vars = try sig_mod.Vars.base(testing.allocator, sig_mod.find("S2").?);
    defer vars.deinit(testing.allocator);
    const engine = try testEngine(2, 2048);
    defer engine.destroy();
    var p = Prover.init(a, testing.allocator, engine);
    defer p.deinit();
    if (p.z3_missing != null) return error.SkipZigTest;
    const claims = [_]Prover.Claim{
        .{ .l = try term.parse(a, "Num.I64.times(x2, 1)"), .r = try term.parse(a, "x2"), .assume = &.{}, .widths = .i64_only },
        .{ .l = try term.parse(a, "Num.I64.plus(x2, 1)"), .r = try term.parse(a, "x2"), .assume = &.{}, .widths = .i64_only },
        .{ .l = try term.parse(a, "Num.I64.bitwise_or(x2, 0)"), .r = try term.parse(a, "x2"), .assume = &.{}, .widths = .every_int },
    };
    try p.prefetch(vars, &claims);
    // `bitwise_or` and `0` read no sign, so a signed width and the unsigned
    // one of its size send one script.
    const sent = 1 + 1 + std.enums.values(IntTy).len / 2;
    try testing.expectEqual(sent, p.queries);
    for (claims, [_]bool{ true, false, true }) |c, proves| {
        try testing.expectEqual(proves, try p.equation(vars, c.l, c.r, c.assume, c.widths) == .proved);
    }
    try testing.expectEqual(sent, p.queries);
}

test "a z3 process that reaches its memory limit leaves the claim unproved, never proved" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var vars = try sig_mod.Vars.base(testing.allocator, sig_mod.find("S2").?);
    defer vars.deinit(testing.allocator);
    const engine = try testEngine(2, 1);
    defer engine.destroy();
    var p = Prover.init(a, testing.allocator, engine);
    defer p.deinit();
    if (p.z3_missing != null) return error.SkipZigTest;
    const t = try parseAll(a, "Num.I64.times(x2, 1)", "x2");
    const o = try p.equation(vars, t[0], t[1], &.{}, .i64_only);
    try testing.expect(o == .unknown);
}

test "a lift reads the bounds of the narrow width as those of I64 and keeps every other value" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const v = try lift(arena.allocator(), &.{ .{ .int = -128 }, .{ .int = 127 }, .{ .int = 12 }, .bottom }, .i8);
    try testing.expectEqual(@as(i256, std.math.minInt(i64)), v[0].int);
    try testing.expectEqual(@as(i256, std.math.maxInt(i64)), v[1].int);
    try testing.expectEqual(@as(i256, 12), v[2].int);
    try testing.expect(v[3] == .bottom);
}

// Each `z3` process gets 1 MB, so `z3` answers no query, as when it times
// out at `I64`; with no `z3` the narrow widths still use the exhaustive check.
fn unknownAtI64(a: Allocator, vars: sig_mod.Vars, l: []const u8, r: []const u8) (Error || term.ParseError)!struct { Outcome, usize } {
    const engine = try testEngine(2, 1);
    defer engine.destroy();
    var p = Prover.init(a, testing.allocator, engine);
    defer p.deinit();
    const t = try parseAll(a, l, r);
    const o = try p.equation(vars, t[0], t[1], &.{ .{ .defined = 2 }, .{ .defined = 3 } }, .i64_only);
    return .{ o, p.narrow_refuted };
}

test "a regrouping of times that z3 leaves unknown at I64 is refuted by a narrow counterexample that replays there" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var vars = try sig_mod.Vars.base(testing.allocator, sig_mod.find("S2").?);
    defer vars.deinit(testing.allocator);
    // At x = 0 and y the minimum, the left side is 0 and `y * -1` overflows, at every width.
    const o, const narrow_refuted = try unknownAtI64(a, vars, "Num.I64.times(Num.I64.times(x2, x3), -1)", "Num.I64.times(x2, Num.I64.times(x3, -1))");
    try testing.expect(o == .refuted);
    try testing.expectEqual(IntTy.i64, o.refuted.width);
    try testing.expectEqual(@as(i256, 0), o.refuted.values[2].int);
    try testing.expectEqual(@as(i256, std.math.minInt(i64)), o.refuted.values[3].int);
    try testing.expectEqual(@as(usize, 1), narrow_refuted);
}

test "a claim that holds at the narrow widths stays unknown at I64" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var vars = try sig_mod.Vars.base(testing.allocator, sig_mod.find("S2").?);
    defer vars.deinit(testing.allocator);
    // Both sides compute `x * y` first, so they overflow at the same values.
    const o, const narrow_refuted = try unknownAtI64(a, vars, "Num.I64.times(Num.I64.times(x2, x3), x2)", "Num.I64.times(x2, Num.I64.times(x2, x3))");
    try testing.expect(o == .unknown);
    try testing.expect(std.mem.find(u8, o.unknown, "it holds at i8") != null);
    try testing.expectEqual(@as(usize, 0), narrow_refuted);
}

test "a narrow counterexample whose lift does not separate the sides at I64 does not refute" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var vars = try sig_mod.Vars.base(testing.allocator, sig_mod.find("S2").?);
    defer vars.deinit(testing.allocator);
    // At 8 bits `12 * 12` wraps to a negative value; at 64 bits it does not,
    // and the lifts of the bounds square to 0 and 1.
    const o, const narrow_refuted = try unknownAtI64(a, vars, "Num.I64.is_lt(Num.I64.times_wrap(x2, x2), 0)", "False");
    try testing.expect(o == .unknown);
    try testing.expect(std.mem.find(u8, o.unknown, "no counterexample at i8 replays at i64") != null);
    try testing.expectEqual(@as(usize, 0), narrow_refuted);
}

test "a parity chain of three operands is their parity, for the exhaustive checks and for z3" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var vars = try sig_mod.Vars.base(testing.allocator, sig_mod.find("S1").?);
    defer vars.deinit(testing.allocator);
    const engine = try testEngine(2, 2048);
    defer engine.destroy();
    var p = Prover.init(a, testing.allocator, engine);
    defer p.deinit();
    // Bool operands only: the exhaustive checks.
    const t = try parseAll(a, "Bool.is_eq(x0, x1, x0)", "x1");
    try testing.expectEqual(Outcome.proved, try p.equation(vars, t[0], t[1], &.{ .{ .defined = 0 }, .{ .defined = 1 } }, .i64_only));
    const u = try parseAll(a, "Bool.is_eq(x0, x1, x0)", "Bool.not(x1)");
    try testing.expect(try p.equation(vars, u[0], u[1], &.{ .{ .defined = 0 }, .{ .defined = 1 } }, .i64_only) == .refuted);
    if (p.z3_missing != null) return error.SkipZigTest;
    // An integer operand: z3. SMT-LIB's `=` over three operands says that
    // all three are equal, which is not the parity.
    const w = try parseAll(a, "Bool.is_eq(Num.I64.is_lt(x2, x3), x0, x1)", "Bool.is_eq(x0, Bool.is_eq(x1, Num.I64.is_lt(x2, x3)))");
    try testing.expectEqual(Outcome.proved, try p.equation(vars, w[0], w[1], &.{}, .i64_only));
    const z = try parseAll(a, "Bool.is_eq(Num.I64.is_lt(x2, x3), x0, x1)", "and_(Bool.is_eq(x0, x1), Bool.is_eq(x1, Num.I64.is_lt(x2, x3)))");
    try testing.expect(try p.equation(vars, z[0], z[1], &.{}, .i64_only) == .refuted);
}

test "a one-operand And or Or is its operand, for the exhaustive checks and for z3" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var vars = try sig_mod.Vars.base(testing.allocator, sig_mod.find("S1").?);
    defer vars.deinit(testing.allocator);
    const engine = try testEngine(2, 2048);
    defer engine.destroy();
    var p = Prover.init(a, testing.allocator, engine);
    defer p.deinit();
    const t = try parseAll(a, "and_(x0)", "x0");
    try testing.expectEqual(Outcome.proved, try p.equation(vars, t[0], t[1], &.{.{ .defined = 0 }}, .i64_only));
    if (p.z3_missing != null) return error.SkipZigTest;
    // An integer comparison inside: z3.
    const u = try parseAll(a, "or_(Num.I64.is_lt(x2, x3))", "Num.I64.is_lt(x2, x3)");
    try testing.expectEqual(Outcome.proved, try p.equation(vars, u[0], u[1], &.{}, .i64_only));
}

test "an exhaustive check allocates one value per variable, not one domain" {
    var vars = try sig_mod.Vars.base(testing.allocator, sig_mod.find("S1").?);
    defer vars.deinit(testing.allocator);
    // The bytes one Bool proof over `vars` asks of its arena. The arena's
    // capacity is no measure: how far its buffers grow in place depends on
    // where the process allocator maps them.
    const Use = struct {
        fn of(v: sig_mod.Vars) (Error || term.ParseError || error{TestExpectedEqual})!usize {
            var arena = std.heap.ArenaAllocator.init(testing.allocator);
            defer arena.deinit();
            var asked: profile.Requested = .{ .child = arena.allocator() };
            const a = asked.allocator();
            // An engine with no workers: a Bool proof needs none, and worker
            // threads that allocate would change how the arena grows.
            var engine: Engine = .{ .gpa = testing.allocator, .io = testing.io, .options = .{}, .z3_missing = "this test runs no z3" };
            var p = Prover.init(a, testing.allocator, &engine);
            defer p.deinit();
            const t = try parseAll(a, "Bool.not(Bool.not(x0))", "x0");
            try testing.expectEqual(Outcome.proved, try p.equation(v, t[0], t[1], &.{}, .i64_only));
            return asked.bytes;
        }
    };
    const base = try Use.of(vars);
    // Variables the terms do not read, as generalization adds them.
    const extra = 1000;
    for (0..extra) |_| _ = try vars.fresh(testing.allocator, .i64);
    const more = try Use.of(vars);
    // One value and a few bytes per variable; a domain per variable is 257
    // values each.
    try testing.expect(more - base < 4 * extra * @sizeOf(Value));
}
