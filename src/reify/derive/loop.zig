//! One iteration of the loop (`roc-reify-rule-derivation.md` 3): steps 1 to
//! 5 over the current table, ledger and input set, grouped for triage.
//! The run is deterministic: the same table, ledger, signature, k and input
//! set give the same groups in the same order.

const std = @import("std");
const reify = @import("reify");
const term = @import("term.zig");
const sig_mod = @import("sig.zig");
const cp = @import("cp.zig");
const explore = @import("explore.zig");
const prove = @import("prove.zig");
const generalize = @import("generalize.zig");
const classify = @import("classify.zig");
const triage = @import("triage.zig");
const profile = @import("profile.zig");
const smt = @import("smt.zig");
const engine_mod = @import("engine.zig");

const Allocator = std.mem.Allocator;
const Term = term.Term;
const Value = reify.eval.Value;

/// Where a group's witnesses come from.
pub const Source = enum {
    /// Unjoined critical pairs of step 1, over the table's pattern terms.
    step1,
    /// Candidates of step 2, over the signature's terms.
    explore,
};

/// A group of the report: pairs that generalize to one equation.
pub const Group = struct {
    source: Source,
    key: []const u8,
    eq: generalize.Equation,
    /// Null for a step 1 group whose terms have no signature sorts to prove over.
    class: ?classify.Class,
    witnesses: std.ArrayList([2]Term) = .empty,
};

/// What one iteration found.
pub const Result = struct {
    vars: sig_mod.Vars,
    pairs: []const cp.Pair,
    explored: explore.Result,
    refuted: usize = 0,
    /// Counterexamples at `I64`, over the base variables, for `inputs.zon`.
    counterexamples: std.ArrayList([]const Value) = .empty,
    unproved: std.ArrayList(struct { pair: [2]Term, why: []const u8 }) = .empty,
    groups: std.ArrayList(Group) = .empty,
    /// Unjoined critical pairs that the ledger's equations join.
    step1_covered: usize = 0,
    explore_covered: usize = 0,
};

const S1Norm = struct {
    gpa: Allocator,
    /// The run's variables, which generalization grows while the run reads them.
    vars: *const sig_mod.Vars,
    knocked_out: []const bool,
    broken: *sig_mod.BrokenSlot,

    fn run(ctx: *anyopaque, arena: Allocator, t: Term) sig_mod.NormalError!?Term {
        const self: *S1Norm = @ptrCast(@alignCast(ctx));
        return sig_mod.normalizeSorted(arena, self.gpa, self.vars.*, t, self.knocked_out, self.broken);
    }
};

const TableNorm = struct {
    gpa: Allocator,
    knocked_out: []const bool,
    broken: *sig_mod.BrokenSlot,

    fn run(ctx: *anyopaque, arena: Allocator, t: Term) sig_mod.NormalError!?Term {
        const self: *TableNorm = @ptrCast(@alignCast(ctx));
        return cp.normalizeTyped(arena, self.gpa, t, self.knocked_out, self.broken);
    }
};

/// How step 1 normalizes a pair's terms.
const StepOneNorm = union(enum) {
    /// With the table, the `knocked_out` rows off.
    table: []const bool,
    /// Not at all: each term is its own normal form. The tests of the
    /// merge use it, so no pair is joined.
    identity,
};

/// What an iteration can fail with.
pub const Error = prove.Error || term.ParseError || std.Io.ConcurrentError || error{
    /// A conditional ledger entry whose equation does not prove under its
    /// conditions (`triage.unprovedConds`); the run names it.
    UnprovedLedgerEntry,
    /// A normal form ended in a driver round that did not lower the measure
    /// (`sig.NormalError`); the run's `sig.BrokenSlot` holds the term.
    MeasureDidNotFall,
};

/// Depth of the search modulo the ledger.
pub const modulo_depth = 2;

/// Which critical pairs `run` keeps in its result.
pub const KeptPairs = enum {
    /// Every pair, for a report that writes them all.
    all,
    /// None: a recall row reads only the normal forms of the unjoined
    /// pairs, which step 1 gets as copies in the result arena.
    none,
};

/// Run steps 1 to 5 with the `knocked_out` rows off. A normal form that
/// does not lower the measure gives `error.MeasureDidNotFall`, with its
/// term in `broken`.
pub fn run(arena: Allocator, gpa: Allocator, prover: *prove.Prover, sig: sig_mod.Signature, k: u32, ledger: reify.ledger.Ledger, extra_inputs: []const []const Value, knocked_out: []const bool, kept_pairs: KeptPairs, broken: *sig_mod.BrokenSlot) Error!Result {
    const step1_eqs = try triage.equations(arena, ledger, &.{"step1"});
    const cp_phase = profile.begin("cp");
    var res: Result = .{ .vars = try sig_mod.Vars.base(arena, sig), .pairs = &.{}, .explored = undefined };
    var unjoined: std.ArrayList([2]Term) = .empty;
    {
        // Pairs the result does not keep are in `pairs_state`, freed at the
        // end of this block.
        var pairs_state = std.heap.ArenaAllocator.init(profile.wrap(.cp_scratch, gpa));
        defer pairs_state.deinit();
        const pairs = try cp.all(switch (kept_pairs) {
            .all => arena,
            .none => pairs_state.allocator(),
        }, gpa, knocked_out, broken);
        profile.note("pairs", pairs.len, pairs.len * @sizeOf(cp.Pair));
        if (profile.enabled) {
            var bytes: usize = 0;
            for (pairs) |p| bytes += p.path.len + profile.termBytes(p.peak) + profile.termBytes(p.left) + profile.termBytes(p.right) + profile.termBytes(p.normal[0]) + profile.termBytes(p.normal[1]);
            profile.note("pair_terms", pairs.len, bytes);
        }
        for (pairs) |p| if (p.status == .unjoined) try unjoined.append(arena, switch (kept_pairs) {
            .all => p.normal,
            .none => .{ try term.dupe(arena, p.normal[0]), try term.dupe(arena, p.normal[1]) },
        });
        if (kept_pairs == .all) res.pairs = pairs;
    }
    cp_phase.end();

    const base_count = res.vars.sorts.items.len;
    const step1_phase = profile.begin("step1");
    profile.note("unjoined", unjoined.items.len, unjoined.capacity * @sizeOf([2]Term));
    try stepOneAll(arena, gpa, prover, &res, unjoined.items, prover.jobs, step1_eqs, .{ .table = knocked_out }, broken);
    profile.note("groups", res.groups.items.len, res.groups.capacity * @sizeOf(Group));
    profile.note("vars", res.vars.sorts.items.len, res.vars.sorts.capacity * @sizeOf(sig_mod.Sort));
    step1_phase.end();

    // Each candidate's search, proofs and generalization allocate in
    // `scratch`, reset after it; what the result keeps is copied to `arena`.
    var scratch_state = std.heap.ArenaAllocator.init(profile.wrap(.loop_scratch, gpa));
    defer scratch_state.deinit();
    const scratch = scratch_state.allocator();
    const prover_arena = prover.arena;
    defer prover.arena = prover_arena;
    prover.arena = scratch;

    // Exploration enumerates over the base variables; generalizing step 1 pairs added more.
    const enum_phase = profile.begin("explore-enum");
    res.explored = try explore.run(arena, gpa, sig, try sig_mod.Vars.base(arena, sig), k, extra_inputs, knocked_out, broken);
    enum_phase.end();
    const claims_phase = profile.begin("explore-claims");
    var s1_norm: S1Norm = .{ .gpa = gpa, .vars = &res.vars, .knocked_out = knocked_out, .broken = broken };
    const sn: triage.Normalizer = .{ .ctx = &s1_norm, .run = S1Norm.run };
    // Step 1's entries are over pattern terms, which every signature
    // instantiates, and an included signature's hold here as written.
    var sources: std.ArrayList([]const u8) = .empty;
    try sources.append(arena, "step1");
    for (sig_mod.signatures) |other| if (sig.includes(other)) try sources.append(arena, other.name);
    const sig_eqs = try triage.equations(arena, ledger, sources.items);
    if (try triage.unprovedConds(arena, prover, ledger, sources.items)) |e| {
        std.debug.print("reify-rules: the ledger entry `{s} = {s}` does not prove under its conditions `{s}`\n", .{ e.lhs, e.rhs, e.conds });
        return error.UnprovedLedgerEntry;
    }
    // The first proof of every pair the ledger leaves is sent ahead, in
    // parallel, one window of candidates at a time, and `prover.ahead`
    // windows past it are hinted (`Ahead`), so the answers not read yet
    // stay bounded; a pair that joins a group on the way has its answer
    // freed.
    const candidates = res.explored.candidates;
    const claim_of = try arena.alloc(?prove.Prover.Claim, candidates.len);
    for (candidates, claim_of) |c, *claim| {
        _ = scratch_state.reset(.retain_capacity);
        claim.* = null;
        if (try triage.equalModulo(scratch, c.big.t, c.small.t, sig_eqs, sn, modulo_depth)) continue;
        claim.* = .{ .l = c.big.t, .r = c.small.t, .assume = (try claimOf(arena, res.vars, c)).assume, .widths = .i64_only };
    }
    var claim_count: usize = 0;
    for (claim_of) |c| claim_count += @intFromBool(c != null);
    profile.note("claims", claim_count, claim_of.len * @sizeOf(?prove.Prover.Claim));
    claims_phase.end();
    const loop_phase = profile.begin("explore-loop");
    defer loop_phase.end();
    _ = try candidateLoop(arena, &scratch_state, prover, &res, candidates, claim_of, base_count);
    return res;
}

/// The candidate loop: steps 3 to 5 for each candidate of step 2 in order,
/// into `res`, whose first `base_count` variables are the base variables.
/// `claim_of` holds the first proof of each candidate, or null for one the
/// ledger covers. Each candidate's work allocates in `scratch_state`, reset
/// before it and the prover's arena. It returns what the generalizations
/// run ahead did (`GenAhead`), which the result does not depend on.
fn candidateLoop(arena: Allocator, scratch_state: *std.heap.ArenaAllocator, prover: *prove.Prover, res: *Result, candidates: []const explore.Candidate, claim_of: []const ?prove.Prover.Claim, base_count: usize) Error!GenAhead.Stats {
    const scratch = scratch_state.allocator();
    var ahead: Ahead = .{ .prover = prover, .vars = &res.vars, .claim_of = claim_of, .depth = prover.ahead };
    defer ahead.deinit();
    var gen_ahead: GenAhead = .{
        .gpa = prover.gpa,
        .engine = prover.engine,
        .candidates = candidates,
        .claim_of = claim_of,
        // A copy: the loop's growth of `res.vars` can move its buffer.
        .base = try arena.dupe(sig_mod.Sort, res.vars.sorts.items[0..base_count]),
        .depth = prover.gen_ahead,
        .scans = if (prover.gen_ahead == 0) &.{} else try arena.alloc(GenAhead.Scan, candidates.len),
    };
    @memset(gen_ahead.scans, .{});
    defer gen_ahead.deinit();
    // Where the loop waits: the first proof of each pair, its
    // generalization and its classification (`--profile`).
    var first_split: profile.Split = .{};
    var generalize_split: profile.Split = .{};
    var classify_split: profile.Split = .{};
    var generalize_splits: profile.GeneralizeSplits = .{};
    prover.splits = &generalize_splits;
    defer prover.splits = null;

    candidates: for (candidates, claim_of, 0..) |c, maybe_claim, ci| {
        _ = scratch_state.reset(.retain_capacity);
        try ahead.reach(scratch, ci);
        // The task of this candidate leaves the tasks in flight before the
        // launches, so `depth` tasks run ahead of it.
        const task = gen_ahead.take(ci);
        try gen_ahead.fill(scratch, ci, res.groups.items);
        const pair = [2]Term{ c.big.t, c.small.t };
        const claim = maybe_claim orelse {
            std.debug.assert(task == null); // `fill` launches no candidate the ledger covers
            res.explore_covered += 1;
            continue;
        };
        // A pair that is an instance of a group's equation joins that group
        // as a witness; only the group's own equation is ever admitted.
        const scan = gen_ahead.scanOf(ci);
        if (scan.joins orelse try firstInstance(scratch, res.groups.items, scan.checked, pair)) |gi| {
            const g = &res.groups.items[gi];
            if (g.witnesses.items.len < 3) try g.witnesses.append(arena, pair);
            try prover.release(res.vars, &.{claim});
            if (task) |t| gen_ahead.drop(t, .thrown);
            continue :candidates;
        }
        const first_mark = profile.Split.mark();
        const first = try prover.equation(res.vars, pair[0], pair[1], claim.assume, .i64_only);
        first_split.add(first_mark);
        switch (first) {
            .proved => {},
            .refuted => |r| {
                if (task) |t| gen_ahead.drop(t, .not_proved);
                res.refuted += 1;
                if (r.width == .i64) {
                    const vals = try arena.alloc(Value, base_count);
                    for (vals, r.values[0..base_count]) |*v, x| v.* = try dupeValue(arena, x);
                    try res.counterexamples.append(arena, vals);
                }
                continue;
            },
            .unknown => |why| {
                if (task) |t| gen_ahead.drop(t, .not_proved);
                try res.unproved.append(arena, .{ .pair = pair, .why = try arena.dupe(u8, why) });
                continue;
            },
        }
        // Generalization's new variables outlive the candidate: a group's equation names them.
        const generalize_mark = profile.Split.mark();
        const eq = if (task) |t|
            try gen_ahead.adopt(t, scratch, arena, prover, &res.vars)
        else
            try generalize.run(scratch, arena, prover, &res.vars, pair[0], pair[1], (try claimOf(scratch, res.vars, c)).conds);
        generalize_split.add(generalize_mark);
        const key = try generalize.key(scratch, res.vars, eq);
        if (find(res.groups.items, .explore, key)) |g| {
            if (g.witnesses.items.len < 3) try g.witnesses.append(arena, pair);
            continue;
        }
        const classify_mark = profile.Split.mark();
        const verdict = try classify.run(scratch, prover, res.vars, eq);
        classify_split.add(classify_mark);
        var g: Group = .{ .source = .explore, .key = try arena.dupe(u8, key), .eq = try dupeEquation(arena, verdict.eq), .class = try dupeClass(arena, verdict.class) };
        try g.witnesses.append(arena, pair);
        try res.groups.append(arena, g);
    }
    gen_ahead.finish();
    profile.note("groups", res.groups.items.len, res.groups.capacity * @sizeOf(Group));
    profile.note("answers_left", prover.pending.count(), 0);
    profile.note("hints_peak", ahead.hints_peak, 0);
    const st = gen_ahead.stats;
    profile.note("gen_ahead_launched", st.launched, 0);
    profile.note("gen_ahead_used", st.used, 0);
    profile.note("gen_ahead_not_proved", st.not_proved, 0);
    profile.note("gen_ahead_thrown", st.thrown, 0);
    profile.note("gen_ahead_used_queries", st.used_queries, 0);
    profile.note("gen_ahead_thrown_queries", st.thrown_queries, 0);
    first_split.print("first-proof");
    generalize_split.print("generalize");
    generalize_splits.lift.print("generalize-lift");
    generalize_splits.owner.print("generalize-owner");
    generalize_splits.conds.print("generalize-conds");
    classify_split.print("classify");
    return st;
}

// The first explore group, from index `from` on, that `pair` is an instance of.
fn firstInstance(scratch: Allocator, groups: []const Group, from: usize, pair: [2]Term) Allocator.Error!?usize {
    for (groups[from..], from..) |g, gi| {
        if (g.source != .explore) continue;
        if (try instanceOf(scratch, g.eq, pair)) return gi;
    }
    return null;
}

/// The prover counts a report prints.
const Counts = struct {
    queries: usize = 0,
    timeouts: usize = 0,
    narrow_refuted: usize = 0,

    fn of(p: *const prove.Prover) Counts {
        return .{ .queries = p.queries, .timeouts = p.timeouts, .narrow_refuted = p.narrow_refuted };
    }

    fn since(now: Counts, before: Counts) Counts {
        return .{ .queries = now.queries - before.queries, .timeouts = now.timeouts - before.timeouts, .narrow_refuted = now.narrow_refuted - before.narrow_refuted };
    }

    fn addTo(self: Counts, p: *prove.Prover) void {
        p.queries += self.queries;
        p.timeouts += self.timeouts;
        p.narrow_refuted += self.narrow_refuted;
    }
};

/// What step 1 found for one unjoined pair, before the merge into the
/// result. The pair began with the base variables only, so the `i`-th new
/// variable of its generalization is the base count plus `i`, of sort
/// `fresh[i]`.
const PairOut = struct {
    what: union(enum) {
        /// The ledger's equations join the pair.
        covered,
        unproved: struct { pair: [2]Term, why: []const u8 },
        proved: struct {
            pair: [2]Term,
            key: []const u8,
            eq: generalize.Equation,
            class: classify.Class,
            fresh: []const sig_mod.Sort,
            /// The counts of the classification, which only a new group keeps.
            class_counts: Counts,
        },
        /// A pair with no signature sorts to prove over.
        raw: struct { n: [2]Term, key: []const u8, eq: generalize.Equation },
    },
    /// The counts of the pair's proofs and generalization.
    counts: Counts = .{},
};

/// Step 1 over the unjoined critical pairs `pairs`, into `res`, on
/// `workers` concurrent tasks of the engine's `io`. Each task takes the next pair
/// not taken yet and has its own prover, variables, arenas and broken
/// slot; the outputs merge in pair order, so the result, and the broken
/// term that `broken` gets on `error.MeasureDidNotFall`, do not depend on
/// `workers`.
fn stepOneAll(arena: Allocator, gpa: Allocator, prover: *prove.Prover, res: *Result, pairs: []const [2]Term, workers: usize, step1_eqs: []const triage.Equation, norm: StepOneNorm, broken: *sig_mod.BrokenSlot) Error!void {
    std.debug.assert(workers > 0); // `--jobs` is at least 1 (report.parseArgs)
    const base_count = res.vars.sorts.items.len;
    const outs = try gpa.alloc(Error!PairOut, pairs.len);
    defer gpa.free(outs);
    const broken_of = try gpa.alloc(?sig_mod.Broken, pairs.len);
    defer gpa.free(broken_of);
    @memset(broken_of, null);
    const tasks = try gpa.alloc(StepOneTask, @min(workers, pairs.len));
    defer gpa.free(tasks);
    var shared: StepOneShared = .{ .pairs = pairs, .outs = outs, .broken_of = broken_of, .base = res.vars.sorts.items[0..base_count], .step1_eqs = step1_eqs, .norm = norm };
    for (tasks) |*t| t.* = .{
        .shared = &shared,
        .out_state = .init(profile.wrap(.step1_out, gpa)),
        // Every task is a client of the one engine, whose workers answer
        // the queries of all tasks in the order of their pairs.
        .prover = .init(undefined, gpa, prover.engine),
    };
    defer for (tasks) |*t| {
        t.prover.deinit();
        t.out_state.deinit();
    };
    var group: std.Io.Group = .init;
    const io = prover.engine.io;
    defer group.cancel(io);
    for (tasks) |*t| try group.concurrent(io, StepOneTask.run, .{t});
    try group.await(io);
    // Tasks take pairs in order, so the pairs taken are the first ones,
    // and a task takes none after a failure.
    const taken = @min(shared.next.load(.monotonic), pairs.len);
    for (outs[0..taken], broken_of[0..taken]) |o, b| {
        const out = o catch |err| switch (err) {
            // The term of the lowest pair that failed, whichever task recorded first.
            error.MeasureDidNotFall => {
                const kept = b.?; // a pair that gives error.MeasureDidNotFall recorded its term
                broken.kept = .{ .text = try broken.arena.dupe(u8, kept.text), .gap = kept.gap };
                return err;
            },
            else => return err,
        };
        try merge(arena, prover, res, base_count, out);
    }
    std.debug.assert(taken == pairs.len); // with no failure, which returned above, the tasks took every pair
}

const StepOneShared = struct {
    pairs: []const [2]Term,
    outs: []Error!PairOut,
    /// The broken term each pair recorded, copied to its task's output arena.
    broken_of: []?sig_mod.Broken,
    base: []const sig_mod.Sort,
    step1_eqs: []const triage.Equation,
    norm: StepOneNorm,
    /// The first pair no task took.
    next: std.atomic.Value(usize) = .init(0),
    failed: std.atomic.Value(bool) = .init(false),
};

const StepOneTask = struct {
    shared: *StepOneShared,
    prover: prove.Prover,
    /// The outputs of the task's pairs, which live until the merge.
    out_state: std.heap.ArenaAllocator,

    fn run(self: *StepOneTask) void {
        const sh = self.shared;
        const gpa = self.prover.gpa;
        var scratch_state = std.heap.ArenaAllocator.init(profile.wrap(.step1_scratch, gpa));
        defer scratch_state.deinit();
        self.prover.arena = scratch_state.allocator();
        var vars: sig_mod.Vars = .{};
        defer vars.deinit(gpa);
        var slot: sig_mod.BrokenSlot = .{ .arena = self.out_state.allocator() };
        var table: TableNorm = undefined;
        const tn: triage.Normalizer = switch (sh.norm) {
            .table => |knocked_out| blk: {
                table = .{ .gpa = gpa, .knocked_out = knocked_out, .broken = &slot };
                break :blk .{ .ctx = &table, .run = TableNorm.run };
            },
            .identity => .{ .ctx = &table, .run = identityNorm },
        };
        while (!sh.failed.load(.monotonic)) {
            const i = sh.next.fetchAdd(1, .monotonic);
            if (i >= sh.pairs.len) return;
            _ = scratch_state.reset(.retain_capacity);
            vars.sorts.clearRetainingCapacity();
            self.prover.lane = i;
            slot.kept = null;
            sh.outs[i] = blk: {
                vars.sorts.appendSlice(gpa, sh.base) catch |e| break :blk e;
                break :blk stepOne(self.out_state.allocator(), scratch_state.allocator(), gpa, &self.prover, &vars, sh.pairs[i], sh.step1_eqs, tn);
            };
            sh.broken_of[i] = slot.kept;
            if (sh.outs[i]) |_| {} else |_| sh.failed.store(true, .monotonic);
        }
    }
};
/// Step 1's work on the unjoined critical pair `n`. The search, proofs and
/// generalization allocate in `scratch`, the prover's arena; the output is
/// copied to `out`. `vars` holds the base variables, and generalization
/// adds its new ones to it with `gpa`.
fn stepOne(out: Allocator, scratch: Allocator, gpa: Allocator, prover: *prove.Prover, vars: *sig_mod.Vars, n: [2]Term, step1_eqs: []const triage.Equation, tn: triage.Normalizer) Error!PairOut {
    const base_count = vars.sorts.items.len;
    const start = Counts.of(prover);
    if (try triage.equalModulo(scratch, n[0], n[1], step1_eqs, tn, modulo_depth)) return .{ .what = .covered };
    // A pair over the signature's sorts goes through steps 3 to 5 like a
    // candidate of step 2; its reducts are equal where every variable is defined.
    const sorted = (try overSignature(scratch, gpa, vars.*, n)) orelse {
        const eq: generalize.Equation = .{ .lhs = n[0], .rhs = n[1], .conds = &.{} };
        return .{ .what = .{ .raw = .{ .n = try dupePair(out, n), .key = try rawKey(out, eq), .eq = try dupeEquation(out, try orient(scratch, eq)) } } };
    };
    // The side the measure ranks higher first, as step 2 puts its big term first.
    const oriented = try orient(scratch, .{ .lhs = sorted[0], .rhs = sorted[1], .conds = &.{} });
    const pair = [2]Term{ oriented.lhs, oriented.rhs };
    var conds: std.ArrayList(generalize.Cond) = .empty;
    var assume: std.ArrayList(@import("smt.zig").Assume) = .empty;
    for (0..base_count) |v| {
        const x: term.Var = @intCast(v);
        if (!pair[0].occurs(x) and !pair[1].occurs(x)) continue;
        try conds.append(scratch, .{ .speculatable = x });
        try assume.append(scratch, .{ .defined = x });
    }
    switch (try prover.equation(vars.*, pair[0], pair[1], assume.items, .i64_only)) {
        .proved => {},
        // Both reducts come from rows the table proved, so a refutation is a wrong row.
        .refuted => std.debug.panic("a step 1 pair is refuted: {f}", .{pairText(n)}),
        .unknown => |why| return .{ .what = .{ .unproved = .{ .pair = try dupePair(out, pair), .why = try out.dupe(u8, why) } }, .counts = Counts.of(prover).since(start) },
    }
    const eq = try generalize.run(scratch, gpa, prover, vars, pair[0], pair[1], conds.items);
    const key = try generalize.key(scratch, vars.*, eq);
    const classify_start = Counts.of(prover);
    // Only the merge knows whether the key starts a group, so every proved
    // pair is classified here, where tasks run in parallel.
    const verdict = try classify.run(scratch, prover, vars.*, eq);
    return .{ .what = .{ .proved = .{
        .pair = try dupePair(out, pair),
        .key = try out.dupe(u8, key),
        .eq = try dupeEquation(out, verdict.eq),
        .class = try dupeClass(out, verdict.class),
        .fresh = try out.dupe(sig_mod.Sort, vars.sorts.items[base_count..]),
        .class_counts = Counts.of(prover).since(classify_start),
    } }, .counts = classify_start.since(start) };
}

/// Merge `o`, the output of the next unjoined pair in pair order, into
/// `res` as a run of the pairs one at a time over `res.vars` would: the
/// pair's new variables are appended to `res.vars`, and its terms name them
/// there. A pair whose key has a group joins it, with at most 3 witnesses
/// for a pair over the signature's sorts.
fn merge(arena: Allocator, prover: *prove.Prover, res: *Result, base_count: usize, o: PairOut) Allocator.Error!void {
    o.counts.addTo(prover);
    switch (o.what) {
        .covered => res.step1_covered += 1,
        .unproved => |u| try res.unproved.append(arena, .{ .pair = try dupePair(arena, u.pair), .why = try arena.dupe(u8, u.why) }),
        .proved => |p| {
            const map: Renumber = .{ .base_count = base_count, .first = res.vars.sorts.items.len };
            try res.vars.sorts.appendSlice(arena, p.fresh);
            const pair = [2]Term{ try map.apply(arena, p.pair[0]), try map.apply(arena, p.pair[1]) };
            if (find(res.groups.items, .step1, p.key)) |g| {
                if (g.witnesses.items.len < 3) try g.witnesses.append(arena, pair);
                return;
            }
            p.class_counts.addTo(prover);
            var g: Group = .{ .source = .step1, .key = try arena.dupe(u8, p.key), .eq = try map.equation(arena, p.eq), .class = try dupeClass(arena, p.class) };
            try g.witnesses.append(arena, pair);
            try res.groups.append(arena, g);
        },
        // Over pattern variables, which no renumbering touches.
        .raw => |r| {
            const n = try dupePair(arena, r.n);
            if (find(res.groups.items, .step1, r.key)) |g| {
                try g.witnesses.append(arena, n);
                return;
            }
            var g: Group = .{ .source = .step1, .key = try arena.dupe(u8, r.key), .eq = try dupeEquation(arena, r.eq), .class = null };
            try g.witnesses.append(arena, n);
            try res.groups.append(arena, g);
        },
    }
}

/// A pair's variables numbered in the result: a base variable keeps its
/// number, and the pair's `i`-th new variable becomes `first + i`.
const Renumber = struct {
    base_count: usize,
    first: usize,

    fn variable(self: Renumber, v: term.Var) term.Var {
        return if (v < self.base_count) v else @intCast(v - self.base_count + self.first);
    }

    fn apply(self: Renumber, arena: Allocator, t: Term) Allocator.Error!Term {
        const x = switch (t) {
            .var_ => |v| return .{ .var_ = self.variable(v) },
            .app => |x| x,
        };
        const args = try arena.alloc(Term, x.args.len);
        for (args, x.args) |*o, a| o.* = try self.apply(arena, a);
        return .{ .app = .{ .sym = x.sym, .args = args } };
    }

    fn equation(self: Renumber, arena: Allocator, eq: generalize.Equation) Allocator.Error!generalize.Equation {
        const conds = try arena.alloc(generalize.Cond, eq.conds.len);
        for (conds, eq.conds) |*o, c| o.* = switch (c) {
            .int_owner => c,
            .speculatable => |v| .{ .speculatable = self.variable(v) },
            .is_lit => |v| .{ .is_lit = self.variable(v) },
            .nonzero_lit => |v| .{ .nonzero_lit = self.variable(v) },
        };
        return .{ .lhs = try self.apply(arena, eq.lhs), .rhs = try self.apply(arena, eq.rhs), .conds = conds };
    }
};

/// The claims sent ahead to the prover, a window at a time: before
/// candidate `i` is read, the claims of candidates `i` up to `i + window`
/// are asked, unless an earlier window covered them. Once the loop passes
/// the middle of a window, the `depth` windows after it are sent to the
/// engine (`Prover.hint`), so its queue holds work while the loop reads
/// the answers of the current window. The counts follow the asked windows
/// alone: a hint is never counted, and a hinted query that the loop never
/// reads changes no count.
///
/// The answers waiting are those of the asked window and of at most
/// `depth` hinted windows, where one prefetch of every claim held all of
/// them at once (the S1 recall's row 13 grew past 32 GB so).
pub const Ahead = struct {
    prover: *prove.Prover,
    /// The run's variables, read at each window. Generalization grows them
    /// between windows, and a growth can move them and free the old buffer,
    /// so a copy taken earlier can read freed memory.
    vars: *const sig_mod.Vars,
    claim_of: []const ?prove.Prover.Claim,
    /// Candidates per window.
    window: usize = 256,
    /// Windows hinted past the asked one; 0 hints none.
    depth: usize = prove.default_ahead,
    /// The first candidate of the current window.
    start: usize = 0,
    /// The first candidate no window covered.
    next: usize = 0,
    /// The first candidate no hint covered.
    hinted: usize = 0,
    /// The queries the hinted windows sent.
    hints: prove.Prover.Hints = .{},
    /// The queries of each hinted window in `hints`, oldest window first.
    hint_counts: std.ArrayList(usize) = .empty,
    /// The most hint references held at once.
    hints_peak: usize = 0,

    pub fn deinit(self: *Ahead) void {
        self.prover.releaseHints(&self.hints);
        self.hint_counts.deinit(self.prover.gpa);
    }

    /// Ask the window that starts at candidate `i`, when `i` is the first
    /// candidate no window covered, and hint the `depth` windows after it
    /// once `i` is past the middle of the current one. `reach` is called
    /// for every candidate in order. `scratch` holds the scripts.
    pub fn reach(self: *Ahead, scratch: Allocator, i: usize) prove.Error!void {
        if (i >= self.next) {
            std.debug.assert(i == self.next); // `reach` sees every candidate in order
            self.start = i;
            self.next = @min(self.claim_of.len, i + self.window);
            try self.prover.prefetch(self.vars.*, try self.claims(scratch, i, self.next));
            // The prefetch holds what the hints of this window sent; the
            // hints of later windows stay.
            if (self.hinted > i) {
                std.debug.assert(self.hint_counts.items.len > 0); // a window past `i` was hinted, so its count is kept
                self.prover.releaseOldestHints(&self.hints, self.hint_counts.orderedRemove(0));
            }
            self.hinted = @max(self.hinted, self.next);
        }
        if (i < self.start + self.window / 2) return;
        const goal = @min(self.claim_of.len, self.next + self.depth * self.window);
        while (self.hinted < goal) {
            const to = @min(goal, self.hinted + self.window);
            const held = self.hints.queries.items.len;
            try self.prover.hint(&self.hints, self.vars.*, try self.claims(scratch, self.hinted, to));
            try self.hint_counts.append(self.prover.gpa, self.hints.queries.items.len - held);
            self.hinted = to;
        }
        self.hints_peak = @max(self.hints_peak, self.hints.queries.items.len);
    }

    fn claims(self: *Ahead, scratch: Allocator, from: usize, to: usize) Allocator.Error![]const prove.Prover.Claim {
        var out: std.ArrayList(prove.Prover.Claim) = .empty;
        for (self.claim_of[from..to]) |c| if (c) |claim| try out.append(scratch, claim);
        return out.items;
    }
};

/// The generalizations of later candidates, run ahead of the candidate
/// loop on concurrent tasks of the engine's `io` (`--gen-ahead`), so that
/// the chains of dependent queries of several generalizations wait on the
/// engine at once. The loop still decides each candidate in order, and a
/// task computes only what the loop would compute for its candidate:
///
/// | Step of a candidate | Depends on earlier candidates | Ahead |
/// |---|---|---|
/// | join a group (`instanceOf`) | yes: the groups so far | no: the loop decides. A candidate that is an instance of a group at launch is not launched; one that joins a group made after its launch has its task thrown away |
/// | first proof | no | yes, to know whether to generalize; the loop reads the answer again, so the counts are the loop's own |
/// | generalization | only through the numbers of its new variables | yes, over the base variables, on the task's own prover; the loop renumbers the new variables (`Renumber`), as the step 1 merge does, and adds the task's counts |
/// | key, group, classification | yes | no |
///
/// A generalization reads the base variables of its pair and its own new
/// ones only, and a script names variables by first occurrence, so the
/// task's queries and answers are those the loop would have. A thrown-away
/// task changes nothing the loop keeps: its variables and counts are never
/// merged.
pub const GenAhead = struct {
    gpa: Allocator,
    engine: *engine_mod.Engine,
    candidates: []const explore.Candidate,
    claim_of: []const ?prove.Prover.Claim,
    /// The base variables, over which every task generalizes.
    base: []const sig_mod.Sort,
    /// The most tasks whose candidate the loop has not reached; 0 runs none.
    depth: usize,
    /// For each candidate, what its launch learned of the groups (empty
    /// when `depth` is 0).
    scans: []Scan,
    /// The tasks whose candidate the loop has not reached, in candidate order.
    live: std.ArrayList(*GenTask) = .empty,
    /// Tasks the loop does not use and has not awaited yet, oldest first.
    idle: std.ArrayList(*GenTask) = .empty,
    /// The first candidate no launch looked at.
    next: usize = 0,
    stats: Stats = .{},

    /// What a launch learned of a candidate: it is an instance of no explore
    /// group below `checked`, or of `joins` first.
    pub const Scan = struct { checked: usize = 0, joins: ?usize = null };

    /// What the tasks did, for `--profile` and the tests.
    pub const Stats = struct {
        launched: usize = 0,
        /// Tasks whose generalization the loop took.
        used: usize = 0,
        /// Tasks whose first proof did not prove, so they did not generalize.
        not_proved: usize = 0,
        /// Tasks whose candidate joined a group made after their launch.
        thrown: usize = 0,
        /// The queries of the used and of the thrown-away tasks, first proofs included.
        used_queries: usize = 0,
        thrown_queries: usize = 0,
    };

    /// Why the loop lets go of a task it does not use.
    const Drop = enum { not_proved, thrown };

    /// Launch the tasks of the candidates after `at`, up to `depth` tasks
    /// the loop has not reached, skipping a candidate the ledger covers or
    /// that is an instance of a group of `groups`, the groups so far.
    pub fn fill(self: *GenAhead, scratch: Allocator, at: usize, groups: []const Group) Error!void {
        if (self.depth == 0) return;
        self.next = @max(self.next, at + 1);
        while (self.live.items.len < self.depth and self.next < self.candidates.len) {
            const j = self.next;
            self.next += 1;
            const claim = self.claim_of[j] orelse continue;
            const c = self.candidates[j];
            // Groups only grow, so the first group the pair is an instance
            // of now stays the first, and the loop takes it when it reaches the pair.
            const joins = try firstInstance(scratch, groups, 0, .{ c.big.t, c.small.t });
            self.scans[j] = .{ .checked = groups.len, .joins = joins };
            if (joins != null) continue;
            try self.live.ensureUnusedCapacity(self.gpa, 1);
            try self.idle.ensureTotalCapacity(self.gpa, self.depth + 1);
            const t = try self.gpa.create(GenTask);
            t.* = .{ .ci = j, .candidate = c, .assume = claim.assume, .base = self.base, .engine = self.engine, .gpa = self.gpa, .state = .init(profile.wrap(.gen_ahead, self.gpa)) };
            t.future = self.engine.io.concurrent(GenTask.run, .{t}) catch |err| {
                t.state.deinit();
                self.gpa.destroy(t);
                return err;
            };
            self.live.appendAssumeCapacity(t);
            self.stats.launched += 1;
        }
    }

    /// What a launch learned of candidate `ci`.
    pub fn scanOf(self: GenAhead, ci: usize) Scan {
        return if (self.scans.len == 0) .{} else self.scans[ci];
    }

    /// The task of candidate `ci`, which the loop reached, or null when none was launched.
    pub fn take(self: *GenAhead, ci: usize) ?*GenTask {
        if (self.live.items.len == 0 or self.live.items[0].ci != ci) return null;
        return self.live.orderedRemove(0);
    }

    /// The generalization of task `t`, whose first proof proved, as the loop
    /// would have made it over `vars`: its new variables are appended to
    /// `vars` with `arena`, and its counts are added to `prover`. The
    /// equation is in `scratch`.
    pub fn adopt(self: *GenAhead, t: *GenTask, scratch: Allocator, arena: Allocator, prover: *prove.Prover, vars: *sig_mod.Vars) Error!generalize.Equation {
        defer self.free(t);
        const out = try t.future.await(self.engine.io);
        self.stats.used += 1;
        self.stats.used_queries += t.queries;
        const p = switch (out) {
            .proved => |p| p,
            .not_proved => unreachable, // the loop's first proof of the candidate proved, and an answer depends only on its script
        };
        const map: Renumber = .{ .base_count = self.base.len, .first = vars.sorts.items.len };
        try vars.sorts.appendSlice(arena, p.fresh);
        p.counts.addTo(prover);
        return map.equation(scratch, p.eq);
    }

    /// Let go of task `t`, whose generalization the loop does not use. It
    /// is awaited later, so the loop does not wait for it.
    pub fn drop(self: *GenAhead, t: *GenTask, why: Drop) void {
        switch (why) {
            .not_proved => self.stats.not_proved += 1,
            .thrown => self.stats.thrown += 1,
        }
        t.thrown = why == .thrown;
        // `fill` reserved room for `depth + 1` idle tasks.
        self.idle.appendAssumeCapacity(t);
        if (self.idle.items.len > self.depth) self.reap(self.idle.orderedRemove(0));
    }

    /// Await every task the loop let go of; the stats are then complete.
    pub fn finish(self: *GenAhead) void {
        for (self.idle.items) |t| self.reap(t);
        self.idle.clearRetainingCapacity();
    }

    /// Await and free every task, on success or on an error of the loop.
    pub fn deinit(self: *GenAhead) void {
        for (self.live.items) |t| {
            _ = t.future.await(self.engine.io) catch {};
            self.free(t);
        }
        self.finish();
        self.live.deinit(self.gpa);
        self.idle.deinit(self.gpa);
    }

    // Await a task the loop does not use. Its output and error are
    // discarded: the loop computed or skipped its candidate itself.
    fn reap(self: *GenAhead, t: *GenTask) void {
        _ = t.future.await(self.engine.io) catch {};
        if (t.thrown) self.stats.thrown_queries += t.queries;
        self.free(t);
    }

    fn free(self: *GenAhead, t: *GenTask) void {
        t.state.deinit();
        self.gpa.destroy(t);
    }
};

/// One generalization run ahead (`GenAhead`), with its own prover and arena.
pub const GenTask = struct {
    ci: usize,
    candidate: explore.Candidate,
    /// The assumptions of the candidate's first proof.
    assume: []const smt.Assume,
    base: []const sig_mod.Sort,
    engine: *engine_mod.Engine,
    gpa: Allocator,
    /// The task's proofs and output, freed when the loop lets go of it.
    state: std.heap.ArenaAllocator,
    future: std.Io.Future(prove.Error!Out) = undefined,
    /// The queries the task asked; the loop reads it after `await`.
    queries: usize = 0,
    thrown: bool = false,

    const Out = union(enum) {
        not_proved,
        /// The equation over the base variables and the task's new ones,
        /// numbered from the base count; their sorts; and the counts of the
        /// generalization alone.
        proved: struct { eq: generalize.Equation, fresh: []const sig_mod.Sort, counts: Counts },
    };

    fn run(self: *GenTask) prove.Error!Out {
        const a = self.state.allocator();
        var prover = prove.Prover.init(a, self.gpa, self.engine);
        defer {
            self.queries = prover.queries;
            prover.deinit();
        }
        // After the loop's own queries, and earlier candidates first.
        prover.lane = self.ci + 1;
        var vars: sig_mod.Vars = .{};
        try vars.sorts.appendSlice(a, self.base);
        const c = self.candidate;
        if (try prover.equation(vars, c.big.t, c.small.t, self.assume, .i64_only) != .proved) return .not_proved;
        const start = Counts.of(&prover);
        const eq = try generalize.run(a, a, &prover, &vars, c.big.t, c.small.t, (try claimOf(a, vars, c)).conds);
        return .{ .proved = .{ .eq = eq, .fresh = vars.sorts.items[self.base.len..], .counts = Counts.of(&prover).since(start) } };
    }
};

fn dupeValue(arena: Allocator, v: Value) Allocator.Error!Value {
    const each = struct {
        fn all(a: Allocator, xs: []const Value) Allocator.Error![]const Value {
            const out = try a.alloc(Value, xs.len);
            for (out, xs) |*o, x| o.* = try dupeValue(a, x);
            return out;
        }
    };
    return switch (v) {
        .bottom, .int, .float, .bool_ => v,
        .str => |x| .{ .str = try arena.dupe(u8, x) },
        .agg => |xs| .{ .agg = try each.all(arena, xs) },
        .list => |xs| .{ .list = try each.all(arena, xs) },
        .tag => |t| .{ .tag = .{ .name = t.name, .payload = try each.all(arena, t.payload) } },
        .closure, .numeral => unreachable, // signature terms are built only from the enumerated symbols, which hold no closure or numeral
    };
}

fn dupePair(arena: Allocator, pair: [2]Term) Allocator.Error![2]Term {
    return .{ try term.dupe(arena, pair[0]), try term.dupe(arena, pair[1]) };
}

fn dupeEquation(arena: Allocator, eq: generalize.Equation) Allocator.Error!generalize.Equation {
    return .{ .lhs = try term.dupe(arena, eq.lhs), .rhs = try term.dupe(arena, eq.rhs), .conds = try arena.dupe(generalize.Cond, eq.conds) };
}

fn dupeClass(arena: Allocator, c: classify.Class) Allocator.Error!classify.Class {
    const text = struct {
        fn of(a: Allocator, t: ?[]const u8) Allocator.Error!?[]const u8 {
            return if (t) |x| try a.dupe(u8, x) else null;
        }
    };
    return switch (c) {
        .f_rule => |f| .{ .f_rule = .{ .row = try text.of(arena, f.row), .unstated = try text.of(arena, f.unstated) } },
        .unoriented => |x| .{ .unoriented = try arena.dupe(u8, x) },
        .context => |x| .{ .context = try arena.dupe(u8, x) },
        .out_of_scope => |x| .{ .out_of_scope = try arena.dupe(u8, x) },
        .unproved => |x| .{ .unproved = try arena.dupe(u8, x) },
    };
}

// A pair equal only where no variable is ⊥ is claimed with every variable
// it reads speculatable; generalization drops the conditions it can.
fn claimOf(arena: Allocator, vars: sig_mod.Vars, c: explore.Candidate) Allocator.Error!struct { conds: []const generalize.Cond, assume: []const @import("smt.zig").Assume } {
    var conds: std.ArrayList(generalize.Cond) = .empty;
    var assume: std.ArrayList(@import("smt.zig").Assume) = .empty;
    if (c.defined) for (0..vars.sorts.items.len) |v| {
        const x: term.Var = @intCast(v);
        if (!c.big.t.occurs(x) and !c.small.t.occurs(x)) continue;
        try conds.append(arena, .{ .speculatable = x });
        try assume.append(arena, .{ .defined = x });
    };
    return .{ .conds = conds.items, .assume = assume.items };
}

// The pair with each variable renamed to a base variable of the sort the
// pair gives it, in order, and each integer owner at `I64`, or null when a
// variable, an owner or a node has no signature sort, or a sort has more
// variables than the base has. Base variables are what witnesses name.
// `vars` holds the base variables only, so no pair takes a new variable
// of another pair's generalization.
fn overSignature(arena: Allocator, gpa: Allocator, vars: sig_mod.Vars, pair: [2]Term) Allocator.Error!?[2]Term {
    const kinds = (try cp.varKinds(arena, gpa, pair)) orelse return null;
    const map = try arena.alloc(?term.Var, kinds.len);
    var used: std.ArrayList(term.Var) = .empty;
    for (kinds, map) |k, *m| m.* = if (k) |kind| blk: {
        const sort: sig_mod.Sort = switch (kind) {
            .bool_ => .bool,
            .int => .i64,
            .other => return null,
        };
        for (vars.sorts.items, 0..) |s, v| {
            const x: term.Var = @intCast(v);
            if (s != sort or std.mem.findScalar(term.Var, used.items, x) != null) continue;
            try used.append(arena, x);
            break :blk x;
        }
        return null;
    } else null;
    var out: [2]Term = undefined;
    for (pair, &out) |t, *o| {
        o.* = (try renamed(arena, t, map)) orelse return null;
        _ = sig_mod.checkSort(vars, o.*) orelse return null;
    }
    return out;
}

fn renamed(arena: Allocator, t: Term, map: []const ?term.Var) Allocator.Error!?Term {
    switch (t) {
        .var_ => |v| return .{ .var_ = map[v].? },
        .app => |x| {
            var sym = x.sym;
            if (sym.owner) |o| switch (o) {
                .bind => sym.owner = .{ .fixed = .i64 },
                .fixed => |f| if (f != .i64 and f != .bool_) return null,
            };
            const args = try arena.alloc(Term, x.args.len);
            for (x.args, args) |a, *r| r.* = (try renamed(arena, a, map)) orelse return null;
            return .{ .app = .{ .sym = sym, .args = args } };
        },
    }
}

const PairText = struct {
    pair: [2]Term,
    pub fn format(self: PairText, w: *std.Io.Writer) std.Io.Writer.Error!void {
        try term.write(w, self.pair[0]);
        try w.writeAll(" = ");
        try term.write(w, self.pair[1]);
    }
};

fn pairText(pair: [2]Term) PairText {
    return .{ .pair = pair };
}

fn find(groups: []Group, source: Source, key: []const u8) ?*Group {
    for (groups) |*g| if (g.source == source and std.mem.eql(u8, g.key, key)) return g;
    return null;
}

fn orient(arena: Allocator, eq: generalize.Equation) Allocator.Error!generalize.Equation {
    const order = @import("order.zig");
    const lits = try eq.lits(arena);
    if (!order.orient(eq.lhs, eq.rhs, lits).oriented and order.orient(eq.rhs, eq.lhs, lits).oriented) return .{ .lhs = eq.rhs, .rhs = eq.lhs, .conds = eq.conds };
    return eq;
}

// The key of an equation over terms without signature sorts.
fn rawKey(arena: Allocator, eq: generalize.Equation) Allocator.Error![]const u8 {
    var order: std.ArrayList(term.Var) = .empty;
    try occurrences(arena, eq.lhs, &order);
    try occurrences(arena, eq.rhs, &order);
    var out: std.Io.Writer.Allocating = .init(arena);
    term.writeRenamed(&out.writer, eq.lhs, order.items) catch return error.OutOfMemory;
    out.writer.writeAll(" = ") catch return error.OutOfMemory;
    term.writeRenamed(&out.writer, eq.rhs, order.items) catch return error.OutOfMemory;
    return out.written();
}

fn occurrences(arena: Allocator, t: Term, order: *std.ArrayList(term.Var)) Allocator.Error!void {
    switch (t) {
        .var_ => |v| if (std.mem.findScalar(term.Var, order.items, v) == null) try order.append(arena, v),
        .app => |x| for (x.args) |a| try occurrences(arena, a, order),
    }
}

fn instanceOf(arena: Allocator, eq: generalize.Equation, pair: [2]Term) Allocator.Error!bool {
    const eqs = [_]triage.Equation{.{ .lhs = eq.lhs, .rhs = eq.rhs, .normalize = true, .conds = eq.conds }};
    const Same = struct {
        fn run(_: *anyopaque, _: Allocator, t: Term) sig_mod.NormalError!?Term {
            return t;
        }
    };
    var dummy: u8 = 0;
    const id: triage.Normalizer = .{ .ctx = &dummy, .run = Same.run };
    // One ledger step and no normalization: the pair is the equation at a position.
    return triage.equalModulo(arena, pair[0], pair[1], &eqs, id, 1) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        error.MeasureDidNotFall => unreachable, // `Same` normalizes nothing, so no driver runs
    };
}

test "claims are sent ahead one window at a time, so at most one window's answers wait, and every proof reads its answer" {
    const testing = std.testing;
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var vars = try sig_mod.Vars.base(testing.allocator, sig_mod.find("S2").?);
    defer vars.deinit(testing.allocator);
    const engine = try prove.testEngine(2, 2048);
    defer engine.destroy();
    var p = prove.Prover.init(a, testing.allocator, engine);
    defer p.deinit();
    if (p.z3_missing != null) return error.SkipZigTest;
    const texts = [_][2][]const u8{
        .{ "Num.I64.times(x2, 1)", "x2" },
        .{ "Num.I64.plus(x2, 1)", "x2" },
        .{ "Num.I64.plus(x2, 0)", "x2" },
        .{ "Num.I64.minus(x2, 0)", "x2" },
        .{ "Num.I64.times(x2, 2)", "Num.I64.plus(x2, x2)" },
    };
    var claim_of: [texts.len]?prove.Prover.Claim = undefined;
    for (&claim_of, texts, 0..) |*c, t, i| c.* = if (i == 2) null else .{ .l = try term.parse(a, t[0]), .r = try term.parse(a, t[1]), .assume = &.{}, .widths = .i64_only };
    var ahead: Ahead = .{ .prover = &p, .vars = &vars, .claim_of = &claim_of, .window = 2 };
    defer ahead.deinit();
    for (claim_of, [_]bool{ true, false, true, true, true }, 0..) |maybe, proves, i| {
        try ahead.reach(a, i);
        try testing.expect(p.pending.count() <= ahead.window);
        const c = maybe orelse continue;
        const sent = p.queries;
        try testing.expectEqual(proves, try p.equation(vars, c.l, c.r, c.assume, c.widths) == .proved);
        try testing.expectEqual(sent, p.queries);
    }
    try testing.expectEqual(@as(usize, 0), p.pending.count());
}

// The claims of `ahead.claim_of` read as the loop reads them, up to
// candidate `stop`: a candidate whose index is 1 modulo 4 joins a group, so
// its answer is released unread. It checks the bounds of the answers that
// wait at every candidate.
fn readAhead(a: Allocator, p: *prove.Prover, vars: sig_mod.Vars, ahead: *Ahead, stop: usize, outcomes: *std.ArrayList(std.meta.Tag(prove.Outcome))) (prove.Error || error{TestUnexpectedResult})!void {
    const testing = std.testing;
    for (ahead.claim_of[0..stop], 0..) |maybe, i| {
        try ahead.reach(a, i);
        // Each claim here is at `I64` only, so a window holds at most `window` queries.
        try testing.expect(p.pending.count() <= ahead.window);
        try testing.expect(ahead.hints.queries.items.len <= ahead.depth * ahead.window);
        try testing.expect(ahead.hint_counts.items.len <= ahead.depth);
        const c = maybe orelse continue;
        if (i % 4 == 1) {
            try p.release(vars, &.{c});
            continue;
        }
        try outcomes.append(a, try p.equation(vars, c.l, c.r, c.assume, c.widths));
    }
}

test "windows hinted ahead change no outcome and no count, hold at most depth windows of hints, and a hint never read is released" {
    const testing = std.testing;
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var vars = try sig_mod.Vars.base(testing.allocator, sig_mod.find("S2").?);
    defer vars.deinit(testing.allocator);
    const engine = try prove.testEngine(3, 2048);
    defer engine.destroy();
    var claim_of: [23]?prove.Prover.Claim = undefined;
    for (&claim_of, 0..) |*c, i| {
        const op = if (i % 2 == 0) "plus" else "times";
        const l = try std.fmt.allocPrint(a, "Num.I64.{s}(x2, {d})", .{ op, i / 2 });
        c.* = if (i % 7 == 3) null else .{ .l = try term.parse(a, l), .r = try term.parse(a, "x2"), .assume = &.{}, .widths = .i64_only };
    }
    // Every depth reads the claims to the end, then only to the middle of the
    // third window, so the hints past it are never read.
    for ([_]usize{ claim_of.len, 5 }) |stop| {
        var reference: ?struct { outcomes: []const std.meta.Tag(prove.Outcome), queries: usize } = null;
        for ([_]usize{ 0, 1, 2, 5, prove.max_ahead }) |depth| {
            var p = prove.Prover.init(a, testing.allocator, engine);
            defer p.deinit();
            if (p.z3_missing != null) return error.SkipZigTest;
            var ahead: Ahead = .{ .prover = &p, .vars = &vars, .claim_of = &claim_of, .window = 2, .depth = depth };
            defer ahead.deinit();
            var outcomes: std.ArrayList(std.meta.Tag(prove.Outcome)) = .empty;
            try readAhead(a, &p, vars, &ahead, stop, &outcomes);
            if (depth > 0) try testing.expect(ahead.hints_peak > 0);
            if (stop == claim_of.len) {
                // Every window was asked, so each hint was let go at its window.
                try testing.expectEqual(@as(usize, 0), ahead.hints.queries.items.len);
                try testing.expectEqual(@as(usize, 0), ahead.hint_counts.items.len);
                try testing.expectEqual(@as(usize, 0), p.pending.count());
            }
            if (reference) |r| {
                try testing.expectEqualSlices(std.meta.Tag(prove.Outcome), r.outcomes, outcomes.items);
                try testing.expectEqual(r.queries, p.queries);
            } else reference = .{ .outcomes = outcomes.items, .queries = p.queries };
        }
        try testing.expect(std.mem.findScalar(std.meta.Tag(prove.Outcome), reference.?.outcomes, .proved) != null);
        try testing.expect(std.mem.findScalar(std.meta.Tag(prove.Outcome), reference.?.outcomes, .refuted) != null);
    }
}

test "a window sent ahead after the variables grew reads them where they are now, not a freed buffer" {
    const testing = std.testing;
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const engine = try prove.testEngine(2, 2048);
    defer engine.destroy();
    var p = prove.Prover.init(a, testing.allocator, engine);
    defer p.deinit();
    if (p.z3_missing != null) return error.SkipZigTest;
    // The base variables with no room left, so the next new variable moves
    // them and frees the old buffer, as a generalization does in step 2.
    const base = try sig_mod.Vars.base(a, sig_mod.find("S2").?);
    var vars: sig_mod.Vars = .{};
    defer vars.deinit(testing.allocator);
    try vars.sorts.ensureTotalCapacityPrecise(testing.allocator, base.sorts.items.len);
    vars.sorts.appendSliceAssumeCapacity(base.sorts.items);
    const claim_of = [_]?prove.Prover.Claim{
        .{ .l = try term.parse(a, "Num.I64.plus(x2, 0)"), .r = try term.parse(a, "x2"), .assume = &.{}, .widths = .i64_only },
        .{ .l = try term.parse(a, "Num.I64.times(x2, 1)"), .r = try term.parse(a, "x2"), .assume = &.{}, .widths = .i64_only },
    };
    var ahead: Ahead = .{ .prover = &p, .vars = &vars, .claim_of = &claim_of, .window = 1 };
    defer ahead.deinit();
    try ahead.reach(a, 0);
    const old = vars.sorts.items.ptr;
    _ = try vars.fresh(testing.allocator, .i64);
    try testing.expect(vars.sorts.items.ptr != old);
    try ahead.reach(a, 1);
    try testing.expectEqual(@as(usize, 2), p.pending.count());
    const sent = p.queries;
    for (claim_of) |c| try testing.expect(try p.equation(vars, c.?.l, c.?.r, c.?.assume, c.?.widths) == .proved);
    try testing.expectEqual(sent, p.queries);
}

test "a step 1 pair keeps in the result arena only what the result keeps, not its proofs" {
    const testing = std.testing;
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    var counting = std.testing.FailingAllocator.init(arena.allocator(), .{});
    const a = counting.allocator();
    var out_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer out_state.deinit();
    var scratch_state = std.heap.ArenaAllocator.init(testing.allocator);
    defer scratch_state.deinit();
    const engine = try prove.testEngine(2, 2048);
    defer engine.destroy();
    var p = prove.Prover.init(scratch_state.allocator(), testing.allocator, engine);
    defer p.deinit();
    var res: Result = .{ .vars = try sig_mod.Vars.base(a, sig_mod.find("S1").?), .pairs = &.{}, .explored = undefined };
    const base_count = res.vars.sorts.items.len;
    var vars = try sig_mod.Vars.base(testing.allocator, sig_mod.find("S1").?);
    defer vars.deinit(testing.allocator);
    // The exhaustive check proves `Bool.not(Bool.not(x0))` equal to `x0`.
    const n = [2]Term{ try term.parse(a, "Bool.not(Bool.not(x0))"), try term.parse(a, "x0") };
    try merge(a, &p, &res, base_count, try stepOne(out_state.allocator(), scratch_state.allocator(), testing.allocator, &p, &vars, n, &.{}, testing_same));
    try testing.expectEqual(@as(usize, 1), res.groups.items.len);
    const witness = res.groups.items[0].witnesses.items[0];
    // The same pair again joins the group: its witness is all it keeps.
    _ = scratch_state.reset(.retain_capacity);
    const o = try stepOne(out_state.allocator(), scratch_state.allocator(), testing.allocator, &p, &vars, n, &.{}, testing_same);
    const before = counting.allocated_bytes;
    try merge(a, &p, &res, base_count, o);
    try testing.expectEqual(@as(usize, 1), res.groups.items.len);
    try testing.expectEqual(@as(usize, 2), res.groups.items[0].witnesses.items.len);
    const kept = counting.allocated_bytes - before;
    var witness_count = std.testing.FailingAllocator.init(arena.allocator(), .{});
    _ = try dupePair(witness_count.allocator(), witness);
    try testing.expectEqual(witness_count.allocated_bytes, kept);
}

// A normalizer that leaves every term as it is, so no pair is joined.
const testing_same: triage.Normalizer = .{ .ctx = @ptrCast(@constCast(&testing_same_ctx)), .run = identityNorm };

fn identityNorm(_: *anyopaque, _: Allocator, t: Term) sig_mod.NormalError!?Term {
    return t;
}
const testing_same_ctx: u8 = 0;

// The step 1 part of `res` as text, with every variable by its number.
fn step1Text(arena: Allocator, res: Result) std.Io.Writer.Error![]const u8 {
    var out: std.Io.Writer.Allocating = .init(arena);
    const w = &out.writer;
    try w.print("vars {any}\ncovered {d}\n", .{ res.vars.sorts.items, res.step1_covered });
    for (res.unproved.items) |u| try w.print("unproved {f}: {s}\n", .{ pairText(u.pair), u.why });
    for (res.groups.items) |g| {
        try w.print("group {s} {s}\n  eq {f} conds {any}\n  class ", .{ @tagName(g.source), g.key, pairText(.{ g.eq.lhs, g.eq.rhs }), g.eq.conds });
        if (g.class) |c| switch (c) {
            .f_rule => |f| try w.print("f_rule {?s} {?s}\n", .{ f.row, f.unstated }),
            inline .unoriented, .context, .out_of_scope, .unproved => |x, tag| try w.print("{s} {s}\n", .{ @tagName(tag), x }),
        } else try w.writeAll("none\n");
        for (g.witnesses.items) |x| try w.print("  witness {f}\n", .{pairText(x)});
    }
    return out.written();
}

test "step 1 on several tasks gives the result of one task: groups, witnesses, new variables and counts" {
    const testing = std.testing;
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const S1 = sig_mod.find("S1").?;
    // Bool terms only, so the exhaustive check proves without `z3`.
    const texts = [_][2][]const u8{
        // Generalizes to `Bool.not(Bool.not(x)) = x` with a new variable for `and_(x0, x1)`.
        .{ "Bool.not(Bool.not(and_(x0, x1)))", "and_(x0, x1)" },
        // Three bool variables, more than the base has: a raw group, with no witness limit.
        .{ "and_(and_(x0, x1), x2)", "and_(x0, and_(x1, x2))" },
        // Joins the first group, with a new variable of its own.
        .{ "Bool.not(Bool.not(or_(x0, x1)))", "or_(x0, x1)" },
        // Its own group, whose equation names the third new variable.
        .{ "and_(or_(x0, x1), or_(x0, x1))", "or_(x0, x1)" },
        .{ "and_(and_(x1, x2), x0)", "and_(x1, and_(x2, x0))" },
        // The third witness of the first group.
        .{ "Bool.not(Bool.not(x0))", "x0" },
        .{ "and_(and_(x2, x0), x1)", "and_(x2, and_(x0, x1))" },
        // A fourth instance of the first group: not kept as a witness.
        .{ "Bool.not(Bool.not(x1))", "x1" },
        .{ "and_(and_(x1, x0), x2)", "and_(x1, and_(x0, x2))" },
        // Joined by the ledger equation below.
        .{ "or_(x0, False)", "x0" },
    };
    var pairs: [texts.len][2]Term = undefined;
    for (&pairs, texts) |*p, t| p.* = .{ try term.parse(a, t[0]), try term.parse(a, t[1]) };
    const eqs = [_]triage.Equation{.{ .lhs = try term.parse(a, "or_(x0, False)"), .rhs = try term.parse(a, "x0"), .normalize = false }};

    var expected: ?[]const u8 = null;
    var expected_queries: usize = 0;
    for ([_]usize{ 1, 2, 3, 4, 16 }) |workers| {
        var scratch_state = std.heap.ArenaAllocator.init(testing.allocator);
        defer scratch_state.deinit();
        const engine = try prove.testEngine(2, 2048);
        defer engine.destroy();
        var p = prove.Prover.init(scratch_state.allocator(), testing.allocator, engine);
        defer p.deinit();
        var res: Result = .{ .vars = try sig_mod.Vars.base(a, S1), .pairs = &.{}, .explored = undefined };
        const base_count = res.vars.sorts.items.len;
        var broken: sig_mod.BrokenSlot = .{ .arena = a };
        try stepOneAll(a, testing.allocator, &p, &res, &pairs, workers, &eqs, .identity, &broken);
        const text = try step1Text(a, res);
        if (expected) |e| {
            try testing.expectEqualStrings(e, text);
            try testing.expectEqual(expected_queries, p.queries);
            continue;
        }
        expected = text;
        expected_queries = p.queries;
        // What one task gives is the sequential run's result.
        try testing.expectEqual(@as(usize, 1), res.step1_covered);
        try testing.expectEqual(@as(usize, 3), res.groups.items.len);
        try testing.expectEqual(@as(usize, 3), res.groups.items[0].witnesses.items.len);
        try testing.expectEqual(@as(usize, 4), res.groups.items[1].witnesses.items.len);
        try testing.expectEqual(@as(?classify.Class, null), res.groups.items[1].class);
        // The pairs of groups 1 and 3 each kept one new variable, in pair order.
        try testing.expectEqual(base_count + 3, res.vars.sorts.items.len);
        try testing.expect(res.groups.items[0].eq.lhs.occurs(@intCast(base_count)));
        try testing.expect(res.groups.items[2].eq.lhs.occurs(@intCast(base_count + 2)));
    }
}

test "step 1 on 16 tasks over many pairs that each add a variable gives the result of one task" {
    const testing = std.testing;
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const S1 = sig_mod.find("S1").?;
    // Bool terms only, so the exhaustive check proves without `z3`. Each
    // pair generalizes its compound term `c` to a new variable.
    const leaves = [_][]const u8{ "x0", "Bool.not(x1)" };
    var pairs: std.ArrayList([2]Term) = .empty;
    for ([_][]const u8{ "and_", "or_" }) |op| for (leaves) |l| for (leaves) |r| {
        const c = try std.fmt.allocPrint(a, "{s}({s}, {s})", .{ op, l, r });
        try pairs.append(a, .{ try term.parse(a, try std.fmt.allocPrint(a, "Bool.not(Bool.not({s}))", .{c})), try term.parse(a, c) });
        try pairs.append(a, .{ try term.parse(a, try std.fmt.allocPrint(a, "and_({s}, {s})", .{ c, c })), try term.parse(a, c) });
    };
    var expected: ?[]const u8 = null;
    for ([_]usize{ 1, 16 }) |workers| {
        var scratch_state = std.heap.ArenaAllocator.init(testing.allocator);
        defer scratch_state.deinit();
        const engine = try prove.testEngine(2, 2048);
        defer engine.destroy();
        var p = prove.Prover.init(scratch_state.allocator(), testing.allocator, engine);
        defer p.deinit();
        var res: Result = .{ .vars = try sig_mod.Vars.base(a, S1), .pairs = &.{}, .explored = undefined };
        const base_count = res.vars.sorts.items.len;
        var broken: sig_mod.BrokenSlot = .{ .arena = a };
        try stepOneAll(a, testing.allocator, &p, &res, pairs.items, workers, &.{}, .identity, &broken);
        const text = try step1Text(a, res);
        if (expected) |e| {
            try testing.expectEqualStrings(e, text);
            continue;
        }
        expected = text;
        // Every pair proves, and more than half of the pairs keep a new variable.
        try testing.expectEqual(@as(usize, 0), res.unproved.items.len);
        try testing.expect(res.vars.sorts.items.len > base_count + pairs.items.len / 2);
    }
}

// The candidate loop's part of `res` as text, with every variable by its
// number, and the counts of `p`.
fn loopText(arena: Allocator, res: Result, p: *const prove.Prover) std.Io.Writer.Error![]const u8 {
    var out: std.Io.Writer.Allocating = .init(arena);
    const w = &out.writer;
    try w.print("{s}refuted {d} counterexamples {d} explore_covered {d}\n", .{ try step1Text(arena, res), res.refuted, res.counterexamples.items.len, res.explore_covered });
    for (res.counterexamples.items) |vals| try w.print("  counterexample {any}\n", .{vals});
    try w.print("queries {d} timeouts {d} narrow_refuted {d}\n", .{ p.queries, p.timeouts, p.narrow_refuted });
    return out.written();
}

test "the candidate loop gives the same result with generalizations run ahead: groups, witnesses, new variables and counts" {
    const testing = std.testing;
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const S2 = sig_mod.find("S2").?;
    const texts = [_]?[2][]const u8{
        // A group over every integer owner, through a new variable.
        .{ "Num.I64.plus(Num.I64.times(x2, x3), 0)", "Num.I64.times(x2, x3)" },
        // An instance of the first group, which a task launched before the group exists generalizes for nothing.
        .{ "Num.I64.plus(Num.I64.minus(x2, x3), 0)", "Num.I64.minus(x2, x3)" },
        // Refuted, so its task does not generalize.
        .{ "Num.I64.plus(x2, 1)", "x2" },
        // A Bool group with a new variable, and an instance of it.
        .{ "Bool.not(Bool.not(and_(x0, x1)))", "and_(x0, x1)" },
        .{ "Bool.not(Bool.not(or_(x0, x1)))", "or_(x0, x1)" },
        // Covered by the ledger: no claim.
        null,
        .{ "Num.I64.times(Num.I64.plus(x2, x3), 1)", "Num.I64.plus(x2, x3)" },
        .{ "and_(or_(x0, x1), or_(x0, x1))", "or_(x0, x1)" },
        // Refuted where `x2` is undefined, so its task does not generalize either.
        .{ "Num.I64.minus(x2, x2)", "0" },
        // An instance of the group of candidate 6.
        .{ "Num.I64.times(x3, 1)", "x3" },
    };
    const base = try sig_mod.Vars.base(a, S2);
    var candidates: [texts.len]explore.Candidate = undefined;
    var claim_of: [texts.len]?prove.Prover.Claim = undefined;
    for (&candidates, &claim_of, texts) |*c, *claim, maybe| {
        const t = maybe orelse [2][]const u8{ "x2", "x2" };
        const l = try term.parse(a, t[0]);
        const r = try term.parse(a, t[1]);
        c.* = .{ .big = .{ .t = l, .size = generalize.size(l), .sort = sig_mod.sortOf(base, l) }, .small = .{ .t = r, .size = generalize.size(r), .sort = sig_mod.sortOf(base, r) } };
        claim.* = if (maybe == null) null else .{ .l = l, .r = r, .assume = (try claimOf(a, base, c.*)).assume, .widths = .i64_only };
    }

    var expected: ?[]const u8 = null;
    for ([_]usize{ 0, 1, 2, 3, 16 }) |depth| {
        var scratch_state = std.heap.ArenaAllocator.init(testing.allocator);
        defer scratch_state.deinit();
        const engine = try prove.testEngine(2, 2048);
        defer engine.destroy();
        var p = prove.Prover.init(scratch_state.allocator(), testing.allocator, engine);
        defer p.deinit();
        if (p.z3_missing != null) return error.SkipZigTest;
        p.gen_ahead = depth;
        var res: Result = .{ .vars = try sig_mod.Vars.base(a, S2), .pairs = &.{}, .explored = undefined };
        const base_count = res.vars.sorts.items.len;
        const st = try candidateLoop(a, &scratch_state, &p, &res, &candidates, &claim_of, base_count);
        const text = try loopText(a, res, &p);
        // Every task launched is reached by the loop, and used or let go.
        try testing.expectEqual(st.launched, st.used + st.not_proved + st.thrown);
        if (expected) |e| {
            try testing.expectEqualStrings(e, text);
            try testing.expect(st.used > 0);
            try testing.expectEqual(@as(usize, 2), st.not_proved);
            // With every candidate launched at once, the tasks of the three
            // instances run before their groups exist and are thrown away.
            if (depth == 16) try testing.expectEqual(@as(usize, 3), st.thrown);
            continue;
        }
        expected = text;
        try testing.expectEqual(GenAhead.Stats{}, st);
        try testing.expectEqual(@as(usize, 2), res.refuted);
        try testing.expectEqual(@as(usize, 1), res.explore_covered);
        try testing.expectEqual(@as(usize, 4), res.groups.items.len);
        try testing.expect(res.vars.sorts.items.len > base_count);
        try testing.expect(p.queries > 0);
    }
}
