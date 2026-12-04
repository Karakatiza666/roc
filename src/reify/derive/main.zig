//! `zig build reify-rules`: the offline rule-derivation tool
//! (`roc-reify-rule-derivation.md`). It prints its report to stdout, appends
//! step 3's counterexamples to `inputs.zon`, and runs at most one triage
//! command. It exits with status 1 when a row fails orientation or a group
//! is left, and 2 on a usage error or a signature it does not build yet.

const std = @import("std");
const derive = @import("reify_derive");

const reify = derive.reify;
const triage = derive.triage;
const loop = derive.loop;

/// Compiles the builder's knockout switch and rules-off mode into this program.
pub const reify_rule_hooks = true;

fn usage() noreturn {
    std.debug.print("usage: reify-rules [--sig <S1|S2|S3>] [--k <k>] [--iteration <n>] [--jobs <n>] [--z3-memory <MB>] [--profile] [--workers <n>] [--ahead <windows>] [--gen-ahead <n>] [--reserve <n>] [--rlimit <units>] [--worker-mem <MB>] [--tool-peak <MB>] [--answer-cache-mb <MB>] [--engine-log <path>] [--dev-kill-every <n>] [--recall-groups] [--admit <groups> | --ledger <groups> <criterion> | --file <groups> <algorithm> | --recall [<first>-<last>]] [--knockout <row>]\n", .{});
    std.process.exit(2);
}

/// What a run can fail with.
const Error = loop.Error || triage.FileError || derive.fingerprint.ParseError || std.Io.File.Writer.Error || derive.engine.Error;

/// Run the tool.
pub fn main(init: std.process.Init) Error!void {
    // The run's engine stops, and prints its summary, before the exit.
    const code = try run(init);
    if (code != 0) std.process.exit(code);
}

// The tool's run; the exit status it asks for.
fn run(init: std.process.Init) Error!u8 {
    const io = init.io;
    const args = try init.minimal.args.toSlice(init.arena.allocator());
    const options = derive.report.parseArgs(init.arena.allocator(), @ptrCast(args[1..])) catch usage();
    // With `--profile`, the run's arena and the process allocator count their bytes (`profile.zig`).
    if (options.profile) derive.profile.enable(io, init.gpa);
    const run_start = derive.profile.now();
    var profiled_arena: std.heap.ArenaAllocator = .init(derive.profile.wrap(.result, init.gpa));
    defer profiled_arena.deinit();
    const arena = if (options.profile) profiled_arena.allocator() else init.arena.allocator();
    const gpa = derive.profile.wrap(.gpa, init.gpa);
    const sig = derive.sig.find(options.signature) orelse usage();
    if (sig.unbuilt()) |what| {
        std.debug.print("reify-rules: signature {s} needs `{s}`, which the tool does not build yet\n", .{ sig.name, what });
        std.process.exit(2);
    }
    // The workers start now, while the tool is small, so their forks are cheap.
    const engine = derive.engine.Engine.create(init.gpa, io, options.engineOptions()) catch |err| switch (err) {
        error.BudgetTooSmall => std.process.exit(2),
        else => |e| return e,
    };
    defer engine.destroy();
    if (engine.z3_missing == null) {
        if (engine.fit == std.math.maxInt(u64)) {
            std.debug.print("reify-rules: {d} z3 workers (asked {d}, the scope has no memory limit)\n", .{ engine.workers.len, engine.options.workers });
        } else {
            std.debug.print("reify-rules: {d} z3 workers (asked {d}, the budget holds {d})\n", .{ engine.workers.len, engine.options.workers, engine.fit });
        }
    }
    derive.profile.phase_listener_ctx = engine;
    derive.profile.phase_listener = derive.engine.Engine.phaseChanged;
    derive.profile.live_z3_cpu = derive.engine.Engine.liveCpu;
    defer derive.profile.phase_listener = null;
    defer derive.profile.live_z3_cpu = null;

    const ledger = try triage.load(arena, io);
    const stored = try triage.loadInputs(arena, io);
    var base = try derive.sig.Vars.base(arena, sig);
    var extra: std.ArrayList([]const reify.eval.Value) = .empty;
    for (stored) |in| {
        if (!std.mem.eql(u8, in.signature, sig.name)) continue;
        const vals = try arena.alloc(reify.eval.Value, in.values.len);
        for (vals, in.values, base.sorts.items) |*v, t, s| v.* = try derive.fingerprint.parseValue(arena, s, t);
        try extra.append(arena, vals);
    }
    base.deinit(arena);

    var prover = derive.prove.Prover.init(arena, gpa, engine);
    defer prover.deinit();
    prover.jobs = options.jobs;
    prover.ahead = options.ahead;
    prover.gen_ahead = options.gen_ahead;

    var stdout_buffer: [4096]u8 = undefined;
    var stdout_state = std.Io.File.stdout().writer(io, &stdout_buffer);
    const stdout = &stdout_state.interface;
    if (options.command == .recall) {
        const r = options.command.recall;
        _ = try derive.recall.run(arena, gpa, stdout, sig, options.k, extra.items, r.first, r.last, &prover, options.recall_groups);
        try stdout.flush();
        derive.profile.summary(run_start);
        return 0;
    }

    var knocked: [reify.rules.count]bool = @splat(false);
    if (options.knockout) |row| knocked[row] = true;
    // A normal form that ends in a round that does not lower the measure
    // stops the run, and the report names its term (design 19, (c)).
    var broken: derive.sig.BrokenSlot = .{ .arena = arena };
    const res = loop.run(arena, gpa, &prover, sig, options.k, ledger, extra.items, &knocked, .all, &broken) catch |err| switch (err) {
        error.MeasureDidNotFall => {
            const b = broken.kept.?; // every normal form that gives error.MeasureDidNotFall records its term first
            try stdout.print("reify-rules: {s}: `{s}`\n", .{ derive.recall.brokenText(b), b.text });
            try stdout.flush();
            return 1;
        },
        else => |e| return e,
    };
    const rows = try derive.report.orientTable(arena);
    const clean = try derive.report.write(stdout, options, rows, &res);
    try stdout.print("\nz3: {d} queries, {d} undecided, {d} refuted at i64 by a narrow counterexample{s}{s}.\n", .{ prover.queries, prover.timeouts, prover.narrow_refuted, if (prover.z3_missing != null) "; " else "", prover.z3_missing orelse "" });

    if (res.counterexamples.items.len > 0) {
        var all: std.ArrayList(triage.Input) = .empty;
        try all.appendSlice(arena, stored);
        for (res.counterexamples.items) |vals| {
            const texts = try arena.alloc([]const u8, vals.len);
            for (texts, vals, 0..) |*t, v, i| {
                var w: std.Io.Writer.Allocating = .init(arena);
                try derive.fingerprint.writeValue(&w.writer, res.vars.of(@intCast(i)), v);
                t.* = w.written();
            }
            try all.append(arena, .{ .signature = sig.name, .values = texts });
        }
        try triage.saveInputs(arena, io, all.items);
        try stdout.print("{d} counterexamples appended to {s}.\n", .{ res.counterexamples.items.len, triage.inputs_path });
    }

    switch (options.command) {
        .none => {},
        .admit => |ids| {
            // Every group is checked before any is admitted, so a bad id writes nothing.
            for (ids) |id| _ = rowOf(&res, id);
            var next = ledger;
            for (ids) |id| next = try admit(arena, io, stdout, options, sig, next, &res, id);
        },
        .ledger => |c| try record(arena, io, stdout, sig, ledger, &res, c.groups, .rejected, c.criterion),
        .file => |c| try record(arena, io, stdout, sig, ledger, &res, c.groups, .open, c.algorithm),
        .recall => unreachable, // recall is handled and returned above
    }
    try stdout.flush();
    derive.profile.summary(run_start);
    return if (!clean and options.command == .none) 1 else 0;
}

fn groupOf(res: *const loop.Result, id: usize) *const loop.Group {
    if (id == 0 or id > res.groups.items.len) {
        std.debug.print("reify-rules: no group {d}; the report has {d}\n", .{ id, res.groups.items.len });
        std.process.exit(2);
    }
    return &res.groups.items[id - 1];
}

fn entryOf(arena: std.mem.Allocator, sig: derive.sig.Signature, vars: derive.sig.Vars, g: *const loop.Group, reason: []const u8) std.mem.Allocator.Error!reify.ledger.Entry {
    const w = g.witnesses.items[0];
    // An entry has no conditions, so a conditional equation is recorded as
    // its witness, which fixes the owner and the literals the conditions name.
    // An integer owner alone is stated by the entry's owner variable.
    // An integer owner alone is stated by the entry's owner variable; other
    // conditions are stored with the variables' sorts, and every run proves
    // the equation under them before it uses the entry.
    // An integer owner is stored only where a side names the owner
    // variable: a step matches it there, and elsewhere it holds of every
    // match.
    var general = true;
    for (g.eq.conds) |c| general = general and c == .int_owner;
    const s = try triage.sides(arena, g.eq.lhs, g.eq.rhs);
    var kept: std.ArrayList(derive.generalize.Cond) = .empty;
    const owner_named = std.mem.find(u8, s[0], "o0.") != null or std.mem.find(u8, s[1], "o0.") != null;
    for (g.eq.conds) |c| if (c != .int_owner or owner_named) try kept.append(arena, c);
    const conds = if (general) "" else try triage.writeConds(arena, kept.items, try triage.varOrder(arena, g.eq.lhs, g.eq.rhs), vars);
    return .{
        .source = if (g.source == .step1) "step1" else sig.name,
        .lhs = s[0],
        .rhs = s[1],
        .reason = reason,
        .witness_left = try triage.textOf(arena, w[0]),
        .witness_right = try triage.textOf(arena, w[1]),
        .conds = conds,
    };
}

fn record(arena: std.mem.Allocator, io: std.Io, out: *std.Io.Writer, sig: derive.sig.Signature, ledger: reify.ledger.Ledger, res: *const loop.Result, ids: []const usize, list: triage.List, reason: []const u8) Error!void {
    for (ids) |id| {
        const g = groupOf(res, id);
        // A condition goes into the ledger only on an equation step 3 proved under it.
        const proved = if (g.class) |c| c != .unproved else true;
        if (!proved and g.eq.conds.len > 0) {
            std.debug.print("reify-rules: group {d} is not proved, so its conditions are not stored (3.6)\n", .{id});
            std.process.exit(2);
        }
    }
    var next = ledger;
    for (ids) |id| {
        const entry = try entryOf(arena, sig, res.vars, groupOf(res, id), reason);
        next = try triage.withEntry(arena, next, list, entry);
        try out.print("group {d} recorded in the ledger's {s} list: `{s} = {s}`, {s}.\n", .{ id, @tagName(list), entry.lhs, entry.rhs, reason });
    }
    try triage.save(arena, io, next);
}

// The row group `id` proposes; a group without one is refused (3.6).
fn rowOf(res: *const loop.Result, id: usize) []const u8 {
    const g = groupOf(res, id);
    const row = blk: {
        const c = g.class orelse break :blk null;
        break :blk switch (c) {
            .f_rule => |f| f.row,
            .unoriented, .context, .out_of_scope, .unproved => null,
        };
    };
    return row orelse {
        std.debug.print("reify-rules: group {d} is not a first-order rule with a row; only such a group is admitted (3.6)\n", .{id});
        std.process.exit(2);
    };
}

/// Admit group `id` into the table and return the ledger after it.
fn admit(arena: std.mem.Allocator, io: std.Io, out: *std.Io.Writer, options: derive.report.Options, sig: derive.sig.Signature, ledger: reify.ledger.Ledger, res: *const loop.Result, id: usize) Error!reify.ledger.Ledger {
    const g = groupOf(res, id);
    const row = rowOf(res, id);
    // Numbered within the iteration: group ids shift after every admission.
    var admitted_here: usize = 0;
    for (ledger.admitted) |e| admitted_here += @intFromBool(e.iteration == options.iteration);
    const step = try std.fmt.allocPrint(arena, "T{d}.{d}", .{ options.iteration, admitted_here + 1 });
    const text = try std.mem.replaceOwned(u8, arena, row, "{step}", step);
    try triage.admitRow(arena, io, text);

    // A rejected entry whose witnesses the new row joins leaves the ledger now.
    const eqs = [_]triage.Equation{.{ .lhs = g.eq.lhs, .rhs = g.eq.rhs, .normalize = true, .conds = g.eq.conds }};
    const none: [reify.rules.count]bool = @splat(false);
    const Norm = struct {
        gpa: std.mem.Allocator,
        vars: derive.sig.Vars,
        broken: *derive.sig.BrokenSlot,
        fn run(ctx: *anyopaque, a: std.mem.Allocator, t: derive.term.Term) derive.sig.NormalError!?derive.term.Term {
            const self: *@This() = @ptrCast(@alignCast(ctx));
            return derive.sig.normalizeSorted(a, self.gpa, self.vars, t, &none, self.broken);
        }
    };
    var broken: derive.sig.BrokenSlot = .{ .arena = arena };
    var norm: Norm = .{ .gpa = arena, .vars = res.vars, .broken = &broken };
    var kept: std.ArrayList(reify.ledger.Entry) = .empty;
    for (ledger.rejected) |e| {
        const l = try derive.term.parse(arena, e.witness_left);
        const r = try derive.term.parse(arena, e.witness_right);
        const joinable = !std.mem.eql(u8, e.source, "step1") and sig.includes(derive.sig.find(e.source).?);
        if (joinable and try triage.equalModulo(arena, l, r, &eqs, .{ .ctx = &norm, .run = Norm.run }, 1)) {
            try out.print("rejected entry `{s} = {s}` removed: the new row joins its witnesses.\n", .{ e.lhs, e.rhs });
        } else try kept.append(arena, e);
    }
    var next = ledger;
    next.rejected = kept.items;
    var eq_text: std.Io.Writer.Allocating = .init(arena);
    try derive.report.writeEq(&eq_text.writer, g.eq);
    next.admitted = try std.mem.concat(arena, reify.ledger.Admitted, &.{ ledger.admitted, &.{.{ .step = step, .iteration = options.iteration, .equation = eq_text.written() }} });
    try triage.save(arena, io, next);
    try triage.addDerivedTest(arena, io, .{ .step = step, .signature = sig.name, .lhs = try triage.textOf(arena, g.witnesses.items[0][0]), .rhs = try triage.textOf(arena, g.witnesses.items[0][1]) });
    try out.print("group {d} admitted as row {s} of {s}, with its tests in {s}.\n", .{ id, step, triage.table_path, triage.derived_path });
    return next;
}
