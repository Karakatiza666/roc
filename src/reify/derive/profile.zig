//! `--profile`: the wall time, CPU time and memory of each phase of a run
//! (stage 0 of the Z3 engine design), as plain text lines on stderr that
//! start with `profile:`. The report on stdout does not change.
//!
//! | Measure | Source |
//! |---|---|
//! | wall time | `std.Io.Clock.awake` |
//! | CPU time of the tool and of its finished `z3` children | `getrusage` |
//! | RSS at the start and end of a phase, and its peak in the phase | `/proc/self/status` `VmRSS` and `VmHWM`; each phase starts with `5` written to `/proc/self/clear_refs`, which sets `VmHWM` to `VmRSS` |
//! | live bytes per structure or arena | a counting wrapper (`wrap`) around the process allocator, one counter per `Tag` |
//! | `z3` queries, spawn time, wait time | the queries the provers ask, the engine's worker spawns, and the provers' waits for answers |
//!
//! With the flag off, every function here returns at once and `wrap` gives
//! back the allocator it gets.

const std = @import("std");

const Allocator = std.mem.Allocator;
const Alignment = std.mem.Alignment;

/// The allocations the profile counts apart, by the structure or arena that holds them.
pub const Tag = enum {
    /// The run's result arena: the report's arena, or a recall row's arena.
    result,
    /// The arenas of step 1's tasks that keep the output of each pair until the merge.
    step1_out,
    /// The scratch arenas of step 1's tasks.
    step1_scratch,
    /// The scratch arena of the critical pair search and its normal forms.
    cp_scratch,
    /// The instances, normal forms and fingerprint scratch of the enumeration.
    enum_scratch,
    /// The scratch arena of the candidate loop: its search, proofs and generalization.
    loop_scratch,
    /// The arenas of the generalizations the candidate loop runs ahead (`loop.GenAhead`).
    gen_ahead,
    /// The answers of the prover that were sent ahead and are not read yet.
    answers,
    /// The scratch arena of the witness count of a recall row.
    witness_scratch,
    /// The normal forms a recall row's witness count keeps until it ends.
    witness_normals,
    /// Every other allocation with the process allocator.
    gpa,
};

const tag_count = @typeInfo(Tag).@"enum".field_names.len;

const Counter = struct {
    live: std.atomic.Value(usize) = .init(0),
    peak: std.atomic.Value(usize) = .init(0),
};

/// Whether `--profile` is on. It is set once, before the run starts.
pub var enabled = false;
var io: std.Io = undefined;
var base: Allocator = undefined;
var counters: [tag_count]Counter = @splat(.{});
var total: Counter = .{};
/// The live bytes of each tag when the sum of all tags was at its peak in the phase.
var at_peak: [tag_count]std.atomic.Value(usize) = @splat(.init(0));
var snapshot_lock: std.atomic.Value(bool) = .init(false);
var tags: [tag_count]Tag = blk: {
    var out: [tag_count]Tag = undefined;
    for (&out, 0..) |*t, i| t.* = @fromBackingInt(@intCast(i));
    break :blk out;
};

var z3_queries: std.atomic.Value(u64) = .init(0);
var z3_spawn_ns: std.atomic.Value(u64) = .init(0);
var z3_wait_ns: std.atomic.Value(u64) = .init(0);

/// The recall row the phases belong to, or null in a report.
var row: ?usize = null;
var phase_name: []const u8 = "setup";
/// The highest `VmHWM` of the phases of the current recall row.
var row_peak_kb: u64 = 0;
/// The highest `VmHWM` of every phase of the run.
var run_peak_kb: u64 = 0;
var clear_refs_failed = false;

/// Turn the profile on, with `gpa` as the allocator that every `wrap` counts.
pub fn enable(the_io: std.Io, gpa: Allocator) void {
    io = the_io;
    base = gpa;
    enabled = true;
    std.debug.print("profile: sizes Term={d} Entry={d} Candidate={d} Pair={d} Claim={d} Value={d}\n", .{
        @sizeOf(@import("term.zig").Term),
        @sizeOf(@import("enumerate.zig").Entry),
        @sizeOf(@import("explore.zig").Candidate),
        @sizeOf(@import("cp.zig").Pair),
        @sizeOf(?@import("prove.zig").Prover.Claim),
        @sizeOf(@import("reify").eval.Value),
    });
}

/// `a`, or with the profile on, the process allocator with its bytes counted under `tag`.
pub fn wrap(tag: Tag, a: Allocator) Allocator {
    if (!enabled) return a;
    return .{ .ptr = &tags[@backingInt(tag)], .vtable = &vtable };
}

const vtable: Allocator.VTable = .{ .alloc = alloc, .resize = resize, .remap = remap, .free = free };

fn tagOf(ctx: *anyopaque) Tag {
    const t: *Tag = @ptrCast(@alignCast(ctx));
    return t.*;
}

fn alloc(ctx: *anyopaque, len: usize, alignment: Alignment, ret_addr: usize) ?[*]u8 {
    const p = base.rawAlloc(len, alignment, ret_addr) orelse return null;
    add(tagOf(ctx), len);
    return p;
}

fn resize(ctx: *anyopaque, memory: []u8, alignment: Alignment, new_len: usize, ret_addr: usize) bool {
    if (!base.rawResize(memory, alignment, new_len, ret_addr)) return false;
    change(tagOf(ctx), memory.len, new_len);
    return true;
}

fn remap(ctx: *anyopaque, memory: []u8, alignment: Alignment, new_len: usize, ret_addr: usize) ?[*]u8 {
    const p = base.rawRemap(memory, alignment, new_len, ret_addr) orelse return null;
    change(tagOf(ctx), memory.len, new_len);
    return p;
}

fn free(ctx: *anyopaque, memory: []u8, alignment: Alignment, ret_addr: usize) void {
    base.rawFree(memory, alignment, ret_addr);
    sub(tagOf(ctx), memory.len);
}

fn change(tag: Tag, old: usize, new: usize) void {
    if (new > old) add(tag, new - old) else sub(tag, old - new);
}

fn add(tag: Tag, n: usize) void {
    const c = &counters[@backingInt(tag)];
    const live = c.live.fetchAdd(n, .monotonic) + n;
    _ = c.peak.fetchMax(live, .monotonic);
    const t = total.live.fetchAdd(n, .monotonic) + n;
    if (t > total.peak.fetchMax(t, .monotonic)) snapshot();
}

fn sub(tag: Tag, n: usize) void {
    _ = counters[@backingInt(tag)].live.fetchSub(n, .monotonic);
    _ = total.live.fetchSub(n, .monotonic);
}

// Copy the live bytes of each tag. A thread that finds another thread
// copying skips the copy, so with step 1's tasks the copy is close to the
// peak, not exact.
fn snapshot() void {
    if (snapshot_lock.swap(true, .acquire)) return;
    defer snapshot_lock.store(false, .release);
    for (&at_peak, &counters) |*a, *c| a.store(c.live.load(.monotonic), .monotonic);
}

/// The current time in nanoseconds, or 0 with the profile off.
pub fn now() u64 {
    if (!enabled) return 0;
    return @intCast(std.Io.Clock.awake.now(io).nanoseconds);
}

/// Count one query a prover asked (`prove.Prover.queries`).
pub fn z3Queried() void {
    if (!enabled) return;
    _ = z3_queries.fetchAdd(1, .monotonic);
}

/// Count one spawn of a `z3` worker that took `ns` nanoseconds.
pub fn z3Spawned(ns: u64) void {
    if (!enabled) return;
    _ = z3_spawn_ns.fetchAdd(ns, .monotonic);
}

/// Told of every phase and row change, with the profile on or off: the
/// engine's log and summary time the phases with it (`engine.zig`).
pub var phase_listener: ?*const fn (ctx: *anyopaque, row: ?usize, phase: []const u8) void = null;
/// The context that `phase_listener` gets.
pub var phase_listener_ctx: *anyopaque = undefined;

var listened_row: ?usize = null;

fn tell(phase: []const u8) void {
    if (phase_listener) |f| f(phase_listener_ctx, listened_row, phase);
}

/// Count the time from `start` to now that the tool waited for one `z3` answer.
pub fn z3Waited(start: u64) void {
    if (!enabled) return;
    _ = z3_wait_ns.fetchAdd(now() - start, .monotonic);
}

/// The time the provers waited for answers so far, in nanoseconds.
pub fn z3WaitNs() u64 {
    return z3_wait_ns.load(.monotonic);
}

/// The wall time and `z3` wait of one part of a phase, summed over its
/// `count` calls.
pub const Split = struct {
    count: usize = 0,
    wall_ns: u64 = 0,
    wait_ns: u64 = 0,

    /// The start of one call: its time and the wait so far.
    pub const Mark = struct { t: u64, wait: u64 };

    pub fn mark() Mark {
        return .{ .t = now(), .wait = z3WaitNs() };
    }

    /// Add the call that started at `m`.
    pub fn add(self: *Split, m: Mark) void {
        if (!enabled) return;
        self.count += 1;
        self.wall_ns += now() - m.t;
        self.wait_ns += z3WaitNs() - m.wait;
    }

    /// Print the sums as `split=<name>`.
    pub fn print(self: Split, name: []const u8) void {
        if (!enabled) return;
        var row_buf: [24]u8 = undefined;
        const row_text = if (row) |r| std.fmt.bufPrint(&row_buf, "{d}", .{r}) catch "?" else "-";
        std.debug.print("profile: row={s} phase={s} split={s} count={d} wall_ms={d} z3_wait_ms={d}\n", .{ row_text, phase_name, name, self.count, self.wall_ns / std.time.ns_per_ms, self.wait_ns / std.time.ns_per_ms });
    }
};

/// The parts of a generalization (`generalize.run`), for `--profile`.
pub const GeneralizeSplits = struct {
    /// The lifts of subterms to new variables.
    lift: Split = .{},
    /// The claim over every integer owner.
    owner: Split = .{},
    /// The tries to drop each condition.
    conds: Split = .{},
};

const Status = struct { rss_kb: u64 = 0, hwm_kb: u64 = 0 };

fn status() Status {
    var buf: [4096]u8 = undefined;
    const text = std.Io.Dir.cwd().readFile(io, "/proc/self/status", &buf) catch return .{};
    var out: Status = .{};
    var lines = std.mem.splitScalar(u8, text, '\n');
    while (lines.next()) |line| {
        const field: *u64 = if (std.mem.startsWith(u8, line, "VmRSS:")) &out.rss_kb else if (std.mem.startsWith(u8, line, "VmHWM:")) &out.hwm_kb else continue;
        var words = std.mem.tokenizeAny(u8, line[6..], " \t");
        field.* = std.fmt.parseInt(u64, words.next() orelse continue, 10) catch 0;
    }
    return out;
}

// Set `VmHWM` to the current RSS, so the next read gives the peak since now.
fn resetPeak() void {
    const f = std.Io.Dir.cwd().openFile(io, "/proc/self/clear_refs", .{ .mode = .write_only }) catch {
        clear_refs_failed = true;
        return;
    };
    defer f.close(io);
    f.writeStreamingAll(io, "5") catch {
        clear_refs_failed = true;
    };
}

const Cpu = struct { user_us: u64, sys_us: u64, child_user_us: u64, child_sys_us: u64 };

fn cpu() Cpu {
    const linux = std.os.linux;
    const us = struct {
        fn of(t: linux.timeval) u64 {
            return @as(u64, @intCast(t.sec)) * std.time.us_per_s + @as(u64, @intCast(t.usec));
        }
    };
    const self = std.posix.getrusage(linux.rusage.SELF);
    const children = std.posix.getrusage(linux.rusage.CHILDREN);
    // Long-lived workers count only once reaped; the live ones are added.
    const live: [2]u64 = if (live_z3_cpu) |f| f(phase_listener_ctx) else .{ 0, 0 };
    return .{ .user_us = us.of(self.utime), .sys_us = us.of(self.stime), .child_user_us = us.of(children.utime) + live[0], .child_sys_us = us.of(children.stime) + live[1] };
}

/// The user and system microseconds of the live `z3` workers (`engine.zig`).
pub var live_z3_cpu: ?*const fn (ctx: *anyopaque) [2]u64 = null;

fn mb(bytes: u64) f64 {
    return @as(f64, @floatFromInt(bytes)) / (1024.0 * 1024.0);
}

/// One phase of a run, from `begin` to `end`.
pub const Phase = struct {
    start_ns: u64 = 0,
    rss_start_kb: u64 = 0,
    cpu_start: Cpu = undefined,
    queries_start: u64 = 0,
    spawn_start: u64 = 0,
    wait_start: u64 = 0,
    live_start: [tag_count]usize = @splat(0),

    /// Print the phase's times and memory, and the live bytes of each tag.
    pub fn end(self: Phase) void {
        tell("between");
        if (!enabled) return;
        const s = status();
        const c = cpu();
        const ms = struct {
            fn of(ns: u64) u64 {
                return ns / std.time.ns_per_ms;
            }
        };
        row_peak_kb = @max(row_peak_kb, s.hwm_kb);
        run_peak_kb = @max(run_peak_kb, s.hwm_kb);
        var row_buf: [24]u8 = undefined;
        const row_text = if (row) |r| std.fmt.bufPrint(&row_buf, "{d}", .{r}) catch "?" else "-";
        std.debug.print("profile: row={s} phase={s} wall_ms={d} user_ms={d} sys_ms={d} z3_user_ms={d} z3_sys_ms={d} rss_start_mb={d:.1} rss_end_mb={d:.1} rss_peak_mb={d:.1} z3_queries={d} z3_spawn_ms={d} z3_wait_ms={d}\n", .{
            row_text,                                              phase_name,
            ms.of(now() - self.start_ns),                          (c.user_us - self.cpu_start.user_us) / 1000,
            (c.sys_us - self.cpu_start.sys_us) / 1000,             (c.child_user_us - self.cpu_start.child_user_us) / 1000,
            (c.child_sys_us - self.cpu_start.child_sys_us) / 1000, mb(self.rss_start_kb * 1024),
            mb(s.rss_kb * 1024),                                   mb(s.hwm_kb * 1024),
            z3_queries.load(.monotonic) - self.queries_start,      ms.of(z3_spawn_ns.load(.monotonic) - self.spawn_start),
            ms.of(z3_wait_ns.load(.monotonic) - self.wait_start),
        });
        for (&counters, &at_peak, self.live_start, 0..) |*cn, *a, start, i| {
            const peak = cn.peak.load(.monotonic);
            if (peak == 0) continue;
            std.debug.print("profile: row={s} phase={s} tag={s} live_start_mb={d:.1} live_end_mb={d:.1} peak_mb={d:.1} at_total_peak_mb={d:.1}\n", .{ row_text, phase_name, @tagName(@as(Tag, @fromBackingInt(@intCast(i)))), mb(start), mb(cn.live.load(.monotonic)), mb(peak), mb(a.load(.monotonic)) });
        }
        std.debug.print("profile: row={s} phase={s} total live_end_mb={d:.1} peak_mb={d:.1}\n", .{ row_text, phase_name, mb(total.live.load(.monotonic)), mb(total.peak.load(.monotonic)) });
        phase_name = "between";
    }
};

/// Start phase `name`: its peaks start from the current values.
pub fn begin(name: []const u8) Phase {
    tell(name);
    if (!enabled) return .{};
    phase_name = name;
    if (!clear_refs_failed) resetPeak();
    for (&counters, &at_peak) |*c, *a| {
        const live = c.live.load(.monotonic);
        c.peak.store(live, .monotonic);
        a.store(live, .monotonic);
    }
    total.peak.store(total.live.load(.monotonic), .monotonic);
    var p: Phase = .{
        .start_ns = now(),
        .rss_start_kb = status().rss_kb,
        .cpu_start = cpu(),
        .queries_start = z3_queries.load(.monotonic),
        .spawn_start = z3_spawn_ns.load(.monotonic),
        .wait_start = z3_wait_ns.load(.monotonic),
    };
    for (&p.live_start, &counters) |*l, *c| l.* = c.live.load(.monotonic);
    return p;
}

/// Print a structure of the current phase: `count` items in `bytes` bytes.
pub fn note(name: []const u8, count: usize, bytes: usize) void {
    if (!enabled) return;
    var row_buf: [24]u8 = undefined;
    const row_text = if (row) |r| std.fmt.bufPrint(&row_buf, "{d}", .{r}) catch "?" else "-";
    std.debug.print("profile: row={s} phase={s} note={s} count={d} mb={d:.1}\n", .{ row_text, phase_name, name, count, mb(bytes) });
}

/// A single-thread wrapper that counts the bytes asked of `child`, for
/// the share of one arena that each part of a loop asks for.
pub const Requested = struct {
    child: Allocator,
    bytes: usize = 0,

    /// The wrapper as an allocator.
    pub fn allocator(self: *Requested) Allocator {
        return .{ .ptr = self, .vtable = &requested_vtable };
    }
};

const requested_vtable: Allocator.VTable = .{ .alloc = reqAlloc, .resize = reqResize, .remap = reqRemap, .free = reqFree };

fn reqAlloc(ctx: *anyopaque, len: usize, alignment: Alignment, ret_addr: usize) ?[*]u8 {
    const self: *Requested = @ptrCast(@alignCast(ctx));
    const p = self.child.rawAlloc(len, alignment, ret_addr) orelse return null;
    self.bytes += len;
    return p;
}

fn reqResize(ctx: *anyopaque, memory: []u8, alignment: Alignment, new_len: usize, ret_addr: usize) bool {
    const self: *Requested = @ptrCast(@alignCast(ctx));
    if (!self.child.rawResize(memory, alignment, new_len, ret_addr)) return false;
    if (new_len > memory.len) self.bytes += new_len - memory.len;
    return true;
}

fn reqRemap(ctx: *anyopaque, memory: []u8, alignment: Alignment, new_len: usize, ret_addr: usize) ?[*]u8 {
    const self: *Requested = @ptrCast(@alignCast(ctx));
    const p = self.child.rawRemap(memory, alignment, new_len, ret_addr) orelse return null;
    if (new_len > memory.len) self.bytes += new_len - memory.len;
    return p;
}

fn reqFree(ctx: *anyopaque, memory: []u8, alignment: Alignment, ret_addr: usize) void {
    const self: *Requested = @ptrCast(@alignCast(ctx));
    self.child.rawFree(memory, alignment, ret_addr);
}

/// The bytes of the argument arrays of `t` and its subterms, counted as a tree.
pub fn termBytes(t: @import("term.zig").Term) usize {
    return switch (t) {
        .var_ => 0,
        .app => |x| blk: {
            var n = x.args.len * @sizeOf(@import("term.zig").Term);
            for (x.args) |a| n += termBytes(a);
            break :blk n;
        },
    };
}

/// One recall row, from `beginRow` to `endRow`.
pub const Row = struct {
    start_ns: u64 = 0,

    /// Print the row's wall time and the highest RSS peak of its phases.
    pub fn end(self: Row) void {
        listened_row = null;
        tell("between");
        if (!enabled) return;
        std.debug.print("profile: row={d} total wall_ms={d} rss_peak_mb={d:.1} z3_queries_so_far={d}\n", .{ row.?, (now() - self.start_ns) / std.time.ns_per_ms, mb(row_peak_kb * 1024), z3_queries.load(.monotonic) });
        row = null;
    }
};

/// Start recall row `index`.
pub fn beginRow(index: usize) Row {
    listened_row = index;
    tell("row");
    if (!enabled) return .{};
    row = index;
    row_peak_kb = 0;
    return .{ .start_ns = now() };
}

/// Print the run's totals.
pub fn summary(start_ns: u64) void {
    if (!enabled) return;
    const s = status();
    if (clear_refs_failed) std.debug.print("profile: writing /proc/self/clear_refs failed, so each rss_peak_mb is the peak since the process started\n", .{});
    std.debug.print("profile: run wall_ms={d} rss_end_mb={d:.1} rss_peak_mb={d:.1} z3_queries={d} z3_spawn_ms={d} z3_wait_ms={d}\n", .{
        (now() - start_ns) / std.time.ns_per_ms,
        mb(s.rss_kb * 1024),
        mb(@max(run_peak_kb, s.hwm_kb) * 1024),
        z3_queries.load(.monotonic),
        z3_spawn_ns.load(.monotonic) / std.time.ns_per_ms,
        z3_wait_ns.load(.monotonic) / std.time.ns_per_ms,
    });
}
