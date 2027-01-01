//! Regression coverage for Monotype's site evidence memo on a specialization
//! lane.
//!
//! `g` lowers twice, at `U64` and at `Str`. Each body derives the evidence of
//! the same site `show(Wrap.W(5.U64))`: the site's substitution is ground and
//! `g` has no evidence, so the lane memoizes the derived vector. That vector
//! selects `Wrap.describe`, whose target substitution the deriving body
//! records in its own graph. The record seals with that body and commits only
//! when the coordinator accepts it.
//!
//! The controlled executor below holds `slow`'s body unfinished for as long
//! as any other task can run, so the coordinator cannot accept `g(U64)` when
//! `g(Str)` lowers after it on the same lane. A memo that hands `g(U64)`'s
//! recorded substitution to `g(Str)` then gives `g(Str)` a record that its
//! recording body sealed but did not commit.
const std = @import("std");
const harness = @import("lower_to_lir_harness.zig");

const app =
    \\Wrap(a) := [W(a)].{
    \\    describe : Wrap(a) -> Str
    \\    describe = |_| "w"
    \\}
    \\
    \\show : v -> r where [v.describe : v -> r]
    \\show = |v| v.describe()
    \\
    \\slow : U64 -> U64
    \\slow = |value| value + 100
    \\
    \\g : a -> Str
    \\g = |x| Str.concat(show(Wrap.W(5.U64)), [x].len().to_str())
    \\
    \\main! : List(Str) => Try({}, [Exit(I8), ..])
    \\main! = |args| {
    \\    runtime = slow(args.len())
    \\    echo!(g(runtime))
    \\    echo!(g("x"))
    \\    Ok({})
    \\}
;

/// Submission 0 is `main!`'s body; it requests `len`, then `slow`.
const held_submission: usize = 2;

// Runs callbacks only on receive, so the schedule is deterministic. Ordinary
// tasks run in submission order on lane zero; the held task runs on its own
// lane only once nothing else is pending.
const HoldingExecutor = struct {
    const executor_api = @import("base").post_check_task_executor;
    const Queued = struct { task: executor_api.Task, sequence: usize };
    pending: [4]?Queued = @splat(null),
    held: ?Queued = null,
    submitted: usize = 0,
    outstanding: usize = 0,
    open: bool = false,
    sessions_ended: usize = 0,
    /// Total submissions at the moment the held task had to be released.
    submitted_at_release: ?usize = null,
    lanes: [2]executor_api.LaneState = @splat(executor_api.LaneState.init(std.testing.allocator)),

    fn deinit(self: *@This()) void {
        for (&self.lanes) |*lane| lane.deinit();
    }

    fn execute(self: *@This(), task: executor_api.Task, lane: usize) executor_api.Completion {
        var scratch = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer scratch.deinit();
        return .{ .id = task.id, .worker_id = lane, .value = task.run(task.context, .{
            .id = lane,
            .allocator = std.testing.allocator,
            .scratch = scratch.allocator(),
            .lane_state = &self.lanes[lane],
        }) };
    }

    fn begin(context: *anyopaque) std.mem.Allocator.Error!*anyopaque {
        const self: *@This() = @ptrCast(@alignCast(context));
        std.debug.assert(!self.open and self.outstanding == 0);
        self.open = true;
        return context;
    }

    fn submit(context: *anyopaque, _: *anyopaque, task: executor_api.Task) std.mem.Allocator.Error!void {
        const self: *@This() = @ptrCast(@alignCast(context));
        std.debug.assert(self.open and self.outstanding < 4);
        if (self.sessions_ended == 0 and self.submitted == held_submission) {
            self.held = .{ .task = task, .sequence = self.submitted };
        } else {
            for (&self.pending) |*slot| if (slot.* == null) {
                slot.* = .{ .task = task, .sequence = self.submitted };
                break;
            };
        }
        self.submitted += 1;
        self.outstanding += 1;
    }

    fn receive(context: *anyopaque, _: *anyopaque) executor_api.Completion {
        const self: *@This() = @ptrCast(@alignCast(context));
        std.debug.assert(self.outstanding > 0);
        self.outstanding -= 1;
        var next: ?usize = null;
        for (self.pending, 0..) |slot, index| if (slot) |task| {
            if (next == null or task.sequence < self.pending[next.?].?.sequence) next = index;
        };
        if (next) |index| {
            const task = self.pending[index].?;
            self.pending[index] = null;
            return self.execute(task.task, 0);
        }
        const task = self.held.?;
        self.held = null;
        self.submitted_at_release = self.submitted;
        return self.execute(task.task, 1);
    }

    fn tryReceive(_: *anyopaque, _: *anyopaque) ?executor_api.Completion {
        return null;
    }

    fn end(context: *anyopaque, _: *anyopaque) void {
        const self: *@This() = @ptrCast(@alignCast(context));
        std.debug.assert(self.open and self.outstanding == 0);
        self.open = false;
        self.sessions_ended += 1;
    }

    fn executor(self: *@This()) executor_api.Executor {
        return .{
            .context = self,
            .worker_count = 4,
            .lane_count = 4,
            .beginFn = begin,
            .submitFn = submit,
            .receiveFn = receive,
            .tryReceiveFn = tryReceive,
            .endFn = end,
        };
    }
};

test "a lane's memoized site evidence does not carry a body's uncommitted target substitution to a later body" {
    var executor: HoldingExecutor = .{};
    defer executor.deinit();
    try harness.expectLowersToLirWithOptions(app, .{
        .specialization_workers = 4,
        .post_check_executor_override = executor.executor(),
        .replay_interface_summaries = false,
    });
    // The schedule this test depends on: `slow` stayed unfinished while the
    // other bodies lowered.
    try std.testing.expect(executor.submitted_at_release != null);
}
