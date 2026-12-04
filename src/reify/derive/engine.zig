//! The `z3` engine of one process (design-v2 3 to 5, 7): `W` long-lived
//! `z3` workers, one query in flight each, with `(reset)` between queries.
//! Clients (`prove.Prover`) submit scripts and wait for answers; one
//! dispatcher thread polls every pipe and gives the next query to an idle
//! worker; one spawner thread starts the workers.
//!
//! | Part | Rule |
//! |---|---|
//! | queue | blocking before ahead, then the lowest ticket (lane, sequence) |
//! | in flight | equal scripts share one query; a second submit adds a reference |
//! | cache | every answer by script digest, shared by all clients; first in, first out above `cache_mb` |
//! | budget | `rlimit` units per query, no wall-clock limit, so an answer does not depend on load |
//! | memory | `-memory:<cap_mb>` per worker; an out-of-memory exit or a crash counts only as the first query of a fresh worker (F1) |
//! | kill | a kill by the governor, the kernel, the wall backstop or `kill_every` puts the query back in the queue; it is never an answer |
//! | reserve | an `ahead` query starts only while more than `reserve` workers are idle |
//! | governor | the frontier query (the blocking query with the lowest ticket) is always dispatched; another only while the scope has `cap_mb` of headroom and the system memory pressure is low |
//!
//! An answer is the text a worker writes between the start of a query and
//! its end marker. It depends only on the script, so the order in which
//! queries finish, `W`, kills and cache hits cannot reach a report.

const std = @import("std");
const profile = @import("profile.zig");

const linux = std.os.linux;
const Allocator = std.mem.Allocator;
const Sha256 = std.crypto.hash.sha2.Sha256;

/// The digest of a script: the key of the cache and of the queries in flight.
pub const Digest = [Sha256.digest_length]u8;

/// The digest of `text`.
pub fn digestOf(text: []const u8) Digest {
    var d: Digest = undefined;
    Sha256.hash(text, &d, .{});
    return d;
}

/// The `rlimit` units a query may use (design-v2 D3). The old tool's 10 s
/// wall-clock limit (`-t:10000`) let `z3` spend up to about 54M units on an
/// idle core (5.4M a second); at 42M one claim it decided on S2 recall
/// row 99 stays unknown, at 60M every claim it decided is decided.
pub const default_rlimit: u64 = 60_000_000;

/// The `z3` release the tool is pinned to (4).
pub const z3_version = "Z3 version 5.1.0";

/// The workers an `ahead` query leaves idle (`Options.reserve`). With 1,
/// the candidate loop of S2 recall row 60 at W = 6 waits less for its
/// generalizations, whose queries no window sends ahead; at W = 3 the row
/// is slower, as only 2 workers take the windows sent ahead.
pub const default_reserve: u32 = 1;

/// Whether a producer waits on a query now.
pub const Class = enum(u1) { blocking, ahead };

/// The parameters of an engine.
pub const Options = struct {
    /// Workers asked for; the budget of the scope can lower it (`create`).
    workers: usize = 2,
    /// The memory one `z3` worker may use, in megabytes (`-memory`).
    cap_mb: u32 = 2048,
    rlimit: u64 = default_rlimit,
    /// A worker above this resident size after an answer is replaced.
    worker_mem_mb: u32 = 256,
    /// The tool's own peak, which the worker count leaves room for.
    tool_peak_mb: u32 = 1024,
    margin_mb: u32 = 512,
    /// The size of the answer cache.
    cache_mb: u32 = 256,
    /// A query that runs longer than this is killed and queued again.
    backstop_s: u32 = 168,
    /// Workers an `ahead` query leaves idle, so that a query a producer
    /// waits on starts at once. With `workers` at most `reserve`, an
    /// `ahead` query starts only once a producer waits on it.
    reserve: u32 = default_reserve,
    /// Developer check of the kill rule: kill the worker of every `n`-th
    /// query sent, once its script is written; 0 is off.
    kill_every: u32 = 0,
    /// Where the engine log goes, or null for none.
    log_path: ?[]const u8 = null,
};

/// What the engine can fail with. A failure stops the run.
pub const Error = error{
    /// A worker answered another version than the one the tool is pinned to.
    Z3VersionChanged,
    /// A worker ended before it answered its version.
    Z3EndedAtStart,
    /// The scope's memory budget leaves room for fewer than 2 workers.
    BudgetTooSmall,
} || std.process.SpawnError || std.Io.ConcurrentError || std.Io.File.OpenError || std.Io.File.Writer.Error;

/// One query: a script, the clients that hold it, and its answer once done.
pub const Query = struct {
    digest: Digest,
    /// The script, owned by the engine until the query is done.
    script: []u8,
    class: Class,
    lane: u64,
    seq: u64,
    /// How many client references hold the query.
    refs: u32,
    state: State,
    /// The answer, owned by the engine, once `state` is `done`.
    answer: []u8 = &.{},
    /// The query ended a used worker by its memory cap or a crash, so it runs
    /// again as the first query of a fresh worker (F1).
    fresh_only: bool = false,

    pub const State = enum { queued, running, done };

    fn before(a: *const Query, b: *const Query) bool {
        if (a.class != b.class) return @backingInt(a.class) < @backingInt(b.class);
        if (a.lane != b.lane) return a.lane < b.lane;
        return a.seq < b.seq;
    }
};

const Worker = struct {
    state: State = .down,
    child: std.process.Child = undefined,
    pid: linux.pid_t = 0,
    in_fd: linux.fd_t = -1,
    out_fd: linux.fd_t = -1,
    /// Queries answered since the worker started; 0 means fresh.
    answered: u32 = 0,
    query: ?*Query = null,
    /// The text still to write, from `written` on.
    frame: std.ArrayList(u8) = .empty,
    written: usize = 0,
    marker: [32]u8 = undefined,
    marker_len: usize = 0,
    /// What the worker wrote since the exchange started.
    out: std.ArrayList(u8) = .empty,
    started_ns: u64 = 0,
    /// The `oom_score_adj` last written.
    adj: i32 = 0,
    /// `kill_every` picked the current query.
    dev_kill: bool = false,
    rss: u64 = 0,

    const State = enum { down, spawning, version, idle, busy };
};

const Counts = struct {
    submitted: u64 = 0,
    joined: u64 = 0,
    hits: u64 = 0,
    sent: u64 = 0,
    sat: u64 = 0,
    unsat: u64 = 0,
    unknown: u64 = 0,
    other: u64 = 0,
    m: u64 = 0,
    crash: u64 = 0,
    rerun: u64 = 0,
    killed: u64 = 0,
    killed_backstop: u64 = 0,
    killed_governor: u64 = 0,
    killed_dev: u64 = 0,
    killed_kernel: u64 = 0,
    recycled: u64 = 0,
    spawned: u64 = 0,
    spawn_ns: u64 = 0,
    canceled: u64 = 0,
    adj_refused: u64 = 0,
    gate_held_ticks: u64 = 0,
    busy_ns: u64 = 0,
    idle_work_ns: u64 = 0,
    idle_none_ns: u64 = 0,
    starting_ns: u64 = 0,
    worker_user_us: u64 = 0,
    worker_sys_us: u64 = 0,
    used_peak: u64 = 0,
    z3_rss_peak: u64 = 0,
};

/// Wall time of one phase of one row, for the summary.
const PhaseTime = struct { row: ?usize, name: []const u8, ns: u64 };

/// The engine of one process. It must not move after `create`.
pub const Engine = struct {
    gpa: Allocator,
    io: std.Io,
    options: Options,
    /// Why `z3` is unavailable, or null when the pinned release answered.
    z3_missing: ?[]const u8 = null,
    workers: []Worker = &.{},

    mutex: std.Io.Mutex = .init,
    /// Signaled when a query is done or the engine fails.
    done: std.Io.Condition = .init,
    /// Signaled when a worker needs a spawn or the engine stops.
    spawn_wanted: std.Io.Condition = .init,
    queue: std.ArrayList(*Query) = .empty,
    in_flight: std.AutoHashMapUnmanaged(Digest, *Query) = .empty,
    cache: std.AutoHashMapUnmanaged(Digest, []u8) = .empty,
    cache_order: std.Deque(Digest) = .empty,
    cache_bytes: usize = 0,
    spawn_requests: std.ArrayList(usize) = .empty,
    /// When the queue last went from empty to holding a query.
    work_since: u64 = 0,
    seq: u64 = 0,
    exchange: u64 = 0,
    fatal: ?Error = null,
    stopping: bool = false,
    event_fd: linux.fd_t = -1,
    dispatcher: ?std.Io.Future(void) = null,
    spawner: ?std.Io.Future(void) = null,

    /// The scope's memory budget in bytes, or null when the scope has none.
    budget: ?u64 = null,
    /// How many workers the budget holds (design section 4), or `maxInt(u64)` when the scope has no memory limit.
    fit: u64 = 0,
    cgroup_dir: ?[]const u8 = null,
    used: u64 = 0,
    psi_full_avg10: f64 = 0,
    counts: Counts = .{},
    log: ?std.Io.File = null,
    start_ns: u64 = 0,
    row: ?usize = null,
    phase: []const u8 = "setup",
    phase_start_ns: u64 = 0,
    phase_times: std.ArrayList(PhaseTime) = .empty,

    /// Start an engine: check the pinned `z3`, size `W` from the scope's
    /// budget (design-v2 4), and start the workers. With no `z3` of the
    /// pinned release, `z3_missing` says why and no worker starts.
    pub fn create(gpa: Allocator, io: std.Io, options: Options) Error!*Engine {
        const self = try gpa.create(Engine);
        errdefer gpa.destroy(self);
        self.* = .{ .gpa = gpa, .io = io, .options = options };
        self.start_ns = self.now();
        self.phase_start_ns = self.start_ns;
        const r = std.process.run(gpa, io, .{ .argv = &.{ "z3", "--version" } }) catch {
            self.z3_missing = "z3 is not on PATH";
            return self;
        };
        defer gpa.free(r.stdout);
        defer gpa.free(r.stderr);
        if (!std.mem.startsWith(u8, r.stdout, z3_version)) {
            self.z3_missing = "z3 is not the pinned release";
            std.debug.print("reify-rules: z3 answers `{s}`, the tool is pinned to `{s}`\n", .{ std.mem.trim(u8, r.stdout, "\n"), z3_version });
            return self;
        }
        try self.readBudget();
        const w = try self.workerCount();
        self.workers = try gpa.alloc(Worker, w);
        for (self.workers) |*x| x.* = .{};
        errdefer gpa.free(self.workers);
        const efd = linux.eventfd(0, linux.EFD.CLOEXEC | linux.EFD.NONBLOCK);
        if (linux.errno(efd) != .SUCCESS) return error.SystemResources;
        self.event_fd = @intCast(efd);
        if (options.log_path) |path| self.log = try std.Io.Dir.cwd().createFile(io, path, .{});
        self.logLine("start W={d} budget_mb={d} cap={d}M worker_mem={d}M tool_peak={d}M rlimit={d} reserve={d} names=first-occurrence\n", .{ w, (self.budget orelse 0) >> 20, options.cap_mb, options.worker_mem_mb, options.tool_peak_mb, options.rlimit, options.reserve });
        for (self.workers, 0..) |*x, i| {
            x.state = .spawning;
            try self.spawn_requests.append(gpa, i);
        }
        self.spawner = try io.concurrent(spawnLoop, .{self});
        self.dispatcher = try io.concurrent(dispatchLoop, .{self});
        return self;
    }

    /// Stop the workers and free the engine. Every client reference must be
    /// released first.
    pub fn destroy(self: *Engine) void {
        const gpa = self.gpa;
        if (self.dispatcher) |*d| {
            self.mutex.lockUncancelable(self.io);
            self.stopping = true;
            self.spawn_wanted.broadcast(self.io);
            self.mutex.unlock(self.io);
            self.wake();
            d.await(self.io);
            self.spawner.?.await(self.io);
        }
        if (self.workers.len > 0) self.summary();
        std.debug.assert(self.in_flight.count() == 0 or self.fatal != null); // clients release every query before the engine stops
        for (self.queue.items) |q| self.freeQuery(q);
        self.queue.deinit(gpa);
        self.in_flight.deinit(gpa);
        var it = self.cache.valueIterator();
        while (it.next()) |v| gpa.free(v.*);
        self.cache.deinit(gpa);
        self.cache_order.deinit(gpa);
        self.spawn_requests.deinit(gpa);
        for (self.workers) |*x| {
            x.frame.deinit(gpa);
            x.out.deinit(gpa);
        }
        gpa.free(self.workers);
        for (self.phase_times.items) |p| gpa.free(p.name);
        self.phase_times.deinit(gpa);
        if (self.cgroup_dir) |d| gpa.free(d);
        if (self.event_fd >= 0) _ = linux.close(self.event_fd);
        if (self.log) |f| f.close(self.io);
        gpa.destroy(self);
    }

    /// Submit `script` and return a reference to its query, which the caller
    /// releases with `release`. An equal script in flight is shared, and an
    /// answered one comes from the cache.
    pub fn submit(self: *Engine, script: []const u8, class: Class, lane: u64) Allocator.Error!*Query {
        const digest = digestOf(script);
        self.mutex.lockUncancelable(self.io);
        defer self.mutex.unlock(self.io);
        self.counts.submitted += 1;
        self.seq += 1;
        if (self.in_flight.get(digest)) |q| {
            self.counts.joined += 1;
            q.refs += 1;
            if (@backingInt(class) < @backingInt(q.class)) q.class = class;
            q.lane = @min(q.lane, lane);
            self.wake();
            return q;
        }
        const q = try self.gpa.create(Query);
        errdefer self.gpa.destroy(q);
        if (self.cache.get(digest)) |answer| {
            self.counts.hits += 1;
            q.* = .{ .digest = digest, .script = &.{}, .class = class, .lane = lane, .seq = self.seq, .refs = 1, .state = .done, .answer = try self.gpa.dupe(u8, answer) };
            return q;
        }
        q.* = .{ .digest = digest, .script = try self.gpa.dupe(u8, script), .class = class, .lane = lane, .seq = self.seq, .refs = 1, .state = .queued };
        errdefer self.gpa.free(q.script);
        try self.in_flight.put(self.gpa, digest, q);
        errdefer _ = self.in_flight.remove(digest);
        try self.enqueue(q);
        self.wake();
        return q;
    }

    /// Wait for the answer of `q`, which a producer needs now: an `ahead`
    /// query becomes `blocking`. The answer lives until `release`.
    pub fn wait(self: *Engine, q: *Query) Error![]const u8 {
        self.mutex.lockUncancelable(self.io);
        defer self.mutex.unlock(self.io);
        if (q.state != .done and q.class == .ahead) {
            q.class = .blocking;
            self.wake();
        }
        while (q.state != .done) {
            if (self.fatal) |e| return e;
            self.done.waitUncancelable(self.io, &self.mutex);
        }
        return q.answer;
    }

    /// Drop one reference to `q`. A queued query that no client holds
    /// leaves the queue; a running one finishes into the cache.
    pub fn release(self: *Engine, q: *Query) void {
        self.mutex.lockUncancelable(self.io);
        defer self.mutex.unlock(self.io);
        std.debug.assert(q.refs > 0); // every reference is released once
        q.refs -= 1;
        if (q.refs > 0) return;
        switch (q.state) {
            .done => self.freeQuery(q),
            .queued => {
                self.counts.canceled += 1;
                self.unqueue(q);
                _ = self.in_flight.remove(q.digest);
                self.freeQuery(q);
            },
            .running => {},
        }
    }

    /// Record that the producers entered `phase` of recall row `row`.
    pub fn enterPhase(self: *Engine, row: ?usize, phase: []const u8) void {
        if (self.workers.len == 0) return;
        self.mutex.lockUncancelable(self.io);
        defer self.mutex.unlock(self.io);
        const t = self.now();
        self.addPhaseTime(t);
        self.row = row;
        self.phase = phase;
        self.phase_start_ns = t;
    }

    fn addPhaseTime(self: *Engine, t: u64) void {
        const ns = t - self.phase_start_ns;
        for (self.phase_times.items) |*p| if (p.row == self.row and std.mem.eql(u8, p.name, self.phase)) {
            p.ns += ns;
            return;
        };
        const name = self.gpa.dupe(u8, self.phase) catch return;
        self.phase_times.append(self.gpa, .{ .row = self.row, .name = name, .ns = ns }) catch self.gpa.free(name);
    }

    fn freeQuery(self: *Engine, q: *Query) void {
        self.gpa.free(q.script);
        self.gpa.free(q.answer);
        self.gpa.destroy(q);
    }

    fn unqueue(self: *Engine, q: *Query) void {
        const i = std.mem.findScalar(*Query, self.queue.items, q).?; // a queued query is in the queue
        _ = self.queue.orderedRemove(i);
    }

    fn now(self: *Engine) u64 {
        return @intCast(std.Io.Clock.awake.now(self.io).nanoseconds);
    }

    fn wake(self: *Engine) void {
        if (self.event_fd < 0) return;
        const one: u64 = 1;
        _ = linux.write(self.event_fd, std.mem.asBytes(&one), 8);
    }

    fn logLine(self: *Engine, comptime fmt: []const u8, args: anytype) void {
        const f = self.log orelse return;
        var buf: [1024]u8 = undefined;
        const text = std.fmt.bufPrint(&buf, fmt, args) catch return;
        f.writeStreamingAll(self.io, text) catch {};
    }

    // The scope's memory limit, from the cgroup of this process.
    fn readBudget(self: *Engine) Error!void {
        var buf: [4096]u8 = undefined;
        const text = std.Io.Dir.cwd().readFile(self.io, "/proc/self/cgroup", &buf) catch return;
        const line = std.mem.trim(u8, text, "\n");
        const path = line[(std.mem.findScalar(u8, line, ':') orelse return) + 1 ..];
        const rel = path[(std.mem.findScalar(u8, path, ':') orelse return) + 1 ..];
        self.cgroup_dir = try std.fmt.allocPrint(self.gpa, "/sys/fs/cgroup{s}", .{rel});
        var max_buf: [64]u8 = undefined;
        const max_path = try std.fmt.allocPrint(self.gpa, "{s}/memory.max", .{self.cgroup_dir.?});
        defer self.gpa.free(max_path);
        const max = std.Io.Dir.cwd().readFile(self.io, max_path, &max_buf) catch return;
        self.budget = std.fmt.parseInt(u64, std.mem.trim(u8, max, "\n"), 10) catch null;
    }

    // W of design-v2 4: the workers asked for, at most what the budget holds
    // with one `cap_mb` slot reserved for the frontier query.
    fn workerCount(self: *Engine) Error!usize {
        const o = self.options;
        const mb: u64 = 1 << 20;
        const fixed = (@as(u64, o.tool_peak_mb) + o.cap_mb + o.margin_mb) * mb;
        const fit: u64 = if (self.budget) |b| (if (b > fixed) 1 + (b - fixed) / (@as(u64, o.worker_mem_mb) * mb) else 0) else std.math.maxInt(u64);
        const w: usize = @intCast(@min(o.workers, fit));
        if (w < 2) {
            std.debug.print("reify-rules: the scope's memory ({d} MB) holds {d} z3 workers, and the engine needs 2: give the scope {d} MB or more\n", .{ (self.budget orelse 0) / mb, w, fixed / mb + o.worker_mem_mb });
            return error.BudgetTooSmall;
        }
        self.fit = fit;
        return w;
    }

    fn fail(self: *Engine, e: Error) void {
        if (self.fatal == null) self.fatal = e;
        self.done.broadcast(self.io);
    }

    // Start the workers the dispatcher asks for, one at a time, off the
    // dispatcher thread: a spawn forks the tool, which can take a while.
    fn spawnLoop(self: *Engine) void {
        const io = self.io;
        var cap_buf: [32]u8 = undefined;
        const memory = std.fmt.bufPrint(&cap_buf, "-memory:{d}", .{self.options.cap_mb}) catch unreachable; // 32 bytes hold any u32
        self.mutex.lockUncancelable(io);
        while (true) {
            while (self.spawn_requests.items.len == 0 and !self.stopping) self.spawn_wanted.waitUncancelable(io, &self.mutex);
            if (self.stopping) break;
            const i = self.spawn_requests.orderedRemove(0);
            self.mutex.unlock(io);
            const t0 = self.now();
            const child = std.process.spawn(io, .{ .argv = &.{ "z3", "-in", memory }, .stdin = .pipe, .stdout = .pipe, .stderr = .ignore, .request_resource_usage_statistics = true });
            const t1 = self.now();
            self.mutex.lockUncancelable(io);
            self.counts.spawn_ns += t1 - t0;
            profile.z3Spawned(t1 - t0);
            var c = child catch |e| {
                self.fail(e);
                break;
            };
            if (self.stopping) {
                c.kill(io);
                break;
            }
            const w = &self.workers[i];
            w.* = .{ .frame = w.frame, .out = w.out, .child = c, .pid = c.id.?, .in_fd = c.stdin.?.handle, .out_fd = c.stdout.?.handle, .state = .version };
            self.counts.spawned += 1;
            setNonblocking(w.in_fd);
            setNonblocking(w.out_fd);
            self.setAdj(w, 1000);
            w.frame.clearRetainingCapacity();
            w.out.clearRetainingCapacity();
            w.written = 0;
            self.exchange += 1;
            w.frame.print(self.gpa, "(get-info :version)\n(echo \"@@{d}\")\n", .{self.exchange}) catch {
                self.fail(error.SystemResources);
                break;
            };
            const marker = std.fmt.bufPrint(&w.marker, "@@{d}\n", .{self.exchange}) catch unreachable; // 32 bytes hold the marker of any u64
            w.marker_len = marker.len;
            self.wake();
        }
        self.mutex.unlock(io);
    }

    // Write the worker's `oom_score_adj`. A worker that is ending refuses
    // the write (EACCES while it exits) before its stdout reports the end,
    // so a refused write is counted, not fatal: the value only orders the
    // kernel's choice of what to kill, and no answer depends on it.
    fn setAdj(self: *Engine, w: *Worker, adj: i32) void {
        if (w.adj == adj) return;
        var path_buf: [64]u8 = undefined;
        const path = std.fmt.bufPrint(&path_buf, "/proc/{d}/oom_score_adj", .{w.pid}) catch unreachable; // 64 bytes hold the path of any pid
        var text_buf: [16]u8 = undefined;
        const text = std.fmt.bufPrint(&text_buf, "{d}\n", .{adj}) catch unreachable; // 16 bytes hold any i32
        const f = std.Io.Dir.cwd().openFile(self.io, path, .{ .mode = .write_only }) catch {
            self.counts.adj_refused += 1;
            return;
        };
        defer f.close(self.io);
        f.writeStreamingAll(self.io, text) catch {
            self.counts.adj_refused += 1;
            return;
        };
        w.adj = adj;
    }

    fn dispatchLoop(self: *Engine) void {
        const io = self.io;
        const tick_ns: u64 = 250 * std.time.ns_per_ms;
        var fds: std.ArrayList(linux.pollfd) = .empty;
        defer fds.deinit(self.gpa);
        var owners: std.ArrayList(usize) = .empty;
        defer owners.deinit(self.gpa);
        var next_tick = self.now() + tick_ns;
        var ticks: u64 = 0;
        var last = self.now();
        self.mutex.lockUncancelable(io);
        while (true) {
            const t = self.now();
            self.account(t, t - last);
            last = t;
            if (self.stopping) break;
            if (t >= next_tick) {
                ticks += 1;
                next_tick = t + tick_ns;
                self.tick(ticks);
            }
            self.dispatch();
            fds.clearRetainingCapacity();
            owners.clearRetainingCapacity();
            fds.append(self.gpa, .{ .fd = self.event_fd, .events = linux.POLL.IN, .revents = 0 }) catch {
                self.fail(error.SystemResources);
                break;
            };
            owners.append(self.gpa, std.math.maxInt(usize)) catch break;
            for (self.workers, 0..) |*w, i| switch (w.state) {
                .down, .spawning => {},
                .version, .idle, .busy => {
                    var events: i16 = linux.POLL.IN;
                    if (w.written < w.frame.items.len) events |= linux.POLL.OUT;
                    // Writes and reads share the poll, so a worker that answers
                    // while it reads a long script never blocks the dispatcher.
                    fds.append(self.gpa, .{ .fd = w.out_fd, .events = linux.POLL.IN, .revents = 0 }) catch break;
                    owners.append(self.gpa, i) catch break;
                    if (events & linux.POLL.OUT != 0) {
                        fds.append(self.gpa, .{ .fd = w.in_fd, .events = linux.POLL.OUT, .revents = 0 }) catch break;
                        owners.append(self.gpa, i) catch break;
                    }
                },
            };
            const wait_ms: i32 = @intCast(@max(1, (next_tick -| self.now()) / std.time.ns_per_ms));
            self.mutex.unlock(io);
            _ = linux.poll(fds.items.ptr, @intCast(fds.items.len), wait_ms);
            self.mutex.lockUncancelable(io);
            for (fds.items, owners.items) |p, i| {
                if (p.revents == 0) continue;
                if (i == std.math.maxInt(usize)) {
                    var n: u64 = 0;
                    _ = linux.read(self.event_fd, std.mem.asBytes(&n), 8);
                    continue;
                }
                const w = &self.workers[i];
                if (w.state == .down or w.state == .spawning) continue; // a kill earlier in this pass ended it
                if (p.fd == w.in_fd) self.writeSome(w) else if (p.fd == w.out_fd) self.readSome(w);
            }
        }
        // Stop: every worker ends.
        for (self.workers) |*w| switch (w.state) {
            .down, .spawning => {},
            .version, .idle, .busy => self.kill(w, .stop),
        };
        self.addPhaseTime(self.now());
        self.mutex.unlock(io);
    }

    // Time each worker spent busy, idle with work queued, idle with none, or starting.
    // Idle time counts as idle with work only from the moment the queue got
    // its first query, not for the whole poll in which it arrived.
    fn account(self: *Engine, t: u64, dt: u64) void {
        const work_dt = if (self.queue.items.len > 0) @min(dt, t - self.work_since) else 0;
        for (self.workers) |w| switch (w.state) {
            .busy => self.counts.busy_ns += dt,
            .idle => {
                self.counts.idle_work_ns += work_dt;
                self.counts.idle_none_ns += dt - work_dt;
            },
            .down, .spawning, .version => self.counts.starting_ns += dt,
        };
    }

    fn enqueue(self: *Engine, q: *Query) Allocator.Error!void {
        if (self.queue.items.len == 0) self.work_since = self.now();
        try self.queue.append(self.gpa, q);
    }

    // The blocking query with the lowest ticket, queued or running.
    fn frontier(self: *Engine) ?*Query {
        var best: ?*Query = null;
        for (self.queue.items) |q| if (q.class == .blocking and (best == null or q.before(best.?))) {
            best = q;
        };
        for (self.workers) |w| if (w.state == .busy) {
            const q = w.query.?;
            if (q.class == .blocking and (best == null or q.before(best.?))) best = q;
        };
        return best;
    }

    fn headroom(self: *const Engine) u64 {
        const b = self.budget orelse return std.math.maxInt(u64);
        return b -| self.used;
    }

    fn dispatch(self: *Engine) void {
        if (self.fatal != null) return;
        const front = self.frontier();
        const cap = @as(u64, self.options.cap_mb) << 20;
        const gate_open = self.headroom() >= cap and self.psi_full_avg10 < 5.0;
        var held = false;
        var idle: usize = 0;
        for (self.workers) |w| idle += @intFromBool(w.state == .idle);
        for (self.workers) |*w| {
            if (w.state != .idle) continue;
            const q = self.pick(w.answered == 0) orelse continue;
            if (q != front and !gate_open) {
                held = true;
                continue;
            }
            if (!self.mayStart(q, idle)) continue;
            self.start(w, q);
            idle -= 1;
        }
        if (held) self.counts.gate_held_ticks += 1;
        // The kernel kills a worker of a non-frontier query first.
        for (self.workers) |*w| if (w.state == .busy) {
            self.setAdj(w, if (w.query.? == front) 500 else 1000);
        };
    }

    // Whether `q` may start while `idle` workers are idle: the reserve
    // stays idle for the queries producers wait on.
    fn mayStart(self: *const Engine, q: *const Query, idle: usize) bool {
        return q.class == .blocking or idle > self.options.reserve;
    }

    // The next queued query a worker takes: a fresh worker takes a query
    // that must run on a fresh worker first.
    fn pick(self: *Engine, fresh: bool) ?*Query {
        var best: ?*Query = null;
        if (fresh) {
            for (self.queue.items) |q| if (q.fresh_only and (best == null or q.before(best.?))) {
                best = q;
            };
            if (best != null) return best;
        }
        for (self.queue.items) |q| if (!q.fresh_only and (best == null or q.before(best.?))) {
            best = q;
        };
        return best;
    }

    fn start(self: *Engine, w: *Worker, q: *Query) void {
        self.unqueue(q);
        q.state = .running;
        w.query = q;
        w.state = .busy;
        w.started_ns = self.now();
        w.frame.clearRetainingCapacity();
        w.out.clearRetainingCapacity();
        w.written = 0;
        self.exchange += 1;
        self.counts.sent += 1;
        w.dev_kill = self.options.kill_every > 0 and self.counts.sent % self.options.kill_every == 0;
        w.frame.print(self.gpa, "(reset)\n(set-option :rlimit {d})\n{s}(echo \"@@{d}\")\n", .{ self.options.rlimit, q.script, self.exchange }) catch return self.fail(error.SystemResources);
        const marker = std.fmt.bufPrint(&w.marker, "@@{d}\n", .{self.exchange}) catch unreachable; // 32 bytes hold the marker of any u64
        w.marker_len = marker.len;
        self.writeSome(w);
    }

    fn writeSome(self: *Engine, w: *Worker) void {
        while (w.written < w.frame.items.len) {
            const rest = w.frame.items[w.written..];
            const rc = linux.write(w.in_fd, rest.ptr, rest.len);
            const errno = linux.errno(rc);
            if (errno == .SUCCESS) {
                w.written += rc;
            } else if (errno == .INTR) {
                continue;
            } else if (errno == .AGAIN) {
                return;
            } else if (errno == .PIPE) {
                // The worker ended; its stdout reports the end.
                w.written = w.frame.items.len;
                return;
            } else return self.fail(error.Unexpected);
        }
        if (w.dev_kill and w.state == .busy) {
            w.dev_kill = false;
            self.kill(w, .dev);
        }
    }

    fn readSome(self: *Engine, w: *Worker) void {
        var buf: [65536]u8 = undefined;
        var eof = false;
        while (true) {
            const rc = linux.read(w.out_fd, &buf, buf.len);
            const errno = linux.errno(rc);
            if (errno == .SUCCESS) {
                if (rc == 0) {
                    eof = true;
                    break;
                }
                w.out.appendSlice(self.gpa, buf[0..rc]) catch return self.fail(error.SystemResources);
            } else if (errno == .INTR) {
                continue;
            } else if (errno == .AGAIN) {
                break;
            } else return self.fail(error.Unexpected);
        }
        if (markerAt(w)) |at| self.answered(w, at);
        // A recycle may have ended the worker already.
        if (eof and (w.state == .version or w.state == .idle or w.state == .busy)) self.ended(w);
    }

    // Where the end marker of the current exchange starts in what the worker wrote.
    fn markerAt(w: *Worker) ?usize {
        const marker = w.marker[0..w.marker_len];
        var from: usize = 0;
        while (std.mem.findPos(u8, w.out.items, from, marker)) |i| {
            if (i == 0 or w.out.items[i - 1] == '\n') return i;
            from = i + 1;
        }
        return null;
    }

    fn answered(self: *Engine, w: *Worker, at: usize) void {
        const text = w.out.items[0..at];
        switch (w.state) {
            .version => {
                const want = z3_version["Z3 version ".len..];
                var quoted_buf: [32]u8 = undefined;
                const quoted = std.fmt.bufPrint(&quoted_buf, "\"{s}\"", .{want}) catch unreachable; // the pinned version is short
                if (std.mem.find(u8, text, quoted) == null) return self.fail(error.Z3VersionChanged);
                w.state = .idle;
                w.out.clearRetainingCapacity();
            },
            .busy => {
                const q = w.query.?;
                w.query = null;
                w.answered += 1;
                w.state = .idle;
                self.countAnswer(text);
                self.complete(q, text);
                w.out.clearRetainingCapacity();
                if (self.readRss(w) > @as(u64, self.options.worker_mem_mb) << 20) {
                    self.counts.recycled += 1;
                    self.kill(w, .recycle);
                }
            },
            .down, .spawning, .idle => unreachable, // only a worker in an exchange gets a marker
        }
    }

    fn countAnswer(self: *Engine, text: []const u8) void {
        const first = std.mem.trim(u8, text[0 .. std.mem.findScalar(u8, text, '\n') orelse text.len], " \r");
        if (std.mem.eql(u8, first, "sat")) self.counts.sat += 1 else if (std.mem.eql(u8, first, "unsat")) self.counts.unsat += 1 else if (std.mem.eql(u8, first, "unknown")) self.counts.unknown += 1 else self.counts.other += 1;
    }

    fn complete(self: *Engine, q: *Query, text: []const u8) void {
        _ = self.in_flight.remove(q.digest);
        self.gpa.free(q.script);
        q.script = &.{};
        q.answer = self.gpa.dupe(u8, text) catch return self.fail(error.SystemResources);
        q.state = .done;
        self.remember(q.digest, text);
        if (q.refs == 0) self.freeQuery(q);
        self.done.broadcast(self.io);
    }

    // Keep an answer in the cache, first in first out above `cache_mb`.
    fn remember(self: *Engine, digest: Digest, text: []const u8) void {
        const limit = @as(usize, self.options.cache_mb) << 20;
        if (text.len > limit or self.cache.contains(digest)) return;
        while (self.cache_bytes + text.len > limit) {
            const old = self.cache_order.popFront().?; // the cache holds bytes, so it holds an entry
            const kv = self.cache.fetchRemove(old).?; // every digest in the order is in the cache
            self.cache_bytes -= kv.value.len;
            self.gpa.free(kv.value);
        }
        const copy = self.gpa.dupe(u8, text) catch return;
        self.cache.put(self.gpa, digest, copy) catch return self.gpa.free(copy);
        self.cache_order.pushBack(self.gpa, digest) catch {
            _ = self.cache.remove(digest);
            self.gpa.free(copy);
            return;
        };
        self.cache_bytes += text.len;
    }

    fn requeue(self: *Engine, q: *Query) void {
        if (q.refs == 0) {
            _ = self.in_flight.remove(q.digest);
            self.freeQuery(q);
            return;
        }
        q.state = .queued;
        self.enqueue(q) catch self.fail(error.SystemResources);
    }

    const Why = enum { stop, recycle, governor, backstop, dev };

    // SIGKILL a worker, reap it, put its query back in the queue and ask for
    // a new worker. A kill is never an answer (design-v2 5.3).
    fn kill(self: *Engine, w: *Worker, why: Why) void {
        self.addCpu(w);
        w.child.kill(self.io);
        switch (why) {
            .stop, .recycle => {},
            .governor => self.counts.killed_governor += 1,
            .backstop => self.counts.killed_backstop += 1,
            .dev => self.counts.killed_dev += 1,
        }
        if (why != .stop and why != .recycle) self.counts.killed += 1;
        if (w.query) |q| self.requeue(q);
        w.query = null;
        self.respawn(w, why != .stop);
    }

    fn respawn(self: *Engine, w: *Worker, again: bool) void {
        w.state = .down;
        w.in_fd = -1;
        w.out_fd = -1;
        w.adj = 0;
        if (!again or self.stopping) return;
        w.state = .spawning;
        const i = (@intFromPtr(w) - @intFromPtr(self.workers.ptr)) / @sizeOf(Worker);
        self.spawn_requests.append(self.gpa, i) catch return self.fail(error.SystemResources);
        self.spawn_wanted.signal(self.io);
    }

    // The worker's stdout closed: it ended on its own, or the kernel killed it.
    fn ended(self: *Engine, w: *Worker) void {
        const term = w.child.wait(self.io) catch std.process.Child.Term{ .unknown = 0 };
        if (w.child.resource_usage_statistics.rusage) |ru| {
            self.counts.worker_user_us += usOf(ru.utime);
            self.counts.worker_sys_us += usOf(ru.stime);
        }
        if (w.state == .version) {
            self.respawn(w, false);
            return self.fail(error.Z3EndedAtStart);
        }
        if (w.query) |q| {
            w.query = null;
            const by_kill = switch (term) {
                .signal => |s| s == .KILL,
                .exited, .stopped, .unknown => false,
            };
            if (by_kill) {
                // The kernel's OOM killer, or another process: not an answer.
                self.counts.killed += 1;
                self.counts.killed_kernel += 1;
                self.requeue(q);
            } else if (w.answered == 0) {
                // The memory cap (exit 101) or a crash in a fresh worker is the answer.
                switch (term) {
                    .exited => |c| if (c == 101) {
                        self.counts.m += 1;
                    } else {
                        self.counts.crash += 1;
                    },
                    .signal, .stopped, .unknown => self.counts.crash += 1,
                }
                self.complete(q, w.out.items);
            } else {
                // A used worker may carry state from earlier queries (C4):
                // the query runs again as the first query of a fresh worker.
                self.counts.rerun += 1;
                q.fresh_only = true;
                self.requeue(q);
            }
        }
        w.out.clearRetainingCapacity();
        self.respawn(w, true);
    }

    fn readRss(self: *Engine, w: *Worker) u64 {
        var path_buf: [64]u8 = undefined;
        const path = std.fmt.bufPrint(&path_buf, "/proc/{d}/statm", .{w.pid}) catch unreachable; // 64 bytes hold the path of any pid
        var buf: [256]u8 = undefined;
        const text = std.Io.Dir.cwd().readFile(self.io, path, &buf) catch return 0;
        var it = std.mem.tokenizeScalar(u8, text, ' ');
        _ = it.next();
        const pages = std.fmt.parseInt(u64, it.next() orelse return 0, 10) catch return 0;
        w.rss = pages * std.heap.pageSize();
        self.counts.z3_rss_peak = @max(self.counts.z3_rss_peak, w.rss);
        return w.rss;
    }

    // The CPU time of a worker about to be killed, from `/proc/<pid>/stat`.
    fn addCpu(self: *Engine, w: *Worker) void {
        const c = self.cpuOf(w);
        self.counts.worker_user_us += c[0];
        self.counts.worker_sys_us += c[1];
    }

    /// The user and system microseconds of the live workers, for `profile`.
    pub fn liveCpu(ctx: *anyopaque) [2]u64 {
        const self: *Engine = @ptrCast(@alignCast(ctx));
        self.mutex.lockUncancelable(self.io);
        defer self.mutex.unlock(self.io);
        var out: [2]u64 = .{ 0, 0 };
        for (self.workers) |*w| switch (w.state) {
            .version, .idle, .busy => {
                const c = self.cpuOf(w);
                out[0] += c[0];
                out[1] += c[1];
            },
            .down, .spawning => {},
        };
        return out;
    }

    /// Record a phase change (`profile.phase_listener`).
    pub fn phaseChanged(ctx: *anyopaque, row: ?usize, phase: []const u8) void {
        const self: *Engine = @ptrCast(@alignCast(ctx));
        self.enterPhase(row, phase);
    }

    fn cpuOf(self: *Engine, w: *Worker) [2]u64 {
        var path_buf: [64]u8 = undefined;
        const path = std.fmt.bufPrint(&path_buf, "/proc/{d}/stat", .{w.pid}) catch unreachable; // 64 bytes hold the path of any pid
        var buf: [1024]u8 = undefined;
        const none: [2]u64 = .{ 0, 0 };
        const text = std.Io.Dir.cwd().readFile(self.io, path, &buf) catch return none;
        const close = std.mem.findScalarLast(u8, text, ')') orelse return none;
        var it = std.mem.tokenizeScalar(u8, text[close + 1 ..], ' ');
        // Fields 3 to 13 come first; utime and stime are fields 14 and 15.
        for (0..11) |_| _ = it.next();
        const utime = std.fmt.parseInt(u64, it.next() orelse return none, 10) catch return none;
        const stime = std.fmt.parseInt(u64, it.next() orelse return none, 10) catch return none;
        const hz: u64 = linux.getauxval(std.elf.AT.CLKTCK);
        if (hz == 0) return none;
        return .{ utime * std.time.us_per_s / hz, stime * std.time.us_per_s / hz };
    }

    // The 250 ms tick of design-v2 5: memory, pressure, worker sizes, the
    // kill rule, the wall backstop, and a log line every second.
    fn tick(self: *Engine, n: u64) void {
        self.readUsed();
        self.readPsi();
        const front = self.frontier();
        const t = self.now();
        var largest: ?*Worker = null;
        for (self.workers) |*w| {
            if (w.state != .busy and w.state != .idle) continue;
            _ = self.readRss(w);
            if (w.state != .busy) continue;
            if (t - w.started_ns > @as(u64, self.options.backstop_s) * std.time.ns_per_s) {
                self.kill(w, .backstop);
                continue;
            }
            if (w.query.? != front and (largest == null or w.rss > largest.?.rss)) largest = w;
        }
        const cap = @as(u64, self.options.cap_mb) << 20;
        if (self.headroom() < cap / 2) if (largest) |w| self.kill(w, .governor);
        if (n % 4 == 0) self.logTick(t);
    }

    fn readUsed(self: *Engine) void {
        const dir = self.cgroup_dir orelse return;
        var path_buf: [512]u8 = undefined;
        const path = std.fmt.bufPrint(&path_buf, "{s}/memory.stat", .{dir}) catch return;
        var buf: [8192]u8 = undefined;
        const text = std.Io.Dir.cwd().readFile(self.io, path, &buf) catch return;
        var used: u64 = 0;
        var lines = std.mem.splitScalar(u8, text, '\n');
        while (lines.next()) |line| {
            var it = std.mem.tokenizeScalar(u8, line, ' ');
            const key = it.next() orelse continue;
            if (!std.mem.eql(u8, key, "anon") and !std.mem.eql(u8, key, "kernel")) continue;
            used += std.fmt.parseInt(u64, it.next() orelse continue, 10) catch 0;
        }
        self.used = used;
        self.counts.used_peak = @max(self.counts.used_peak, used);
    }

    fn readPsi(self: *Engine) void {
        var buf: [512]u8 = undefined;
        const text = std.Io.Dir.cwd().readFile(self.io, "/proc/pressure/memory", &buf) catch return;
        const line = text[(std.mem.find(u8, text, "full ") orelse return)..];
        const at = std.mem.find(u8, line, "avg10=") orelse return;
        var it = std.mem.tokenizeScalar(u8, line[at + 6 ..], ' ');
        self.psi_full_avg10 = std.fmt.parseFloat(f64, it.next() orelse return) catch return;
    }

    fn logTick(self: *Engine, t: u64) void {
        if (self.log == null) return;
        var busy: usize = 0;
        var blocking: usize = 0;
        for (self.workers) |w| busy += @intFromBool(w.state == .busy);
        for (self.queue.items) |q| blocking += @intFromBool(q.class == .blocking);
        var row_buf: [24]u8 = undefined;
        const row = if (self.row) |r| std.fmt.bufPrint(&row_buf, "{d}", .{r}) catch "?" else "-";
        const c = self.counts;
        const done_count = c.sat + c.unsat + c.unknown + c.other + c.m + c.crash;
        const hit_pct = if (c.submitted == 0) 0 else (c.hits + c.joined) * 100 / c.submitted;
        self.logLine("t={d} phase={s} row={s} W={d} busy={d} idle_with_work_ms={d} q_block={d} q_ahead={d} done={d} hit={d}% used={d}M h={d}M psi_full={d:.1}% z3_max={d}M spawned={d} recycled={d} killed={d} m={d} crash={d} rerun={d}\n", .{
            (t - self.start_ns) / std.time.ns_per_s, self.phase,                          row,             self.workers.len,
            busy,                                    c.idle_work_ns / std.time.ns_per_ms, blocking,        self.queue.items.len - blocking,
            done_count,                              hit_pct,                             self.used >> 20, if (self.budget != null) self.headroom() >> 20 else 0,
            self.psi_full_avg10,                     c.z3_rss_peak >> 20,                 c.spawned,       c.recycled,
            c.killed,                                c.m,                                 c.crash,         c.rerun,
        });
    }

    // The summary of design-v2 7, to the log and to stderr.
    fn summary(self: *Engine) void {
        const c = self.counts;
        const self_ru = std.posix.getrusage(linux.rusage.SELF);
        const ms = std.time.ns_per_ms;
        var buf: [2048]u8 = undefined;
        const lines = [_][]const u8{
            std.fmt.bufPrint(&buf, "engine: wall_ms={d} W={d} slot_busy_ms={d} slot_idle_with_work_ms={d} slot_idle_without_work_ms={d} slot_starting_ms={d}\n", .{ (self.now() - self.start_ns) / ms, self.workers.len, c.busy_ns / ms, c.idle_work_ns / ms, c.idle_none_ns / ms, c.starting_ns / ms }) catch "",
        };
        for (lines) |l| self.emit(l);
        self.emit(std.fmt.bufPrint(&buf, "engine: submitted={d} joined={d} cache_hits={d} canceled={d} sent={d} sat={d} unsat={d} unknown={d} other={d} m={d} crash={d} rerun={d}\n", .{ c.submitted, c.joined, c.hits, c.canceled, c.sent, c.sat, c.unsat, c.unknown, c.other, c.m, c.crash, c.rerun }) catch "");
        self.emit(std.fmt.bufPrint(&buf, "engine: spawned={d} spawn_ms={d} recycled={d} killed={d} (governor {d}, backstop {d}, kernel {d}, dev {d}) gate_held_passes={d} oom_adj_refused={d}\n", .{ c.spawned, c.spawn_ns / ms, c.recycled, c.killed, c.killed_governor, c.killed_backstop, c.killed_kernel, c.killed_dev, c.gate_held_ticks, c.adj_refused }) catch "");
        self.emit(std.fmt.bufPrint(&buf, "engine: used_peak_mb={d} z3_rss_peak_mb={d} tool_user_ms={d} tool_sys_ms={d} z3_user_ms={d} z3_sys_ms={d}\n", .{ c.used_peak >> 20, c.z3_rss_peak >> 20, usOf(self_ru.utime) / 1000, usOf(self_ru.stime) / 1000, c.worker_user_us / 1000, c.worker_sys_us / 1000 }) catch "");
        for (self.phase_times.items) |p| {
            var row_buf: [24]u8 = undefined;
            const row = if (p.row) |r| std.fmt.bufPrint(&row_buf, "{d}", .{r}) catch "?" else "-";
            self.emit(std.fmt.bufPrint(&buf, "engine: row={s} phase={s} wall_ms={d}\n", .{ row, p.name, p.ns / ms }) catch "");
        }
    }

    fn emit(self: *Engine, line: []const u8) void {
        if (self.log) |f| f.writeStreamingAll(self.io, line) catch {};
        if (profile.enabled) std.debug.print("{s}", .{line});
    }
};

fn usOf(t: linux.timeval) u64 {
    return @as(u64, @intCast(t.sec)) * std.time.us_per_s + @as(u64, @intCast(t.usec));
}

fn setNonblocking(fd: linux.fd_t) void {
    const flags = linux.fcntl(fd, linux.F.GETFL, 0);
    _ = linux.fcntl(fd, linux.F.SETFL, flags | @as(u32, @bitCast(linux.O{ .NONBLOCK = true })));
}

const testing = std.testing;

// A script over one 8-bit variable that asserts `body`.
fn tiny(comptime body: []const u8) []const u8 {
    return "(set-option :produce-models true)\n(set-logic QF_BV)\n(declare-const a0 (_ BitVec 8))\n(assert " ++ body ++ ")\n(check-sat)\n(get-value (a0))\n";
}

// A 64-bit product with overflow checks that needs far more than 24 MB.
const big = "(set-option :produce-models true)\n(set-logic QF_BV)\n" ++
    "(declare-fun a0_d () Bool)\n(declare-fun a0_0 () (_ BitVec 64))\n(declare-fun a1_d () Bool)\n(declare-fun a1_0 () (_ BitVec 64))\n" ++
    "(define-fun xy () (_ BitVec 64) (bvmul a0_0 a1_0))\n" ++
    "(define-fun dxy () Bool (and a0_d a1_d (not (bvsmulo a0_0 a1_0))))\n" ++
    "(define-fun dl () Bool (and dxy (not (bvsmulo xy a0_0))))\n" ++
    "(define-fun vl () (_ BitVec 64) (bvmul xy a0_0))\n" ++
    "(define-fun dr () Bool (and dxy (not (bvsmulo a0_0 xy))))\n" ++
    "(define-fun vr () (_ BitVec 64) (bvmul a0_0 xy))\n" ++
    "(assert (not (and (= dl dr) (or (not dl) (= vl vr)))))\n(check-sat)\n";

fn firstLine(text: []const u8) []const u8 {
    return text[0 .. std.mem.findScalar(u8, text, '\n') orelse text.len];
}

fn answerOf(e: *Engine, script: []const u8, class: Class) Error![]u8 {
    const q = try e.submit(script, class, 0);
    defer e.release(q);
    return testing.allocator.dupe(u8, try e.wait(q));
}

test "workers answer queries framed by an end marker, with reset between them, and the cache answers a script again" {
    const e = try Engine.create(testing.allocator, testing.io, .{ .workers = 2, .cap_mb = 64 });
    defer e.destroy();
    if (e.z3_missing != null) return error.SkipZigTest;
    const sat = try answerOf(e, tiny("(= a0 #x05)"), .blocking);
    defer testing.allocator.free(sat);
    try testing.expectEqualStrings("sat", firstLine(sat));
    try testing.expect(std.mem.find(u8, sat, "(a0 #x05)") != null);
    const unsat = try answerOf(e, tiny("(not (= (bvadd a0 #x00) a0))"), .blocking);
    defer testing.allocator.free(unsat);
    try testing.expectEqualStrings("unsat", firstLine(unsat));
    // The declarations of the first query are gone after `(reset)`, so the
    // same name declares again without an error.
    try testing.expect(std.mem.find(u8, unsat, "already declared") == null);
    const again = try answerOf(e, tiny("(= a0 #x05)"), .ahead);
    defer testing.allocator.free(again);
    try testing.expectEqualStrings(sat, again);
    try testing.expectEqual(@as(u64, 1), e.counts.hits);
    try testing.expectEqual(@as(u64, 2), e.counts.sent);
}

test "equal scripts in flight share one query, and a query no client holds leaves the queue" {
    const e = try Engine.create(testing.allocator, testing.io, .{ .workers = 2, .cap_mb = 64 });
    defer e.destroy();
    if (e.z3_missing != null) return error.SkipZigTest;
    const script = tiny("(= (bvmul a0 a0) #x31)");
    const a = try e.submit(script, .ahead, 0);
    const b = try e.submit(script, .ahead, 0);
    // The second submit joins the first, or finds its answer in the cache.
    defer e.release(a);
    defer e.release(b);
    try testing.expectEqualStrings("sat", firstLine(try e.wait(a)));
    try testing.expectEqualStrings(try e.wait(a), try e.wait(b));
    try testing.expectEqual(@as(u64, 1), e.counts.joined + e.counts.hits);
    try testing.expectEqual(@as(u64, 1), e.counts.sent);
}

test "the queue takes blocking queries before ahead ones, then the lowest lane and sequence, and a fresh worker takes a rerun first" {
    var e: Engine = .{ .gpa = testing.allocator, .io = testing.io, .options = .{} };
    defer e.queue.deinit(testing.allocator);
    var qs: [5]Query = undefined;
    const specs = [_]struct { Class, u64, u64, bool }{
        .{ .ahead, 0, 1, false },
        .{ .blocking, 3, 2, false },
        .{ .blocking, 1, 5, false },
        .{ .blocking, 1, 4, false },
        .{ .ahead, 9, 9, true },
    };
    for (&qs, specs) |*q, s| {
        q.* = .{ .digest = @splat(0), .script = &.{}, .class = s[0], .lane = s[1], .seq = s[2], .refs = 1, .state = .queued, .fresh_only = s[3] };
        try e.queue.append(testing.allocator, q);
    }
    try testing.expectEqual(&qs[3], e.pick(false).?);
    try testing.expectEqual(&qs[4], e.pick(true).?);
    try testing.expectEqual(&qs[3], e.frontier().?);
    e.unqueue(&qs[3]);
    e.unqueue(&qs[2]);
    e.unqueue(&qs[1]);
    try testing.expectEqual(&qs[0], e.pick(false).?);
    try testing.expectEqual(@as(?*Query, null), e.frontier());
    e.unqueue(&qs[0]);
    // A rerun waits for a fresh worker.
    try testing.expectEqual(@as(?*Query, null), e.pick(false));
}

test "an ahead query leaves the reserve idle, and a blocking query takes it" {
    var e: Engine = .{ .gpa = testing.allocator, .io = testing.io, .options = .{ .workers = 3, .reserve = 1 } };
    var ahead: Query = .{ .digest = @splat(0), .script = &.{}, .class = .ahead, .lane = 0, .seq = 1, .refs = 1, .state = .queued };
    var blocking = ahead;
    blocking.class = .blocking;
    try testing.expect(e.mayStart(&ahead, 2));
    try testing.expect(!e.mayStart(&ahead, 1));
    try testing.expect(e.mayStart(&blocking, 1));
    e.options.reserve = 0;
    try testing.expect(e.mayStart(&ahead, 1));
}

test "a query that reaches the memory cap in a used worker runs again on a fresh worker, whose answer counts" {
    const e = try Engine.create(testing.allocator, testing.io, .{ .workers = 2, .cap_mb = 24 });
    defer e.destroy();
    if (e.z3_missing != null) return error.SkipZigTest;
    // Make every worker used: two queries at a time until each worker answered one.
    var round: u8 = 0;
    while (true) : (round += 1) {
        try testing.expect(round < 50);
        var buf: [2][160]u8 = undefined;
        var qs: [2]*Query = undefined;
        for (&qs, &buf, 0..) |*q, *b, i| q.* = try e.submit(try std.fmt.bufPrint(b, "(set-logic QF_BV)\n(declare-const a0 (_ BitVec 8))\n(assert (= a0 #x{x:0>2}))\n(check-sat)\n", .{round * 2 + i}), .blocking, 0);
        for (qs) |q| {
            _ = try e.wait(q);
            e.release(q);
        }
        e.mutex.lockUncancelable(e.io);
        var used = true;
        for (e.workers) |w| used = used and w.state == .idle and w.answered > 0;
        e.mutex.unlock(e.io);
        if (used) break;
    }
    const m = try answerOf(e, big, .blocking);
    defer testing.allocator.free(m);

    // `z3` writes its out-of-memory error to stderr, which the engine does not read.
    try testing.expectEqualStrings("", m);
    try testing.expectEqual(@as(u64, 1), e.counts.rerun);
    try testing.expectEqual(@as(u64, 1), e.counts.m);
}

test "a killed worker's query goes back to the queue and gets the answer an unkilled run gives" {
    const plain = try Engine.create(testing.allocator, testing.io, .{ .workers = 2, .cap_mb = 64 });
    defer plain.destroy();
    if (plain.z3_missing != null) return error.SkipZigTest;
    const killing = try Engine.create(testing.allocator, testing.io, .{ .workers = 2, .cap_mb = 64, .kill_every = 2 });
    defer killing.destroy();
    var buf: [160]u8 = undefined;
    for (0..6) |i| {
        const script = try std.fmt.bufPrint(&buf, "(set-option :produce-models true)\n(set-logic QF_BV)\n(declare-const a0 (_ BitVec 8))\n(assert (= (bvmul a0 #x03) #x{x:0>2}))\n(check-sat)\n(get-value (a0))\n", .{i * 3});
        const want = try answerOf(plain, script, .blocking);
        defer testing.allocator.free(want);
        const got = try answerOf(killing, script, .blocking);
        defer testing.allocator.free(got);
        try testing.expectEqualStrings(want, got);
    }
    try testing.expect(killing.counts.killed_dev > 0);
    try testing.expectEqual(killing.counts.killed_dev, killing.counts.killed);
}
