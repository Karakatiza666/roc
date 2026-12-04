//! The compiler's own host for the Roc code it runs in-process.
//!
//! Compiled Roc code reaches its host the same way everywhere: through the
//! fixed runtime symbols (`roc_alloc`, `roc_crashed`, and the rest of
//! `shim_symbols.runtime_set`) and through hosted-function symbols. A platform
//! host defines those symbols once per process. The compiler runs many
//! evaluations in one process, on several threads at once, each with its own
//! allocator, crash target, and diagnostic sinks, so it defines the symbols
//! here as forwarders to whichever `RocOps` the current thread has entered.
//! Generated code never carries a host pointer: the dev backend embeds these
//! forwarders' addresses, object code and the shim resolve them by name, and
//! an LLVM in-process library reaches them through a table its loader fills.
//!
//! Only an in-process host root compiles the exports, and it compiles them
//! weak, so a platform host object linked into the same binary (a test host,
//! for instance) supplies the definitions with its strong ones. A platform
//! archive or shim declares `pub const roc_host_role = .platform;` at its
//! root and compiles no definition at all: a weak definition inside an
//! archive member would satisfy references before the host's member was
//! pulled in.

const std = @import("std");
const builtin = @import("builtin");
const host_abi = @import("host_abi.zig");
const shim_symbols = @import("shim_symbols.zig");

const RocOps = host_abi.RocOps;

/// An observer for a source-level `expect` executed under a test host:
/// the ops the evaluation entered, the expect site, and whether it passed.
pub const ExpectObserver = *const fn (*RocOps, u32, u8) callconv(.c) void;

/// The symbol under which a test host observes executed `expect`s.
pub const roc_expect_observed = "roc_expect_observed";

/// The symbol through which a top-level `expect` whose `?` evaluated an
/// `Err` records the `?` expression's source region before it crashes.
pub const roc_expect_err_region = shim_symbols.roc_expect_err_region;

/// Byte offsets into the failing module's source for a `?` expression.
pub const ExpectErrRegion = struct {
    start: u32,
    end: u32,
};

/// Records the `?` expression's source region before the expect crashes.
pub const ExpectErrRegionRecorder = *const fn (u32, u32) callconv(.c) void;

/// The symbol through which code checking rejected records that it was
/// reached, just before it crashes.
pub const roc_checked_error_reached = shim_symbols.roc_checked_error_reached;

/// Records that code checking rejected was reached before it crashes.
pub const CheckedErrorRecorder = *const fn () callconv(.c) void;

/// The symbol through which a `Code.refuse_or` asks whether the running
/// evaluation reports refusals, and records the node it refuses when it does.
pub const roc_code_refused = shim_symbols.roc_code_refused;

/// The node of a reification site a translator refused (plan I9c): the key
/// of the site, the index of the row in the site's graph, and the index of
/// the node in that row.
pub const CodeRefusal = struct {
    site: u64,
    row: u32,
    node: u32,
};

/// Records the refused node and returns 1 when the evaluation this thread
/// entered reports refusals (`enterCompileTime`). Otherwise it records
/// nothing and returns 0, and the translator's fallback runs.
pub const CodeRefusalRecorder = *const fn (u64, u32, u32) callconv(.c) u8;

threadlocal var current_ops: ?*RocOps = null;
threadlocal var current_expect_observer: ?ExpectObserver = null;
threadlocal var last_expect_err_region: ?ExpectErrRegion = null;
threadlocal var checked_error_reached: bool = false;
threadlocal var last_code_refusal: ?CodeRefusal = null;
threadlocal var reports_code_refusals: bool = false;

/// What `enter` displaced; `leave` restores it.
pub const Saved = struct {
    ops: ?*RocOps,
    expect_observer: ?ExpectObserver,
    reports_code_refusals: bool,
};

/// Make `ops` the host of every Roc call on this thread until `leave`. An
/// evaluation that starts another evaluation nests: the inner one enters,
/// runs, and leaves, restoring the outer one.
///
/// Only an in-process host enters. A platform's code passes its `RocOps`
/// explicitly or uses `ops()`; a call from one is a compile error, because
/// entering writes the thread-local and a platform may run where no
/// thread-local storage exists.
///
/// The evaluation does not report refusals: a `Code.refuse_or` in it returns,
/// and the translator's fallback runs.
pub fn enter(roc_ops: *RocOps, expect_observer: ?ExpectObserver) Saved {
    comptime assertInProcessHost("enter");
    return enterWith(roc_ops, expect_observer, false);
}

/// `enter` for a compile-time evaluation. It reports refusals: a
/// `Code.refuse_or` in it records the node and crashes, and compile-time
/// evaluation reports the refusal. An evaluation that it starts with `enter`
/// does not report refusals until that one leaves.
pub fn enterCompileTime(roc_ops: *RocOps, expect_observer: ?ExpectObserver) Saved {
    comptime assertInProcessHost("enterCompileTime");
    return enterWith(roc_ops, expect_observer, true);
}

fn enterWith(roc_ops: *RocOps, expect_observer: ?ExpectObserver, reports: bool) Saved {
    const saved = Saved{ .ops = current_ops, .expect_observer = current_expect_observer, .reports_code_refusals = reports_code_refusals };
    current_ops = roc_ops;
    current_expect_observer = expect_observer;
    reports_code_refusals = reports;
    return saved;
}

/// Restore what `enter` or `enterCompileTime` displaced.
pub fn leave(saved: Saved) void {
    comptime assertInProcessHost("leave");
    current_ops = saved.ops;
    current_expect_observer = saved.expect_observer;
    reports_code_refusals = saved.reports_code_refusals;
}

/// The ops of the evaluation this thread is inside, if any. A platform never
/// enters one, and never touches the thread-local: it may run before any
/// thread-local storage exists.
pub fn current() ?*RocOps {
    if (host_abi.host_role == .platform) return null;
    return current_ops;
}

/// The ops a builtin called from compiled code uses: the entered evaluation's
/// in-process, or in a platform the process-wide table over the host's own
/// runtime symbols.
pub fn ops() *RocOps {
    return current() orelse &symbol_backed_ops;
}

/// Return and clear the `?` region recorded by the most recent
/// `roc_expect_err_region` call on this thread. The harness reads it back
/// after the crash unwinds to point its failure report at the `?` expression.
pub fn takeExpectErrRegion() ?ExpectErrRegion {
    if (host_abi.host_role == .platform) return null;
    const region = last_expect_err_region;
    last_expect_err_region = null;
    return region;
}

/// The recorder compiled code calls with a `?` region: the in-process one,
/// or in a platform the one `redirectSymbolDiagnostics` installed. A platform
/// that installed none never reads the region back, so it has no recorder.
pub fn expectErrRegionRecorder() ?ExpectErrRegionRecorder {
    if (host_abi.host_role == .platform) return platform_expect_err_region;
    return &rocExpectErrRegion;
}

/// Where a platform-role process sends what its Roc code reports, in place
/// of the host's runtime symbols.
pub const SymbolDiagnostics = extern struct {
    dbg: *const fn (*RocOps, [*]const u8, usize) callconv(.c) void,
    expect_failed: *const fn (*RocOps, [*]const u8, usize) callconv(.c) void,
    crashed: *const fn (*RocOps, [*]const u8, usize) callconv(.c) void,
    expect_err_region: ExpectErrRegionRecorder,
    checked_error: CheckedErrorRecorder,
};

var platform_expect_err_region: ?ExpectErrRegionRecorder = null;
var platform_checked_error: ?CheckedErrorRecorder = null;

/// Send every `dbg`, failed `expect`, crash and `?` region that builtins
/// report in this platform-role process to `diagnostics`. An isolated-effects
/// process calls this once, before any Roc code runs, so the compiler command
/// that started it can report them (design.md "Isolated Effects").
pub fn redirectSymbolDiagnostics(diagnostics: SymbolDiagnostics) void {
    // Only a platform-role process starts as an isolated-effects process.
    std.debug.assert(host_abi.host_role == .platform);
    symbol_backed_ops.roc_dbg = diagnostics.dbg;
    symbol_backed_ops.roc_expect_failed = diagnostics.expect_failed;
    symbol_backed_ops.roc_crashed = diagnostics.crashed;
    platform_expect_err_region = diagnostics.expect_err_region;
    platform_checked_error = diagnostics.checked_error;
}

/// Return and clear whether the most recent crash on this thread was at code
/// checking rejected. The harness reads it back after the crash unwinds to
/// count the evaluation as blocked by that already-reported problem.
pub fn takeCheckedErrorReached() bool {
    if (host_abi.host_role == .platform) return false;
    const reached = checked_error_reached;
    checked_error_reached = false;
    return reached;
}

/// The recorder compiled code calls before crashing at code checking
/// rejected: the in-process one, or in a platform the one
/// `redirectSymbolDiagnostics` installed. A platform that installed none
/// never reads it back, so it has no recorder.
pub fn checkedErrorRecorder() ?CheckedErrorRecorder {
    if (host_abi.host_role == .platform) return platform_checked_error;
    return &rocCheckedErrorReached;
}

/// Return and clear the node recorded by the most recent `roc_code_refused`
/// call on this thread that recorded one. The compile-time host reads it as
/// the crash that follows the record reaches it, to report the refusal at the
/// node's sources.
pub fn takeCodeRefusal() ?CodeRefusal {
    if (host_abi.host_role == .platform) return null;
    const refusal = last_code_refusal;
    last_code_refusal = null;
    return refusal;
}

/// The in-process recorder compiled code calls at a `Code.refuse_or`. A
/// platform never reads it back, so it has no recorder, and a refusal there
/// always returns.
pub fn codeRefusalRecorder() ?CodeRefusalRecorder {
    if (host_abi.host_role == .platform) return null;
    return &rocCodeRefused;
}

fn assertInProcessHost(comptime operation: []const u8) void {
    if (host_abi.host_role == .platform) {
        @compileError("in_process_host." ++ operation ++ " touches thread-local storage, which a platform build must never do; pass the RocOps explicitly instead");
    }
}

fn requireOps() *RocOps {
    return current_ops orelse hostInvariant("Roc code ran in-process on a thread that entered no host");
}

/// A breach of the host contract by the compiler itself. No `RocOps` exists
/// to report it through, so the process stops after naming it. A freestanding
/// build has no process to abort or stream to name it on, so it traps.
fn hostInvariant(comptime message: []const u8) noreturn {
    if (comptime builtin.os.tag == .freestanding) @trap();
    std.debug.print("in-process host invariant violated: {s}\n", .{message});
    std.process.abort();
}

fn symbolAlloc(_: *RocOps, length: usize, alignment: usize) callconv(.c) *anyopaque {
    return host_abi.extern_host.roc_alloc(length, alignment);
}

fn symbolDealloc(_: *RocOps, ptr: *anyopaque, alignment: usize) callconv(.c) void {
    host_abi.extern_host.roc_dealloc(ptr, alignment);
}

fn symbolRealloc(_: *RocOps, ptr: *anyopaque, new_length: usize, alignment: usize) callconv(.c) *anyopaque {
    return host_abi.extern_host.roc_realloc(ptr, new_length, alignment);
}

fn symbolDbg(_: *RocOps, bytes: [*]const u8, len: usize) callconv(.c) void {
    host_abi.extern_host.roc_dbg(bytes, len);
}

fn symbolExpectFailed(_: *RocOps, bytes: [*]const u8, len: usize) callconv(.c) void {
    host_abi.extern_host.roc_expect_failed(bytes, len);
}

fn symbolCrashed(_: *RocOps, bytes: [*]const u8, len: usize) callconv(.c) void {
    host_abi.extern_host.roc_crashed(bytes, len);
    @trap();
}

/// A `RocOps` whose every operation is the process's runtime symbol.
var symbol_backed_ops: RocOps = .{
    .env = @ptrCast(&symbol_backed_ops),
    .roc_alloc = &symbolAlloc,
    .roc_dealloc = &symbolDealloc,
    .roc_realloc = &symbolRealloc,
    .roc_dbg = &symbolDbg,
    .roc_expect_failed = &symbolExpectFailed,
    .roc_crashed = &symbolCrashed,
    .hosted_fns = .{ .count = 0, .fns = &no_hosted_fns },
};

fn missingHostedFn(_: *anyopaque, _: *anyopaque, _: *anyopaque) callconv(.c) void {}

var no_hosted_fns: [1]host_abi.HostedFn = .{host_abi.hostedFn(&missingHostedFn)};

fn rocAlloc(length: usize, alignment: usize) callconv(.c) *anyopaque {
    const o = requireOps();
    return o.roc_alloc(o, length, alignment);
}

fn rocDealloc(ptr: *anyopaque, alignment: usize) callconv(.c) void {
    const o = requireOps();
    o.roc_dealloc(o, ptr, alignment);
}

fn rocRealloc(ptr: *anyopaque, new_length: usize, alignment: usize) callconv(.c) *anyopaque {
    const o = requireOps();
    return o.roc_realloc(o, ptr, new_length, alignment);
}

fn rocDbg(bytes: [*]const u8, len: usize) callconv(.c) void {
    const o = requireOps();
    o.roc_dbg(o, bytes, len);
}

fn rocExpectFailed(bytes: [*]const u8, len: usize) callconv(.c) void {
    const o = requireOps();
    o.roc_expect_failed(o, bytes, len);
}

// `RocOps.crash` in a platform build calls the `roc_crashed` symbol, which is
// this function, so it calls the entered host's callback itself.
fn rocCrashed(bytes: [*]const u8, len: usize) callconv(.c) void {
    const o = requireOps();
    o.roc_crashed(o, bytes, len);
    @trap();
}

fn rocExpectObserved(site: u32, passed: u8) callconv(.c) void {
    const o = requireOps();
    const observer = current_expect_observer orelse {
        o.crash("a test expect ran under a host with no expect observer");
    };
    observer(o, site, passed);
}

fn rocExpectErrRegion(start: u32, end: u32) callconv(.c) void {
    last_expect_err_region = .{ .start = start, .end = end };
}

fn rocCheckedErrorReached() callconv(.c) void {
    checked_error_reached = true;
}

fn rocCodeRefused(site: u64, row: u32, node: u32) callconv(.c) u8 {
    if (!reports_code_refusals) return 0;
    last_code_refusal = .{ .site = site, .row = row, .node = node };
    return 1;
}

test "in-process host scopes restore ops and expect observers" {
    const TestEnv = @import("utils.zig").TestEnv;
    const Observer = struct {
        fn observe(o: *RocOps, site: u32, passed: u8) callconv(.c) void {
            const count: *u32 = @ptrCast(@alignCast(o.env));
            count.* += site * passed;
        }
    };
    var outer = TestEnv.init(std.testing.allocator);
    defer outer.deinit();
    var inner = TestEnv.init(std.testing.allocator);
    defer inner.deinit();
    var count: u32 = 0;
    outer.getOps().env = &count;

    const before = enter(outer.getOps(), &Observer.observe);
    defer leave(before);
    try std.testing.expectEqual(outer.getOps(), requireOps());
    rocExpectObserved(3, 1);
    {
        const saved = enter(inner.getOps(), null);
        defer leave(saved);
        try std.testing.expectEqual(inner.getOps(), requireOps());
        try std.testing.expect(current_expect_observer == null);
    }
    try std.testing.expectEqual(outer.getOps(), requireOps());
    rocExpectObserved(4, 1);
    try std.testing.expectEqual(@as(u32, 7), count);
}

test "only a compile-time evaluation reports code refusals" {
    const TestEnv = @import("utils.zig").TestEnv;
    var env = TestEnv.init(std.testing.allocator);
    defer env.deinit();
    _ = takeCodeRefusal();

    const runtime = enter(env.getOps(), null);
    try std.testing.expectEqual(@as(u8, 0), rocCodeRefused(1, 2, 3));
    try std.testing.expect(takeCodeRefusal() == null);
    {
        const compile_time = enterCompileTime(env.getOps(), null);
        defer leave(compile_time);
        try std.testing.expectEqual(@as(u8, 1), rocCodeRefused(4, 5, 6));
        try std.testing.expectEqual(CodeRefusal{ .site = 4, .row = 5, .node = 6 }, takeCodeRefusal().?);
        {
            const nested = enter(env.getOps(), null);
            defer leave(nested);
            try std.testing.expectEqual(@as(u8, 0), rocCodeRefused(7, 8, 9));
            try std.testing.expect(takeCodeRefusal() == null);
        }
        try std.testing.expectEqual(@as(u8, 1), rocCodeRefused(10, 11, 12));
        try std.testing.expectEqual(CodeRefusal{ .site = 10, .row = 11, .node = 12 }, takeCodeRefusal().?);
    }
    try std.testing.expectEqual(@as(u8, 0), rocCodeRefused(13, 14, 15));
    try std.testing.expect(takeCodeRefusal() == null);
    leave(runtime);
}

/// The runtime symbols an in-process host defines, in `runtime_set` order,
/// followed by the test host's expect observer, the `?` region recorder, the
/// checked-error recorder, and the refusal recorder.
pub const Symbol = enum(u8) {
    roc_alloc,
    roc_dealloc,
    roc_realloc,
    roc_dbg,
    roc_expect_failed,
    roc_crashed,
    roc_expect_observed,
    roc_expect_err_region,
    roc_checked_error_reached,
    roc_code_refused,

    /// The symbol's name.
    pub fn name(self: Symbol) [:0]const u8 {
        return switch (self) {
            .roc_alloc => shim_symbols.roc_alloc,
            .roc_dealloc => shim_symbols.roc_dealloc,
            .roc_realloc => shim_symbols.roc_realloc,
            .roc_dbg => shim_symbols.roc_dbg,
            .roc_expect_failed => shim_symbols.roc_expect_failed,
            .roc_crashed => shim_symbols.roc_crashed,
            .roc_expect_observed => roc_expect_observed,
            .roc_expect_err_region => roc_expect_err_region,
            .roc_checked_error_reached => roc_checked_error_reached,
            .roc_code_refused => roc_code_refused,
        };
    }

    /// The in-process definition's address, for code that embeds it.
    pub fn address(self: Symbol) usize {
        return switch (self) {
            .roc_alloc => @intFromPtr(&rocAlloc),
            .roc_dealloc => @intFromPtr(&rocDealloc),
            .roc_realloc => @intFromPtr(&rocRealloc),
            .roc_dbg => @intFromPtr(&rocDbg),
            .roc_expect_failed => @intFromPtr(&rocExpectFailed),
            .roc_crashed => @intFromPtr(&rocCrashed),
            .roc_expect_observed => @intFromPtr(&rocExpectObserved),
            .roc_expect_err_region => @intFromPtr(&rocExpectErrRegion),
            .roc_checked_error_reached => @intFromPtr(&rocCheckedErrorReached),
            .roc_code_refused => @intFromPtr(&rocCodeRefused),
        };
    }

    /// The symbol named `symbol_name`, if it is one of these.
    pub fn fromName(symbol_name: []const u8) ?Symbol {
        inline for (@typeInfo(Symbol).@"enum".field_values) |field_value| {
            const candidate: Symbol = @fromBackingInt(@intCast(field_value));
            if (eql(candidate.name(), symbol_name)) return candidate;
        }
        return null;
    }
};

fn eql(a: []const u8, b: []const u8) bool {
    if (a.len != b.len) return false;
    for (a, b) |x, y| if (x != y) return false;
    return true;
}

comptime {
    if (host_abi.host_role == .in_process) {
        @export(&rocAlloc, .{ .name = shim_symbols.roc_alloc, .linkage = .weak });
        @export(&rocDealloc, .{ .name = shim_symbols.roc_dealloc, .linkage = .weak });
        @export(&rocRealloc, .{ .name = shim_symbols.roc_realloc, .linkage = .weak });
        @export(&rocDbg, .{ .name = shim_symbols.roc_dbg, .linkage = .weak });
        @export(&rocExpectFailed, .{ .name = shim_symbols.roc_expect_failed, .linkage = .weak });
        @export(&rocCrashed, .{ .name = shim_symbols.roc_crashed, .linkage = .weak });
        @export(&rocExpectObserved, .{ .name = roc_expect_observed, .linkage = .weak });
        @export(&rocExpectErrRegion, .{ .name = roc_expect_err_region, .linkage = .weak });
        @export(&rocCheckedErrorReached, .{ .name = roc_checked_error_reached, .linkage = .weak });
        @export(&rocCodeRefused, .{ .name = roc_code_refused, .linkage = .weak });
    }
}
