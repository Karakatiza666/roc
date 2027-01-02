//! Regression test: a list field taken out of a call's record result, moved
//! into a loop variable, and read again inside the loop through the record.
//!
//! Dismantle rewrites the loop's read of the field into an alias of the
//! take. The uniqueness settlement must see that alias's read as a use of
//! the taken list. The loop variable then shares the list on entry, and the
//! loop's `concat` keeps its runtime uniqueness check. The program passes
//! ARC certification, and the read in the loop sees the original contents.
const std = @import("std");
const base = @import("base");
const eval = @import("eval");
const lir = @import("lir");
const harness = @import("lower_to_lir_harness.zig");

const GuardedList = lir.LirStore.GuardedList;
const RunError = std.mem.Allocator.Error || eval.LirInterpreter.Error ||
    eval.RuntimeHostEnv.LeakError || error{ TestUnexpectedResult, TestExpectedEqual };

/// Run the lowered app's `main!`, which exits nonzero when a value comes
/// back wrong.
fn runApp(lowered: *const lir.CheckedPipeline.LoweredProgram) RunError!void {
    var host = eval.RuntimeHostEnv.init(std.testing.allocator);
    defer host.deinit();
    const program = &lowered.lir_result;
    var static_data = try harness.interpreterStaticData(lowered);
    defer if (static_data) |*data| data.deinit();
    var static_strings = try eval.LirInterpreter.buildStaticStrings(std.testing.allocator, &program.store);
    defer static_strings.deinit();
    var interpreter = try eval.LirInterpreter.init(
        std.testing.allocator,
        &program.store,
        &program.layouts,
        static_strings.view(),
        host.get_ops(),
        .fall_back,
    );
    defer interpreter.deinit();
    if (static_data) |*data| {
        data.install(&interpreter);
        data.ownByInterpreter(&interpreter);
    }
    const root_id = program.root_procs.items[0];
    const root = program.store.getProcSpec(root_id);
    const args = program.store.getLocalSpan(root.args);
    const arg_layout = program.store.getLocal(GuardedList.at(args, 0)).layout_idx;
    // A zeroed RocList is the empty args list.
    var empty_args = [_]usize{ 0, 0, 0 };
    var exit_code: i8 = -1;
    _ = try interpreter.eval(.{
        .proc_id = root_id,
        .arg_layouts = &.{arg_layout},
        .ret_layout = root.ret_layout,
        .arg_ptr = @ptrCast(&empty_args),
        .ret_ptr = @ptrCast(&exit_code),
    });
    try std.testing.expectEqual(@as(i8, 0), exit_code);
    try host.checkForLeaks();
}

fn expectAppRuns(lowered: *const lir.CheckedPipeline.LoweredProgram) harness.LowerToLirHarnessError!void {
    runApp(lowered) catch |err| {
        std.log.err("concat-after-taken-field app run failed: {s}", .{@errorName(err)});
        return error.TestUnexpectedResult;
    };
}

test "a list taken out of a record result and read again in a loop stays shared with the loop variable" {
    for ([_]base.SpecializationStrategy{ .lss, .boxy }) |strategy| {
        try harness.runLoweredInspection(
            \\Cell : [Absent, Txt(Str)]
            \\
            \\S : { pre : List(Cell), n : U64 }
            \\
            \\settled : S, List(Cell) -> S
            \\settled = |p, inputs| { ..p, pre: p.pre.concat(inputs) }
            \\
            \\expanded : S, List(Cell) -> S
            \\expanded = |p, inputs| {
            \\    s = settled(p, inputs)
            \\    var $pre = s.pre
            \\    var $i = 0
            \\    while $i < 4 {
            \\        given = s.pre.get($i) ?? Absent
            \\        $pre = $pre.concat([given, given])
            \\        $i = $i + 1
            \\    }
            \\    { ..s, pre: $pre }
            \\}
            \\
            \\main! = |args| {
            \\    inputs = [Txt("a"), Txt("an input long enough for the heap ${args.len().to_str()}")]
            \\    r = expanded({ pre: [], n: args.len() }, inputs)
            \\    out = Str.inspect((r.pre, inputs))
            \\    if out == "([Txt(\"a\"), Txt(\"an input long enough for the heap 0\"), Txt(\"a\"), Txt(\"a\"), Txt(\"an input long enough for the heap 0\"), Txt(\"an input long enough for the heap 0\"), Absent, Absent, Absent, Absent], [Txt(\"a\"), Txt(\"an input long enough for the heap 0\")])" { Ok({}) } else { Err(Exit(1)) }
            \\}
        , .{ .specialization_strategy = strategy }, expectAppRuns);
    }
}
