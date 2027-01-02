//! Tests for the implicit edges of a descriptor method bound to a
//! polymorphic callable binding at an owner over a scheme's variables
//! (design.md "Polymorphic Constants", "Code Instance Tables").

const std = @import("std");
const check = @import("check");
const roc_target = @import("roc_target");
const BuildEnv = @import("../compile_build.zig").BuildEnv;

const CheckedArtifact = check.CheckedArtifact;

fn setupFailed(err: anytype) error{TestUnexpectedResult} {
    std.debug.print("building the test module failed: {s}\n", .{@errorName(err)});
    return error.TestUnexpectedResult;
}

const source =
    \\Par(r) := { row : r }.{
    \\    is_eq = same({})
    \\}
    \\
    \\same : {} -> (Par(a), Par(a) -> Bool)
    \\same = |{}| |_p, _q| Bool.True
    \\
;

fn templateIndex(artifact: *const CheckedArtifact.CheckedModuleArtifact, name: []const u8) ?u32 {
    for (artifact.checked_procedure_templates.templates.items(), 0..) |*template, index| {
        const export_name = artifact.canonical_names.procBase(template.proc_base).export_name.get() orelse continue;
        if (std.mem.eql(u8, artifact.canonical_names.exportNameText(export_name), name)) return @intCast(index);
    }
    return null;
}

test "an owner at a scheme's variables gives an implicit edge that scheme holds, and the wrapper keeps its own instance apart from the instance its body reads" {
    const gpa = std.testing.allocator;
    const io = std.testing.io;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    tmp.dir.writeFile(io, .{ .sub_path = "Par.roc", .data = source }) catch |err| return setupFailed(err);
    const cwd = tmp.dir.realPathFileAlloc(io, ".", gpa) catch |err| return setupFailed(err);
    defer gpa.free(cwd);
    const path = tmp.dir.realPathFileAlloc(io, "Par.roc", gpa) catch |err| return setupFailed(err);
    defer gpa.free(path);
    var build = BuildEnv.init(gpa, .single_threaded, 1, roc_target.RocTarget.detectNative(), cwd, io, .lss) catch |err| return setupFailed(err);
    defer build.deinit();
    build.build(path) catch |err| return setupFailed(err);
    const reports = build.drainReports() catch |err| return setupFailed(err);
    defer build.freeDrainedReports(reports);
    for (reports) |module_reports| for (module_reports.reports) |report| {
        std.debug.print("unexpected report: {s}\n", .{report.title});
        return error.TestUnexpectedResult;
    };
    const artifact = build.findModuleByPath(path).?.semanticData().?.checked_artifact.?;
    const templates = &artifact.checked_procedure_templates;
    const same = templateIndex(artifact, "same") orelse return error.TestUnexpectedResult;

    // `Par(a)` in `same`'s lambda is over `same`'s variable: `same` holds an
    // `is_eq` edge there, and takes that instance as a literal requirement
    // that it forwards to its callers.
    var held_by_same: usize = 0;
    for (templates.literal_implicit_edges.items()) |edge| {
        if (edge.method != .is_eq) continue;
        switch (edge.holder) {
            .template => |holder| if (@backingInt(holder) == same) {
                held_by_same += 1;
            },
            .none, .scope => {},
        }
    }
    try std.testing.expect(held_by_same >= 1);
    var same_implicit: usize = 0;
    for (templates.templateLiteralRequirements(&templates.templates.items()[same])) |requirement| {
        if (requirement.edge == .implicit and requirement.site.kind == .constant_instance) same_implicit += 1;
    }
    try std.testing.expect(same_implicit >= 1);

    // The wrapper of `is_eq = same({})`: its own requirement is the slot of
    // the instance root's evaluation, which the root never fills (Boxy's
    // `callConstantWrapper` passes a crash nothing calls). The owner in its
    // body's type is an edge the wrapper holds, which forwards the same
    // instance as a second requirement, so a descriptor that the body
    // composes reads the instance root and not that slot.
    var wrappers: usize = 0;
    for (templates.templates.items(), 0..) |*template, index| {
        if (!templates.isPolymorphicConstantWrapper(@fromBackingInt(@intCast(index)))) continue;
        wrappers += 1;
        const own = templates.templateLiteralRequirements(template)[templates.constantInstanceRequirement(template).?];
        var own_literal: usize = 0;
        var forwarded: usize = 0;
        for (templates.templateLiteralRequirements(template)) |requirement| {
            if (!requirement.site.eql(own.site)) continue;
            switch (requirement.edge) {
                .literal => own_literal += 1,
                .implicit => forwarded += 1,
                .node, .use, .pattern_base, .requirement, .canonical, .derivation_call, .omission => {},
            }
        }
        errdefer std.debug.print("the wrapper template {d}: {d} own and {d} forwarded requirements at its own instance's site\n", .{ index, own_literal, forwarded });
        try std.testing.expectEqual(@as(usize, 1), own_literal);
        try std.testing.expectEqual(@as(usize, 1), forwarded);
        // The refused side: an implicit edge that the wrapper holds never
        // forwards the own requirement, whose slot the root never fills,
        // even where the edge's substitution leaves the type unchanged.
        const own_index = templates.constantInstanceRequirement(template).?;
        var held_by_wrapper: usize = 0;
        for (templates.literal_implicit_edges.items()) |edge| {
            switch (edge.holder) {
                .template => |holder| if (@backingInt(holder) != index) continue,
                .none, .scope => continue,
            }
            held_by_wrapper += 1;
            for (templates.literal_edge_args_pool.items()[edge.args.start..][0..edge.args.len]) |arg| switch (arg) {
                .forwarded => |slot| try std.testing.expect(slot != own_index),
                .root, .unbound => {},
            };
        }
        try std.testing.expect(held_by_wrapper >= 1);
    }
    try std.testing.expectEqual(@as(usize, 1), wrappers);
}

const group_source =
    \\Cmp := [L(U8)].{
    \\    is_eq = |Cmp.L(_), Cmp.L(_)| show(0, 7) == "{\"v\":7.0}"
    \\}
    \\
    \\show = |n, v| if (n == 0) Json.to_str({ v: v }) else if ({ a: Cmp.L(1), b: n } == { a: Cmp.L(2), b: n }) "same" else "differs"
    \\
    \\closed = |n| if (n == 0) Json.to_str({ v: 1.U8 }) else Json.to_str({ v: "a" })
    \\
;

test "a comparison contract's call is a node edge that forwards in its recursive group, and a codec contract's call stays a closed derivation call edge" {
    const gpa = std.testing.allocator;
    const io = std.testing.io;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    tmp.dir.writeFile(io, .{ .sub_path = "Cmp.roc", .data = group_source }) catch |err| return setupFailed(err);
    const cwd = tmp.dir.realPathFileAlloc(io, ".", gpa) catch |err| return setupFailed(err);
    defer gpa.free(cwd);
    const path = tmp.dir.realPathFileAlloc(io, "Cmp.roc", gpa) catch |err| return setupFailed(err);
    defer gpa.free(path);
    var build = BuildEnv.init(gpa, .single_threaded, 1, roc_target.RocTarget.detectNative(), cwd, io, .lss) catch |err| return setupFailed(err);
    defer build.deinit();
    build.build(path) catch |err| return setupFailed(err);
    const reports = build.drainReports() catch |err| return setupFailed(err);
    defer build.freeDrainedReports(reports);
    for (reports) |module_reports| for (module_reports.reports) |report| {
        std.debug.print("unexpected report: {s}\n", .{report.title});
        return error.TestUnexpectedResult;
    };
    const artifact = build.findModuleByPath(path).?.semanticData().?.checked_artifact.?;
    const templates = &artifact.checked_procedure_templates;
    const plans = &artifact.static_dispatch_plans;
    const contracts = plans.generated_codec_derivations.items();
    const show = templateIndex(artifact, "show") orelse return error.TestUnexpectedResult;

    // A derivation call edge is a call of a codec contract, and it is
    // closed: each of its literal arguments is a root.
    var codec_calls: usize = 0;
    for (templates.literal_derivation_edges.items()) |entry| {
        try std.testing.expect(!contracts[entry.derivation].kind.isComparison());
        codec_calls += 1;
        for (templates.literal_edge_args_pool.items()[entry.args.start..][0..entry.args.len]) |arg| {
            try std.testing.expect(arg == .root);
        }
    }
    errdefer std.debug.print("{d} codec contract call edges\n", .{codec_calls});

    // The comparison of `{ a: Cmp, b: n }` in `show` calls `Cmp.is_eq` at
    // `show`'s own variables, so its literal `7` is a requirement of `show`
    // at the call's node edge.
    var comparison_nodes: usize = 0;
    var forwarded: usize = 0;
    for (contracts) |contract| {
        if (!contract.kind.isComparison()) continue;
        for (contract.callsSlice(plans)) |call| switch (call.resolution) {
            .callable => |node_id| {
                comparison_nodes += 1;
                for (templates.templateLiteralRequirements(&templates.templates.items()[show])) |requirement| switch (requirement.edge) {
                    .node => |node| if (node == node_id) {
                        forwarded += 1;
                    },
                    .literal, .use, .pattern_base, .requirement, .canonical, .omission, .derivation_call, .implicit => {},
                };
            },
            .structural, .pending, .checked_error, .forwarded => {},
        };
    }
    try std.testing.expect(comparison_nodes >= 1);
    try std.testing.expect(forwarded >= 1);
}
