//! Regression tests for https://github.com/roc-lang/roc/issues/14022.
//!
//! One row variable can end several records, and its `where` clause is a
//! requirement about each of them. A function that passes such records on
//! passes each one's requirement on: the requirements are told apart by the
//! record each is about, and the records keep their own types.

const std = @import("std");
const roc_target = @import("roc_target");
const compile_build = @import("../compile_build.zig");
const BuildEnv = compile_build.BuildEnv;
const reporting = @import("reporting");

const CheckErrorsError = compile_build.InitError ||
    compile_build.BuildRootError ||
    std.Io.Dir.RealPathFileAllocError ||
    std.Io.Dir.WriteFileError ||
    std.Io.Writer.Error ||
    std.mem.Allocator.Error ||
    error{ TestUnexpectedResult, TestExpectedEqual };

/// Check `source` as `file_name` and return the plain-text rendering of each
/// error it reports, in report order. The caller frees each text and the
/// list.
fn checkErrorTexts(file_name: []const u8, source: []const u8) CheckErrorsError![][]u8 {
    const gpa = std.testing.allocator;
    const io = std.testing.io;

    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();

    try tmp.dir.writeFile(io, .{ .sub_path = file_name, .data = source });

    const cwd = try tmp.dir.realPathFileAlloc(io, ".", gpa);
    defer gpa.free(cwd);
    const module_path = try tmp.dir.realPathFileAlloc(io, file_name, gpa);
    defer gpa.free(module_path);

    var build_env = try BuildEnv.init(gpa, .single_threaded, 1, roc_target.RocTarget.detectNative(), cwd, io, .lss);
    defer build_env.deinit();

    build_env.build(module_path) catch {};

    const drained = try build_env.drainReports();
    defer build_env.freeDrainedReports(drained);

    var texts: std.ArrayList([]u8) = .empty;
    errdefer {
        for (texts.items) |text| gpa.free(text);
        texts.deinit(gpa);
    }
    for (drained) |module_reports| {
        for (module_reports.reports) |*report| {
            if (!report.severity.isError()) continue;
            var rendered: std.Io.Writer.Allocating = .init(gpa);
            defer rendered.deinit();
            try reporting.renderReportToPlain(report, &rendered.writer, reporting.ReportingConfig.initForTesting());
            try texts.append(gpa, try gpa.dupe(u8, rendered.written()));
        }
    }
    return texts.toOwnedSlice(gpa);
}

fn freeTexts(texts: [][]u8) void {
    for (texts) |text| std.testing.allocator.free(text);
    std.testing.allocator.free(texts);
}

/// Check `source` as `file_name` and count the errors it reports.
fn checkErrors(file_name: []const u8, source: []const u8) CheckErrorsError!usize {
    const texts = try checkErrorTexts(file_name, source);
    defer freeTexts(texts);
    return texts.len;
}

/// Check `source` as `file_name` and expect exactly one error whose text
/// contains every one of `parts`.
fn expectOneError(file_name: []const u8, source: []const u8, parts: []const []const u8) CheckErrorsError!void {
    const texts = try checkErrorTexts(file_name, source);
    defer freeTexts(texts);
    errdefer for (texts) |text| std.debug.print("reported:\n{s}\n", .{text});
    try std.testing.expectEqual(@as(usize, 1), texts.len);
    for (parts) |part| try std.testing.expect(std.mem.find(u8, texts[0], part) != null);
}

test "issue 14022: an annotated function forwards the requirements about two records" {
    try std.testing.expectEqual(@as(usize, 0), try checkErrors("Ann.roc",
        \\both : { id : Str, ..r }, { key : Str, ..r } -> Bool where [r.is_eq : r, r -> Bool]
        \\both = |a, b| a == a and b == b
        \\
        \\forward : { id : Str, ..r }, { key : Str, ..r } -> Bool where [r.is_eq : r, r -> Bool]
        \\forward = |a, b| both(a, b)
        \\
        \\x = forward({ id: "a", name: "x" }, { key: "b", name: "x" })
        \\main! = |_args| Ok({})
        \\
    ));
}

test "issue 14022: an unannotated function forwards the requirements about two records" {
    try std.testing.expectEqual(@as(usize, 0), try checkErrors("Unann.roc",
        \\both : { id : Str, ..r }, { key : Str, ..r } -> Bool where [r.is_eq : r, r -> Bool]
        \\both = |a, b| a == a and b == b
        \\
        \\forward = |a, b| both(a, b)
        \\
        \\x = forward({ id: "a", name: "x" }, { key: "b", name: "x" })
        \\main! = |_args| Ok({})
        \\
    ));
}

test "issue 14022: two records of one shape keep one requirement each" {
    try std.testing.expectEqual(@as(usize, 0), try checkErrors("One.roc",
        \\same : { id : Str, ..r }, { id : Str, ..r } -> Bool where [r.is_eq : r, r -> Bool]
        \\same = |a, b| a == b
        \\
        \\forward : { id : Str, ..r }, { id : Str, ..r } -> Bool where [r.is_eq : r, r -> Bool]
        \\forward = |a, b| same(a, b)
        \\
        \\x = forward({ id: "a", name: "x" }, { id: "a", name: "x" })
        \\main! = |_args| Ok({})
        \\
    ));
}

test "issue 14022: a forwarding function can be forwarded" {
    try std.testing.expectEqual(@as(usize, 0), try checkErrors("Twice.roc",
        \\both : { id : Str, ..r }, { key : Str, ..r } -> Bool where [r.is_eq : r, r -> Bool]
        \\both = |a, b| a == a and b == b
        \\
        \\inner = |a, b| both(a, b)
        \\
        \\forward : { id : Str, ..r }, { key : Str, ..r } -> Bool where [r.is_eq : r, r -> Bool]
        \\forward = |a, b| inner(a, b)
        \\
        \\x = forward({ id: "a", name: "x" }, { key: "b", name: "x" })
        \\main! = |_args| Ok({})
        \\
    ));
}

test "issue 14022: an unannotated function forwards an encoder and a parser requirement" {
    try std.testing.expectEqual(@as(usize, 0), try checkErrors("Codec.roc",
        \\create : { id : Str, ..new }, { ..new } -> Str where [new.Json.Encodable([])]
        \\create = |row, new| "${row.id} ${Json.to_str(new)}"
        \\
        \\read : { id : Str, ..new }, Str -> Try({ ..new }, [InvalidJson(Str)]) where [new.Json.Parseable([InvalidJson(Str)])]
        \\read = |_row, text| Json.parse(text)
        \\
        \\forward = |row, new| create(row, new)
        \\
        \\forward_read = |row, text| read(row, text)
        \\
        \\row = { id: "a", name: "x" }
        \\
        \\x = forward(row, { name: "y" })
        \\
        \\y = forward_read(row, "{\"name\":\"z\"}")
        \\main! = |_args| Ok({})
        \\
    ));
}

test "issue 14022: an annotation that does not state a codec requirement is reported" {
    try expectOneError("NoCodec.roc",
        \\encode : { id : Str, ..r } -> Str where [r.Json.Encodable([])]
        \\encode = |r| Json.to_str(r)
        \\
        \\forward : { id : Str, ..r } -> Str
        \\forward = |r| encode(r)
        \\
        \\main! = |_args| Ok({})
        \\
    , &.{ "missing method", "encoder_for", "{ id: Str, ..r }" });
}

test "issue 14022: a record whose type lacks the forwarded method is reported at the call" {
    try expectOneError("NoMethod.roc",
        \\both : { id : Str, ..r }, { key : Str, ..r } -> Bool where [r.ready : r -> Bool]
        \\both = |a, b| a.ready() and b.ready()
        \\
        \\forward = |a, b| both(a, b)
        \\
        \\Ready := { id : Str, name : Str }.{
        \\    ready : Ready -> Bool
        \\    ready = |_| True
        \\}
        \\
        \\first : Ready
        \\first = { id: "a", name: "x" }
        \\
        \\x = forward(first, { key: "b", name: "x" })
        \\main! = |_args| Ok({})
        \\
    , &.{ "ready", "{ key: Str, name: Str }" });
}

test "issue 14022: a forwarded record with another rest is reported" {
    try expectOneError("OtherRest.roc",
        \\both : { id : Str, ..r }, { key : Str, ..r } -> Bool where [r.is_eq : r, r -> Bool]
        \\both = |a, b| a == a and b == b
        \\
        \\forward = |a, b| both(a, b)
        \\
        \\x = forward({ id: "a", name: "x" }, { key: "b", nme: "x" })
        \\main! = |_args| Ok({})
        \\
    , &.{"nme"});
}

test "issue 14022: each forwarded record is its own nominal type" {
    try std.testing.expectEqual(@as(usize, 0), try checkErrors("Nominal.roc",
        \\both : { id : Str, ..r }, { key : Str, ..r } -> Bool where [r.is_eq : r, r -> Bool]
        \\both = |a, b| a == a and b == b
        \\
        \\A := { id : Str, name : Str }.{
        \\    is_eq : A, A -> Bool
        \\    is_eq = |_, _| True
        \\}
        \\
        \\B := { key : Str, name : Str }.{
        \\    is_eq : B, B -> Bool
        \\    is_eq = |_, _| True
        \\}
        \\
        \\forward = |a, b| both(a, b)
        \\
        \\first : A
        \\first = { id: "a", name: "x" }
        \\
        \\second : B
        \\second = { key: "b", name: "x" }
        \\
        \\x = forward(first, second)
        \\main! = |_args| Ok({})
        \\
    ));
}

test "issue 14022: two records of one shape can be two nominal types" {
    try std.testing.expectEqual(@as(usize, 0), try checkErrors("Twins.roc",
        \\A := { id : Str, name : Str }.{
        \\    is_eq : A, A -> Bool
        \\    is_eq = |_, _| False
        \\}
        \\
        \\B := { id : Str, name : Str }.{
        \\    is_eq : B, B -> Bool
        \\    is_eq = |_, _| True
        \\}
        \\
        \\both : { id : Str, ..r }, { id : Str, ..r } -> Bool where [r.is_eq : r, r -> Bool]
        \\both = |a, b| a == a and b == b
        \\
        \\forward = |a, b| both(a, b)
        \\
        \\first : A
        \\first = { id: "a", name: "x" }
        \\
        \\second : B
        \\second = { id: "b", name: "x" }
        \\
        \\x = (both(first, second), forward(first, second))
        \\main! = |_args| Ok({})
        \\
    ));
}

test "issue 14022: an argument with a function inside is still checked against the requirement" {
    // The boundary of the inner function comes before the call relates its
    // argument, so the callee's row holds the requirement at that time.
    try std.testing.expectEqual(@as(usize, 1), try checkErrors("Inner.roc",
        \\encode : { id : Str, ..r } -> Str where [r.Encoding.Json.Encodable([])]
        \\encode = |r| Encoding.Json.to_str(r)
        \\
        \\x = encode({ id: "a", f: |n| Str.concat(n, "b") })
        \\main! = |_args| Ok({})
        \\
    ));
}

test "issue 14022: a comparison can make two annotated records one type" {
    // After `a == b` both requirements are about one type. Each relation
    // keeps the requirement that answered it.
    try std.testing.expectEqual(@as(usize, 0), try checkErrors("Joined.roc",
        \\both : { id : Str, ..r }, { id : Str, ..r } -> Bool where [r.is_eq : r, r -> Bool]
        \\both = |a, b| a == a and b == b
        \\
        \\forward : { id : Str, ..r }, { id : Str, ..r } -> (Bool, Bool) where [r.is_eq : r, r -> Bool]
        \\forward = |a, b| {
        \\    each = both(a, b)
        \\    (each, a == b)
        \\}
        \\
        \\x = forward({ id: "a", name: "x" }, { id: "b", name: "x" })
        \\main! = |_args| Ok({})
        \\
    ));
}

test "issue 14022: a local function captures the first record and takes the second" {
    try std.testing.expectEqual(@as(usize, 0), try checkErrors("Captured.roc",
        \\both : { id : Str, ..r }, { key : Str, ..r } -> Bool where [r.is_eq : r, r -> Bool]
        \\both = |a, b| a == a and b == b
        \\
        \\f : { id : Str, ..r }, { key : Str, ..r } -> Bool where [r.is_eq : r, r -> Bool]
        \\f = |a, b| {
        \\    g = |x| both(a, x)
        \\    g(b)
        \\}
        \\
        \\x = f({ id: "a", name: "x" }, { key: "b", name: "x" })
        \\main! = |_args| Ok({})
        \\
    ));
}

test "issue 14022: a local function captures the second record and takes the first" {
    try std.testing.expectEqual(@as(usize, 0), try checkErrors("CapturedSecond.roc",
        \\both : { id : Str, ..r }, { key : Str, ..r } -> Bool where [r.is_eq : r, r -> Bool]
        \\both = |a, b| a == a and b == b
        \\
        \\f : { id : Str, ..r }, { key : Str, ..r } -> Bool where [r.is_eq : r, r -> Bool]
        \\f = |a, b| {
        \\    g = |x| both(x, b)
        \\    g(a)
        \\}
        \\
        \\x = f({ id: "a", name: "x" }, { key: "b", name: "x" })
        \\main! = |_args| Ok({})
        \\
    ));
}

test "issue 14022: a local function that captures a record and is never called is reported" {
    try expectOneError("Unused.roc",
        \\both : { id : Str, ..r }, { key : Str, ..r } -> Bool where [r.is_eq : r, r -> Bool]
        \\both = |a, b| a == a and b == b
        \\
        \\f : { id : Str, ..r }, { key : Str, ..r } -> Bool where [r.is_eq : r, r -> Bool]
        \\f = |a, b| {
        \\    g = |x| both(a, x)
        \\    a == a and b == b
        \\}
        \\
        \\x = f({ id: "a", name: "x" }, { key: "b", name: "x" })
        \\main! = |_args| Ok({})
        \\
    , &.{ "missing method", "is_eq" });
}

test "issue 14022: a local function that captures a record and gets another record is reported" {
    // The call does not relate `x` to `b`: the call is a mismatch, and the
    // requirement on `x` has no statement to answer it.
    const texts = try checkErrorTexts("OtherValue.roc",
        \\both : { id : Str, ..r }, { key : Str, ..r } -> Bool where [r.is_eq : r, r -> Bool]
        \\both = |a, b| a == a and b == b
        \\
        \\f : { id : Str, ..r }, { key : Str, ..r } -> Bool where [r.is_eq : r, r -> Bool]
        \\f = |a, b| {
        \\    g = |x| both(a, x)
        \\    g({ key: "k", name: "n" })
        \\}
        \\
        \\x = f({ id: "a", name: "x" }, { key: "b", name: "x" })
        \\main! = |_args| Ok({})
        \\
    );
    defer freeTexts(texts);
    errdefer for (texts) |text| std.debug.print("reported:\n{s}\n", .{text});
    try std.testing.expectEqual(@as(usize, 2), texts.len);
    var mismatches: usize = 0;
    var missing: usize = 0;
    for (texts) |text| {
        if (std.mem.find(u8, text, "type mismatch") != null) mismatches += 1;
        if (std.mem.find(u8, text, "missing method") != null) missing += 1;
    }
    try std.testing.expectEqual(@as(usize, 1), mismatches);
    try std.testing.expectEqual(@as(usize, 1), missing);
}

test "issue 14022: a captured record does not delay a method the annotation does not state" {
    // `other` requires `ready` of both records, and `f` states none.
    const texts = try checkErrorTexts("Unstated.roc",
        \\both : { id : Str, ..r }, { key : Str, ..r } -> Bool where [r.is_eq : r, r -> Bool]
        \\both = |a, b| a == a and b == b
        \\
        \\other : { id : Str, ..r }, { key : Str, ..r } -> Bool where [r.ready : r -> Bool]
        \\other = |a, b| a.ready() and b.ready()
        \\
        \\f : { id : Str, ..r }, { key : Str, ..r } -> Bool where [r.is_eq : r, r -> Bool]
        \\f = |a, b| {
        \\    g = |x| other(a, x)
        \\    g(b)
        \\}
        \\
        \\x = f({ id: "a", name: "x" }, { key: "b", name: "x" })
        \\main! = |_args| Ok({})
        \\
    );
    defer freeTexts(texts);
    errdefer for (texts) |text| std.debug.print("reported:\n{s}\n", .{text});
    try std.testing.expectEqual(@as(usize, 2), texts.len);
    for (texts) |text| {
        try std.testing.expect(std.mem.find(u8, text, "missing method") != null);
        try std.testing.expect(std.mem.find(u8, text, "ready") != null);
    }
}
