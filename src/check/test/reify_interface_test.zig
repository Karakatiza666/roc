//! An importer reads an imported intrinsic and the reify-only facts of an
//! imported module only through what the module published (design.md
//! "Reify-Only Definitions"). `TestEnv.initWithImport` hides everything else
//! of the import while the importer's interface and bodies are checked, so a
//! read of the import's own `ModuleEnv` in those parts fails here.

const std = @import("std");
const testing = std.testing;
const TestEnv = @import("TestEnv.zig");

/// A module with an intrinsic, a type whose method is an intrinsic, and a
/// helper that only reified code can use.
const text_source =
    \\Text :: [].{
    \\    is_email : Str -> Bool
    \\
    \\    T := { n : U64 }.{
    \\        now : T -> Bool
    \\    }
    \\
    \\    hot : Str -> Bool
    \\    hot = |s| Text.is_email(s)
    \\}
;

fn checkAgainstText(comptime importer: []const u8, comptime body: fn (*TestEnv) TestEnv.TestEnvError!void) TestEnv.TestEnvError!void {
    var text_env = try TestEnv.init("Text", text_source);
    defer text_env.deinit();
    try text_env.assertNoErrors();

    var app_env = try TestEnv.initWithImport("App", "import Text\n\n" ++ importer, "Text", &text_env);
    defer app_env.deinit();
    try body(&app_env);
}

fn expectNoErrors(env: *TestEnv) TestEnv.TestEnvError!void {
    try env.assertNoErrors();
}

test "reify interface: an imported intrinsic named inside a Code argument is described" {
    try checkAgainstText(
        \\describe : Code(Str -> Bool) -> U64
        \\describe = |_c| 1
        \\
        \\a : U64
        \\a = describe(|s| Text.is_email(s))
    , expectNoErrors);
}

test "reify interface: an imported intrinsic called by a top-level constant is refused, with the intrinsic's exported place" {
    try checkAgainstText(
        \\b : Bool
        \\b = Text.is_email("x")
    , struct {
        fn run(env: *TestEnv) TestEnv.TestEnvError!void {
            try env.assertOneTypeProblemMsgContains("Exists Only in Reified Code", "Text.is_email is an intrinsic at");
            try env.assertOneTypeProblemMsgContains("Exists Only in Reified Code", ":2:5");
        }
    }.run);
}

test "reify interface: a dispatch in a described lambda selects an imported intrinsic method" {
    try checkAgainstText(
        \\describe : Code(Text.T -> Bool) -> U64
        \\describe = |_c| 1
        \\
        \\c : U64
        \\c = describe(|t| t.now())
    , expectNoErrors);
}

test "reify interface: Code.type_id of an imported type and an imported function named as a Code argument" {
    try checkAgainstText(
        \\describe : Code(Str -> Bool) -> U64
        \\describe = |_c| 1
        \\
        \\p : Code.Proxy(Text.T)
        \\p = Code.proxy()
        \\
        \\same : Bool
        \\same = Code.type_id(p) == Code.type_id(p)
        \\
        \\d : U64
        \\d = describe(Text.is_email)
    , expectNoErrors);
}

test "reify interface: a run-time call of an imported reify-only helper reports the helper's exported chain" {
    try checkAgainstText(
        \\e : Bool
        \\e = Text.hot("x")
    , struct {
        fn run(env: *TestEnv) TestEnv.TestEnvError!void {
            try env.assertOneTypeProblemMsgContains("Exists Only in Reified Code", "Text.hot calls Text.is_email at");
            try env.assertOneTypeProblemMsgContains("Exists Only in Reified Code", ":9:15");
            try env.assertOneTypeProblemMsgContains("Exists Only in Reified Code", "Text.is_email is an intrinsic at");
        }
    }.run);
}

test "reify interface: an associated lookup of an imported intrinsic method is refused when it runs" {
    try checkAgainstText(
        \\Clock : Text.T
        \\
        \\b : Bool
        \\b = Clock.now({ n: 1 })
    , struct {
        fn run(env: *TestEnv) TestEnv.TestEnvError!void {
            try env.assertOneTypeProblemMsgContains("Exists Only in Reified Code", "Text.T.now is an intrinsic at");
            try env.assertOneTypeProblemMsgContains("Exists Only in Reified Code", ":5:9");
        }
    }.run);
}

fn checkingDigest(source: []const u8) TestEnv.TestEnvError![32]u8 {
    var env = try TestEnv.init("Text", source);
    defer env.deinit();
    try env.assertNoErrors();
    try testing.expect(env.module_env.checking_dependency.published);
    return env.module_env.checking_dependency.digest;
}

test "reify interface: the checking dependency digest covers an intrinsic's place and the reify-only bit" {
    const original = try checkingDigest(text_source);
    try testing.expectEqualSlices(u8, &original, &try checkingDigest(text_source));

    const moved = try std.mem.replaceOwned(u8, testing.allocator, text_source, "    is_email : Str -> Bool\n", "    # moved down one line\n    is_email : Str -> Bool\n");
    defer testing.allocator.free(moved);
    try testing.expect(!std.mem.eql(u8, moved, text_source));
    try testing.expect(!std.mem.eql(u8, &original, &try checkingDigest(moved)));

    const plain = try std.mem.replaceOwned(u8, testing.allocator, text_source, "hot = |s| Text.is_email(s)", "hot = |s| Str.is_empty(s)");
    defer testing.allocator.free(plain);
    try testing.expect(!std.mem.eql(u8, plain, text_source));
    try testing.expect(!std.mem.eql(u8, &original, &try checkingDigest(plain)));
}
