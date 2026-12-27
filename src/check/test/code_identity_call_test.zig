//! Checking reads the Code identity calls that canonicalization recorded
//! (`NodeStore.code_identity_calls`, design.md "Code Reification"). Each
//! accepted form is checked as a definition, in a diagrammed `expect` and in
//! a statement of an `expect` block. A call through a type alias of `Code`
//! is refused with `identity_through_alias`, and any other use of an
//! identity intrinsic that is no call with `identity_not_called`.

const std = @import("std");
const testing = std.testing;
const TestEnv = @import("TestEnv.zig");

/// Each accepted form, as an expression of type `Code.PrimId`.
const accepted_forms = [_][]const u8{
    "Code.prim(Str.concat)",
    "(Code.prim)(Str.concat)",
    "((Code.prim))(Str.concat)",
    "(Str.concat |> Code.prim)",
    "(Str.concat |> (Code.prim))",
    "(Str.concat |> Code.prim())",
    "(Str.concat |> (Code.prim)())",
};

fn expectAcceptedSource(source: []const u8, identity_calls: usize) TestEnv.TestEnvError!void {
    var test_env = try TestEnv.init("Test", source);
    defer test_env.deinit();
    try test_env.assertNoErrors();
    try testing.expectEqual(identity_calls, test_env.module_env.store.codeIdentityUses().len);
    try testing.expectEqual(identity_calls, test_env.module_env.store.code_identity_calls.items().len);
}

fn expectTitles(source: []const u8, titles: []const []const u8) TestEnv.TestEnvError!void {
    var test_env = try TestEnv.init("Test", source);
    defer test_env.deinit();
    try test_env.assertTypeErrorTitles(titles);
}

test "each identity call form is accepted as a definition" {
    inline for (accepted_forms) |form| {
        try expectAcceptedSource("a : Code.PrimId\na = " ++ form ++ "\n", 1);
    }
}

test "each identity call form is accepted in a diagrammed expect" {
    inline for (accepted_forms) |form| {
        try expectAcceptedSource("expect " ++ form ++ " == Code.prim(Str.trim)\n", 2);
    }
}

test "each identity call form is accepted in a statement of an expect block" {
    inline for (accepted_forms) |form| {
        try expectAcceptedSource("expect {\n    a = " ++ form ++ "\n    a == Code.prim(Str.trim)\n}\n", 2);
    }
}

test "Code.type_id and Code.ty_of of a call are accepted in a diagrammed expect" {
    try expectAcceptedSource(
        \\T :: { n : I64 }.{
        \\    p : Code.Proxy(T)
        \\    p = Code.proxy()
        \\}
        \\make : Code.Proxy(T) -> Code.Proxy(T)
        \\make = |p| p
        \\
        \\expect Code.type_id(make(T.p)) == Code.type_id(T.p)
        \\
        \\expect Code.ty_of(make(T.p)) == Code.ty_of(T.p)
    , 4);
}

test "a call through a local type alias of Code is refused at the callee" {
    try expectTitles(
        \\C : Code
        \\
        \\a : Code.PrimId
        \\a = C.prim(Str.concat)
    , &.{"Name Code Directly"});
}

test "a value piped into a local type alias of Code is refused" {
    try expectTitles(
        \\C : Code
        \\
        \\a : Code.PrimId
        \\a = Str.concat |> C.prim
    , &.{"Name Code Directly"});
}

test "a call through a local type alias of Code is refused in a diagrammed expect" {
    try expectTitles(
        \\C : Code
        \\
        \\expect C.prim(Str.concat) == Code.prim(Str.trim)
    , &.{"Name Code Directly"});
}

test "a call through an imported type alias of Code is refused" {
    var lib_env = try TestEnv.init("Lib",
        \\Lib :: [].{
        \\    C : Code
        \\}
    );
    defer lib_env.deinit();
    try lib_env.assertNoErrors();

    var app_env = try TestEnv.initWithImport("App",
        \\import Lib
        \\
        \\a : Code.PrimId
        \\a = Lib.C.prim(Str.concat)
        \\
        \\expect (Str.concat |> Lib.C.prim) == Code.prim(Str.trim)
    , "Lib", &lib_env);
    defer app_env.deinit();
    try app_env.assertTypeErrorTitles(&.{ "Name Code Directly", "Name Code Directly" });
}

test "an identity intrinsic used as a value is refused" {
    try expectTitles(
        \\C : Code
        \\
        \\a = [Str.concat].map(Code.prim)
        \\
        \\g = Code.prim
        \\
        \\b = [Str.concat].map(C.prim)
    , &.{ "Call This Function", "Call This Function", "Call This Function" });
}

test "an identity call with two arguments is checked as an ordinary call and reports its arity" {
    try expectTitles(
        \\a = Code.prim(Str.concat, Str.trim)
    , &.{"Too Many Args"});
}
