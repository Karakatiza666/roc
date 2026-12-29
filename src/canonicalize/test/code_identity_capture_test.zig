//! Tests for Code identity calls in a diagrammed `expect` (design.md "Expect
//! Failure Diagrams", "What is captured"). Canonicalization records each
//! identity call in `NodeStore.code_identity_calls` and does not capture its
//! argument, which never runs. Every other call keeps its captures.

const std = @import("std");
const testing = std.testing;

const parse = @import("parse");
const Can = @import("../Can.zig");
const ModuleEnv = @import("../ModuleEnv.zig");
const NodeStore = @import("../NodeStore.zig");
const BuiltinTestContext = @import("BuiltinTestContext.zig").BuiltinTestContext;
const CoreCtx = @import("ctx").CoreCtx;

const Kind = NodeStore.CodeIdentityUse.Kind;

const CaptureTestError = std.mem.Allocator.Error || error{ TestExpectedEqual, TestUnexpectedResult };

/// Canonicalize `source` and compare the anchor text of each captured value,
/// in node order, and the kind of each recorded identity call, in node order.
fn expectIdentityCaptures(source: []const u8, expected_values: []const []const u8, expected_calls: []const Kind) CaptureTestError!void {
    const allocator = testing.allocator;

    var builtin_ctx = try BuiltinTestContext.init(allocator);
    defer builtin_ctx.deinit();

    var env = try ModuleEnv.init(allocator, source);
    defer env.deinit();
    try env.initCIRFields("Test");

    const ast = try parse.file(allocator, &env.common);
    defer ast.deinit();
    try testing.expectEqual(@as(usize, 0), ast.parse_diagnostics.items.len);

    const roc_ctx = CoreCtx.testing(allocator, allocator);
    var context = builtin_ctx.canInitContext();
    context.expect_diagrams = .every;
    var can = try Can.initModule(roc_ctx, &env, ast, context);
    defer can.deinit();
    try can.canonicalizeFile();

    var values = std.ArrayList([]const u8).empty;
    defer values.deinit(allocator);
    for (env.expect_captures.items()) |capture| {
        if (capture.kindOf() != .value) continue;
        try values.append(allocator, source[capture.anchor_start..capture.anchor_end]);
    }
    const calls = env.store.code_identity_calls.items();

    const matches = values.items.len == expected_values.len and calls.len == expected_calls.len and blk: {
        for (values.items, expected_values) |found, expected| {
            if (!std.mem.eql(u8, found, expected)) break :blk false;
        }
        for (calls, expected_calls) |found, expected| {
            if (found.kind != expected) break :blk false;
        }
        break :blk true;
    };
    if (!matches) {
        std.debug.print("captured values:", .{});
        for (values.items) |found| std.debug.print(" \"{s}\"", .{found});
        std.debug.print("\nidentity calls:", .{});
        for (calls) |found| std.debug.print(" {s}", .{@tagName(found.kind)});
        std.debug.print("\n", .{});
        return error.TestUnexpectedResult;
    }
    var previous: u32 = 0;
    for (calls) |found| {
        try testing.expect(found.call > previous);
        previous = found.call;
    }
}

// The six accepted forms

test "the argument of Code.prim is not captured, and the call is" {
    try expectIdentityCaptures(
        \\expect Code.prim(Str.concat) == Code.prim(Str.trim)
    , &.{ "prim", "prim", "==" }, &.{ .prim, .prim });
}

test "the argument of a parenthesized Code.prim is not captured" {
    try expectIdentityCaptures(
        \\expect (Code.prim)(Str.concat) == Code.prim(Str.trim)
    , &.{ "(", "prim", "==" }, &.{ .prim, .prim });
}

test "the argument of a doubly parenthesized Code.prim is not captured" {
    try expectIdentityCaptures(
        \\expect ((Code.prim))(Str.concat) == Code.prim(Str.trim)
    , &.{ "(", "prim", "==" }, &.{ .prim, .prim });
}

test "a value piped into Code.prim is not captured" {
    try expectIdentityCaptures(
        \\expect (Str.concat |> Code.prim) == Code.prim(Str.trim)
    , &.{ "prim", "prim", "==" }, &.{ .prim, .prim });
}

test "a value piped into a parenthesized Code.prim is not captured" {
    try expectIdentityCaptures(
        \\expect (Str.concat |> (Code.prim)) == Code.prim(Str.trim)
    , &.{ "prim", "prim", "==" }, &.{ .prim, .prim });
}

test "a value piped into Code.prim() is not captured" {
    try expectIdentityCaptures(
        \\expect (Str.concat |> Code.prim()) == Code.prim(Str.trim)
    , &.{ "prim", "prim", "==" }, &.{ .prim, .prim });
}

test "a value piped into (Code.prim)() is not captured" {
    try expectIdentityCaptures(
        \\expect (Str.concat |> (Code.prim)()) == Code.prim(Str.trim)
    , &.{ "prim", "prim", "==" }, &.{ .prim, .prim });
}

// Shapes of real expects

test "identity calls inside a list of calls capture the calls and not their arguments" {
    try expectIdentityCaptures(
        \\pick = |_| []
        \\pair = |name, id| (name, id)
        \\
        \\expect pick([pair("a", Code.prim(I64.to_str)), pair("b", Code.prim(U8.to_str))]) == []
    , &.{ "prim", "pair", "prim", "pair", "[", "pick", "==" }, &.{ .prim, .prim });
}

test "the argument of Code.type_id or Code.ty_of is not captured, even when it is a call" {
    try expectIdentityCaptures(
        \\T :: { n : I64 }.{
        \\    p : Code.Proxy(T)
        \\    p = Code.proxy()
        \\}
        \\make = |p| p
        \\
        \\expect Code.type_id(make(T.p)) == Code.type_id(T.p)
        \\
        \\expect Code.ty_of(make(T.p)) == Code.ty_of(T.p)
    , &.{ "type_id", "type_id", "==", "ty_of", "ty_of", "==" }, &.{ .type_id, .type_id, .ty_of, .ty_of });
}

// Calls that are no identity call keep their captures

test "the argument of an ordinary call is captured" {
    try expectIdentityCaptures(
        \\other = |_| 1
        \\
        \\expect other(Str.concat) == 1
    , &.{ "concat", "other", "==" }, &.{});
}

test "a value piped into an ordinary function is captured" {
    try expectIdentityCaptures(
        \\other = |_| 1
        \\
        \\expect (Str.concat |> other) == 1
    , &.{ "concat", "other", "==" }, &.{});
}

test "a pipe into an expression that is no name keeps its captures" {
    try expectIdentityCaptures(
        \\x = 1
        \\c = True
        \\f = |n| n
        \\g = |n| n
        \\
        \\expect (x |> (if c f else g)) == 1
    , &.{ "x", "i", "==" }, &.{});
}

test "a pipe with more arguments captures the piped value before the other arguments" {
    try expectIdentityCaptures(
        \\a = 1
        \\b = 2
        \\f = |x, y| x + y
        \\
        \\expect (a |> f(b)) == 1
    , &.{ "a", "b", "f", "==" }, &.{});
}

test "a call through a type alias of Code is no identity call, so its argument is captured" {
    try expectIdentityCaptures(
        \\C : Code
        \\
        \\expect C.prim(Str.concat) == Code.prim(Str.trim)
    , &.{ "concat", "prim", "prim", "==" }, &.{.prim});
}

test "an identity call with two arguments is not recorded" {
    try expectIdentityCaptures(
        \\expect Code.prim(Str.concat, Str.trim) == Code.prim(Str.trim)
    , &.{ "concat", "trim", "prim", "prim", "==" }, &.{.prim});
}

test "an identity call outside an expect is recorded too" {
    try expectIdentityCaptures(
        \\a = Code.prim(Str.concat)
        \\b = Str.concat |> Code.prim
        \\c = (Code.prim)(Str.concat)
    , &.{}, &.{ .prim, .prim, .prim });
}
