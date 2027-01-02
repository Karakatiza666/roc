//! The reifier's description of `continue`: the `Continue` terminator (N11f)
//! with the next slots as they stand, which in a loop over an iterator is the
//! `rest` of the step. Each case only builds descriptions. It does not run the
//! described function.

const std = @import("std");
const reifier_test = @import("code_reifier_test.zig");

const Staged = reifier_test.Staged;
const expectSameNormalForm = reifier_test.expectSameNormalForm;
const expectOtherNormalForm = reifier_test.expectOtherNormalForm;
const expectSameLawfulOnly = reifier_test.expectSameLawfulOnly;

/// `wobble`, which adds the elements of `input` in a loop over `iterable`
/// whose turn is `turn`.
fn summing(comptime iterable: []const u8, comptime turn: []const u8) []const u8 {
    return "wobble : List(U64) -> U64\n" ++
        "wobble = |input| {\n" ++
        "    var $t = 0\n" ++
        "    for x in " ++ iterable ++ " {\n" ++
        turn ++ "\n" ++
        "    }\n" ++
        "    $t\n" ++
        "}\n";
}

const skip_four =
    \\        if x == 4 {
    \\            continue
    \\        }
    \\        $t = $t + x
;

const add_unless_four =
    \\        $t = if x == 4 $t else $t + x
;

const kept = "input.iter().keep_if(|y| y > 2)";

test "L3 M6: `continue` after an update in one branch is one update to the `if`" {
    try expectSameNormalForm(summing("input",
        \\        if x > 5 {
        \\            $t = $t + 1
        \\            continue
        \\        }
        \\        $t = $t + x
    ), summing("input",
        \\        $t = if x > 5 $t + 1 else $t + x
    ));
}

test "L3 M6: `if c { continue }; rest` is `rest` in the `else`" {
    try expectSameNormalForm(summing("input", skip_four), summing("input",
        \\        if x == 4 {
        \\            continue
        \\        } else {
        \\            $t = $t + x
        \\        }
    ));
}

/// `wobble`, which counts the odd numbers up to `input` in a `while` whose
/// turn is `count` after the counter's update.
fn counting(comptime count: []const u8) []const u8 {
    return "wobble : U64 -> U64\n" ++
        "wobble = |input| {\n" ++
        "    var $n = 0\n" ++
        "    var $odds = 0\n" ++
        "    while $n < input {\n" ++
        "        $n = $n + 1\n" ++
        count ++ "\n" ++
        "    }\n" ++
        "    $odds\n" ++
        "}\n";
}

test "L3 M6: a `while` with a `continue` is the `while` with the update under the `if`" {
    try expectSameNormalForm(counting(
        \\        if $n % 2 == 0 {
        \\            continue
        \\        }
        \\        $odds = $odds + 1
    ), counting(
        \\        $odds = if $n % 2 == 0 $odds else $odds + 1
    ));
}

// The `Continue` of the turn passes the `rest` of the step. A `continue` that
// passes the iterator of the turn reads one item without end.
test "L3 M6: `continue` in a loop over an iterator passes the rest" {
    try expectSameNormalForm(summing(kept, skip_four), summing(kept, add_unless_four));
}

test "L3 M6: `continue` in `for x in input.iter()` is the `continue` in `for x in input`" {
    try expectSameNormalForm(summing("input.iter()", skip_four), summing("input", skip_four));
}

test "L3 M6: `continue` as the value of a `match` arm skips the rest of the turn" {
    try expectSameNormalForm(summing("input",
        \\        y = match x {
        \\            4 => continue
        \\            _ => x
        \\        }
        \\        $t = $t + y
    ), summing("input",
        \\        match x {
        \\            4 => {}
        \\            _ => {
        \\                $t = $t + x
        \\            }
        \\        }
    ));
}

test "L3 M10: a filter written with `continue` is List.keep_if" {
    try expectSameLawfulOnly(
        \\wobble : List(U64) -> List(U64)
        \\wobble = |input| {
        \\    var $out = []
        \\    for x in input {
        \\        if x > 3 {
        \\            $out = $out.append(x)
        \\        } else {
        \\            continue
        \\        }
        \\    }
        \\    $out
        \\}
    ,
        \\wobble : List(U64) -> List(U64)
        \\wobble = |input| input.keep_if(|x| x > 3)
    );
}

test "a `continue` ends its arm with the slots as they stand" {
    const staged = try Staged.createRunning(std.testing.allocator, summing("input", skip_four), "");
    defer staged.destroy();

    try staged.expectDump(
        \\row r0 (List(U64)) -> U64
        \\  n0 = 0 : U64
        \\  n3 = for_list(p0, n0) : U64 !spec
        \\    body (s3.0: U64, s3.1: U64, s3.2: U64)
        \\      n2 = switch s3.1 : U64 !spec
        \\        arm 4
        \\          value s3.2
        \\        default
        \\          n1 = Num.U64.plus(s3.2, s3.1) : U64 !spec
        \\          value n1
        \\      continue n2
        \\  value n3
        \\
    );
}

test "L3 M6: a `continue` after an update does not skip that update" {
    try expectOtherNormalForm(summing("input", skip_four), summing("input",
        \\        $t = $t + x
        \\        if x == 4 {
        \\            continue
        \\        }
    ));
}

/// `wobble`, whose inner `while` runs `exit` in its condition.
fn exitingCondition(comptime exit: []const u8) []const u8 {
    return "wobble : List(U64) -> U64\n" ++
        "wobble = |input| {\n" ++
        "    var $sum = 0\n" ++
        "    for x in input {\n" ++
        "        var $i = 0\n" ++
        "        while {\n" ++
        "            if x == 4 {\n" ++
        "                " ++ exit ++ "\n" ++
        "            }\n" ++
        "            $i < x\n" ++
        "        } {\n" ++
        "            $sum = $sum + $i\n" ++
        "            $i = $i + 1\n" ++
        "        }\n" ++
        "    }\n" ++
        "    $sum\n" ++
        "}\n";
}

fn expectRefusedCondition(comptime exit: []const u8) reifier_test.TestError!void {
    const staged = try Staged.createRunning(std.testing.allocator, exitingCondition(exit), "");
    defer staged.destroy();

    try staged.expectRejected("a break or continue in a while condition");
}

test "a `continue` in a `while` condition is refused" {
    try expectRefusedCondition("continue");
}

test "a `break` in a `while` condition is refused" {
    try expectRefusedCondition("break");
}
