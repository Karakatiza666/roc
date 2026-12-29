//! Tests for field access through nested nominal types (design.md
//! "Uncommitted Record Tails", the fork difference that cites upstream RFC
//! roc-lang/roc#14884): a use's open row lifts through a chain of nominal
//! backings to the first record, and the value keeps the outer nominal type.
//! A construction's row still lifts one level only; upstream's tests "record
//! literal does not lift through a newtype chain" and its tag twin in
//! type_checking_integration.zig pin that side. Each case below pins an
//! accepted side and a refused side.

const TestEnv = @import("./TestEnv.zig");

const decls =
    \\Member := { name : Str, seats : U16 }
    \\Linked(row) := row
    \\
;

fn expectAccepted(comptime source: []const u8) TestEnv.TestEnvError!void {
    var test_env = try TestEnv.init("Test", decls ++ source);
    defer test_env.deinit();
    try test_env.assertNoErrors();
}

fn expectChainRefused(comptime source: []const u8, comptime message: []const u8) TestEnv.TestEnvError!void {
    var test_env = try TestEnv.init("Test", decls ++ source);
    defer test_env.deinit();
    try test_env.assertOneTypeProblemMsgContains("Type Mismatch", message);
}

fn expectRefused(comptime source: []const u8) TestEnv.TestEnvError!void {
    var test_env = try TestEnv.init("Test", decls ++ source);
    defer test_env.deinit();
    try test_env.assertOneTypeError("Type Mismatch");
}

// Field access

test "nested nominal: a field access reads through one nominal step" {
    try expectAccepted(
        \\name_of : Linked(Member) -> Str
        \\name_of = |l| l.name
    );
}

test "nested nominal: a field access reads through two nominal steps" {
    try expectAccepted(
        \\name_of : Linked(Linked(Member)) -> Str
        \\name_of = |l| l.name
    );
}

test "nested nominal: a chain that ends in U8 is refused and the report names where it stops" {
    try expectChainRefused(
        \\name_of : Linked(U8) -> Str
        \\name_of = |l| l.name
    , "that chain stops inside");
}

test "nested nominal: a chain of two steps that ends in U8 is refused" {
    try expectChainRefused(
        \\name_of : Linked(Linked(U8)) -> Str
        \\name_of = |l| l.name
    , "that chain stops inside");
}

test "nested nominal: a chain that ends in a type variable is refused" {
    try expectChainRefused(
        \\name_of : Linked(Linked(r)) -> Str
        \\name_of = |l| l.name
    , "at a type variable");
}

test "nested nominal: a chain that ends in a tag union is refused" {
    try expectChainRefused(
        \\name_of : Linked(Linked([A, B])) -> Str
        \\name_of = |l| l.name
    , "at a type that is not a record");
}

test "nested nominal: a nominal over a type variable has no chain and keeps the plain report" {
    var test_env = try TestEnv.init("Test", decls ++
        \\name_of : Linked(r) -> Str
        \\name_of = |l| l.name
    );
    defer test_env.deinit();
    try test_env.assertOneTypeProblemMsgContains("Type Mismatch", "This is not a record");
}

// An open record parameter

test "nested nominal: a function that reads a field takes a chain" {
    try expectAccepted(
        \\get_name = |r| r.name
        \\
        \\name_of : Linked(Member) -> Str
        \\name_of = |l| get_name(l)
    );
}

test "nested nominal: a function that reads a field refuses a chain that ends in U8" {
    try expectChainRefused(
        \\get_name = |r| r.name
        \\
        \\name_of : Linked(U8) -> Str
        \\name_of = |l| get_name(l)
    , "that chain stops inside");
}

// Record patterns

test "nested nominal: a record pattern with .. takes a chain" {
    try expectAccepted(
        \\name_of : Linked(Member) -> Str
        \\name_of = |{ name, .. }| name
    );
}

test "nested nominal: a record pattern without .. lifts one level only" {
    try expectRefused(
        \\name_of : Linked(Member) -> Str
        \\name_of = |{ name, seats: _ }| name
    );
}

// Record update

test "nested nominal: a record update through one step keeps the outer type" {
    var test_env = try TestEnv.init("Test", decls ++
        \\rename : Linked(Member), Str -> Linked(Member)
        \\rename = |l, n| { ..l, name: n }
    );
    defer test_env.deinit();
    try test_env.assertNoErrors();
    try test_env.assertDefType("rename", "Linked(Member), Str -> Linked(Member)");
}

test "nested nominal: a record update through two steps keeps the outer type" {
    var test_env = try TestEnv.init("Test", decls ++
        \\rename : Linked(Linked(Member)), Str -> Linked(Linked(Member))
        \\rename = |l, n| { ..l, name: n }
    );
    defer test_env.deinit();
    try test_env.assertNoErrors();
    try test_env.assertDefType("rename", "Linked(Linked(Member)), Str -> Linked(Linked(Member))");
}

test "nested nominal: a record update of a field the inner record does not have is refused" {
    try expectRefused(
        \\rename : Linked(Member), Str -> Linked(Member)
        \\rename = |l, n| { ..l, title: n }
    );
}

// Aliases: an alias is transparent at each step of a chain

test "nested nominal: a chain that ends in an alias of a record is read through" {
    try expectAccepted(
        \\Site : { name : Str }
        \\
        \\name_of : Linked(Site) -> Str
        \\name_of = |l| l.name
    );
}

test "nested nominal: a chain of two steps that ends in an alias of a record is read through" {
    try expectAccepted(
        \\Site : { name : Str }
        \\
        \\name_of : Linked(Linked(Site)) -> Str
        \\name_of = |l| l.name
    );
}

test "nested nominal: an alias in the middle of a chain is read through" {
    try expectAccepted(
        \\Site : { name : Str }
        \\Inner : Linked(Site)
        \\
        \\name_of : Linked(Inner) -> Str
        \\name_of = |l| l.name
    );
}

test "nested nominal: an alias of a nominal step is read through" {
    try expectAccepted(
        \\Seat : Member
        \\
        \\name_of : Linked(Seat) -> Str
        \\name_of = |l| l.name
    );
}

test "nested nominal: an alias of the outer type is read through" {
    try expectAccepted(
        \\Site : { name : Str }
        \\Outer : Linked(Linked(Site))
        \\
        \\name_of : Outer -> Str
        \\name_of = |l| l.name
    );
}

test "nested nominal: a record pattern with .. and a record update read through an alias at the end" {
    var test_env = try TestEnv.init("Test", decls ++
        \\Site : { name : Str, seats : U16 }
        \\
        \\seats_of : Linked(Linked(Site)) -> U16
        \\seats_of = |{ seats, .. }| seats
        \\
        \\rename : Linked(Site), Str -> Linked(Site)
        \\rename = |l, n| { ..l, name: n }
    );
    defer test_env.deinit();
    try test_env.assertNoErrors();
    try test_env.assertDefType("rename", "Linked(Site), Str -> Linked(Site)");
}

test "nested nominal: a nominal over an alias of U8 is refused and the report names where it stops" {
    try expectChainRefused(
        \\Count : U8
        \\
        \\name_of : Linked(Count) -> Str
        \\name_of = |l| l.name
    , "that chain stops inside");
}

test "nested nominal: a chain that ends in an alias of U8 is refused" {
    try expectChainRefused(
        \\Count : U8
        \\
        \\name_of : Linked(Linked(Count)) -> Str
        \\name_of = |l| l.name
    , "that chain stops inside");
}

test "nested nominal: a chain that ends in an alias of a tag union is refused" {
    try expectChainRefused(
        \\Pick : [A, B]
        \\
        \\name_of : Linked(Linked(Pick)) -> Str
        \\name_of = |l| l.name
    , "at a type that is not a record");
}

test "nested nominal: a record literal lifts one level to a nominal over an alias of a record" {
    try expectAccepted(
        \\Site : { name : Str }
        \\
        \\make : Str -> Linked(Site)
        \\make = |n| { name: n }
    );
}

test "nested nominal: a record literal lifts one level only through an alias in the middle" {
    try expectRefused(
        \\Site : { name : Str }
        \\Inner : Linked(Site)
        \\
        \\make : Str -> Linked(Inner)
        \\make = |n| { name: n }
    );
}

// Opaque steps

test "nested nominal: an opaque step of another module stops the chain" {
    var opq_env = try TestEnv.init("Opq",
        \\Opq :: { id : Str, name : Str }.{
        \\    mk : Str -> Opq
        \\    mk = |n| { id: "1", name: n }
        \\}
    );
    defer opq_env.deinit();
    try opq_env.assertNoErrors();

    var test_env = try TestEnv.initWithImport("Test",
        \\import Opq
        \\
        \\Linked(row) := row
        \\
        \\name_of : Linked(Opq) -> Str
        \\name_of = |l| l.name
    , "Opq", &opq_env);
    defer test_env.deinit();
    try test_env.assertOneTypeProblemMsgContains("Type Mismatch", "whose fields can't be read here");
}

test "nested nominal: an opaque step in its own module is read through" {
    try expectAccepted(
        \\Own :: { id : Str, name : Str }
        \\
        \\name_of : Linked(Own) -> Str
        \\name_of = |l| l.name
    );
}

// Methods are found on the outer type only

test "nested nominal: a method on the outer type named like an inner field" {
    var test_env = try TestEnv.init("Test",
        \\Member := { name : Str, seats : U16 }
        \\Linked(row) := row.{
        \\    name : Linked(row) -> Str
        \\    name = |_l| "method"
        \\}
        \\
        \\both : Linked(Member) -> (Str, Str)
        \\both = |l| (l.name, l.name())
    );
    defer test_env.deinit();
    try test_env.assertNoErrors();
}

test "nested nominal: a method of the inner type is not found through the outer type" {
    var test_env = try TestEnv.init("Test",
        \\Member := { name : Str, seats : U16 }.{
        \\    describe : Member -> Str
        \\    describe = |m| m.name
        \\}
        \\Linked(row) := row
        \\
        \\show : Linked(Member) -> Str
        \\show = |l| l.describe()
    );
    defer test_env.deinit();
    try test_env.assertOneTypeError("Missing Method");
}

test "nested nominal: a where clause on an open record dispatches to the outer type" {
    var test_env = try TestEnv.init("Test",
        \\Member := { name : Str, seats : U16 }
        \\Linked(row) := row.{
        \\    describe : Linked(row) -> Str
        \\    describe = |_l| "linked"
        \\}
        \\
        \\describe_named : { name : Str, ..others } -> Str where [others.describe : others -> Str]
        \\describe_named = |record| "${record.name}: ${record.describe()}"
        \\
        \\show : Linked(Member) -> Str
        \\show = |l| describe_named(l)
    );
    defer test_env.deinit();
    try test_env.assertNoErrors();
}

test "nested nominal: a where clause on an open record refuses a chain whose outer type lacks the method" {
    var test_env = try TestEnv.init("Test",
        \\Member := { name : Str, seats : U16 }.{
        \\    describe : Member -> Str
        \\    describe = |m| m.name
        \\}
        \\Linked(row) := row
        \\
        \\describe_named : { name : Str, ..others } -> Str where [others.describe : others -> Str]
        \\describe_named = |record| "${record.name}: ${record.describe()}"
        \\
        \\show : Linked(Member) -> Str
        \\show = |l| describe_named(l)
    );
    defer test_env.deinit();
    try test_env.assertOneTypeError("Missing Method");
}
