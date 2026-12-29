//! Regression test: a derived parser for a nominal record whose fields hold
//! two applications of one phantom-parameter nominal, `Key(Task)` and
//! `Key(Project)`, whose backings are the same type.
//!
//! An interface summary captures one node per class, so the two backing
//! witnesses became one node. Replay then joined the nominal identities of
//! the two applications, and generated codec call selection found two
//! roles for one subject ("checked generated codec contract had overlapping
//! direct call roles").

const harness = @import("lower_to_lir_harness.zig");

test "derived parser for two phantom-key applications with one backing lowers" {
    try harness.expectLowersToLir(
        \\Key(t) := I64.{
        \\    parser_for : _
        \\}
        \\
        \\Project := { id : Key(Project) }.{
        \\    parser_for : _
        \\}
        \\
        \\Task := { id : Key(Task), project : Key(Project) }.{
        \\    parser_for : _
        \\}
        \\
        \\main! = |_args| {
        \\    parsed : Try(Task, _)
        \\    parsed = Json.parse("{\"id\":1,\"project\":2}")
        \\    echo!(Str.inspect(parsed.is_ok()))
        \\    Ok({})
        \\}
    );
}
