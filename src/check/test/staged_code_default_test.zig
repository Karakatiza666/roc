//! A Code site written in a field default.
//!
//! The checker records each Code site under the root it is written in, and a
//! site whose `f` is erroneous poisons that root. A default is checked after
//! every definition, so its sites are recorded under the default's own
//! expression (`Check.checkPendingDefaults`).
const TestEnv = @import("TestEnv.zig");

test "staged code default: a Code site in a default whose f is erroneous gives one report" {
    var env = try TestEnv.init("App",
        \\put : List(row), Code(row -> v) -> U64
        \\put = |_rows, _path| 1
        \\
        \\R : { a : I64 }
        \\
        \\rows : List(R)
        \\rows = []
        \\
        \\Props := { size : U64 ?? put(rows, |r| r.missing) }
        \\
        \\closed : Props
        \\closed = {}
    );
    defer env.deinit();
    try env.assertOneTypeError("Type Mismatch");
}
