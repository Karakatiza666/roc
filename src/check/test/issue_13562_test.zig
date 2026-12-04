//! Regression tests for issue 13562.

const TestEnv = @import("./TestEnv.zig");

// https://github.com/roc-lang/roc/issues/13562
//
// A generic associated method with a `where` clause that calls a sibling
// method defined after it type-checks cleanly.

test "issue 13562: a where-constrained method calls a sibling defined after it" {
    const source =
        \\Db(dialect) :: {}
        \\
        \\Table(db) :: { name : Str }.{
        \\    make : Str -> Table(db)
        \\    make = |n| Table.({ name: n })
        \\
        \\    second : Table(Db(d)) -> Str where [d.sql_config : {} -> Str]
        \\    second = |tbl| tbl.first([])
        \\
        \\    first : Table(Db(d)), List(Str) -> Str where [d.sql_config : {} -> Str]
        \\    first = |Table.(t), extras| {
        \\        D : d
        \\        Str.concat(D.sql_config({}), Str.join_with(extras.append(t.name), ","))
        \\    }
        \\}
    ;
    var test_env = try TestEnv.init("Test", source);
    defer test_env.deinit();
    try test_env.assertNoErrors();
}

// A method that dispatches to an annotated method defined after it
// instantiates that method's predeclared scheme. A `where` requirement whose
// callable has no type variable, such as `{} -> Str`, is not generalized, so
// rank alone would share it between every use. The copy of its dispatcher
// copies it, so each use owns its relation.

test "issue 13562: a dispatch to a later method copies a where callable with no type variable" {
    var lib = try TestEnv.init("Lib",
        \\Lib :: {}.{
        \\    Db(dialect) :: {}
        \\
        \\    Table(db) :: { name : Str }.{
        \\        make : Str -> Table(db)
        \\        make = |n| Table.({ name: n })
        \\
        \\        second : Table(Lib.Db(d)) -> Str where [d.sql_config : {} -> Str]
        \\        second = |tbl| tbl.first([])
        \\
        \\        first : Table(Lib.Db(d)), List(Str) -> Str where [d.sql_config : {} -> Str]
        \\        first = |Table.(t), extras| {
        \\            D : d
        \\            Str.concat(D.sql_config({}), Str.join_with(extras.append(t.name), ","))
        \\        }
        \\    }
        \\}
    );
    defer lib.deinit();
    try lib.assertNoErrors();

    var app = try TestEnv.initWithImport("App",
        \\import Lib
        \\
        \\Pg :: {}.{
        \\    sql_config : {} -> Str
        \\    sql_config = |{}| "pg"
        \\}
        \\
        \\t : Lib.Table(Lib.Db(Pg))
        \\t = Lib.Table.make("users")
        \\
        \\label = t.second()
    , "Lib", &lib);
    defer app.deinit();
    try app.assertNoErrors();
    try app.assertDefType("label", "Str");
}
