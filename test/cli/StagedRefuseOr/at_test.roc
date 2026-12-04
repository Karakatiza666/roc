# `roc test` runs an `expect` as the program runs it, so each `expect` sees
# the fallback of a refusal.
import Calc

at_run : Str -> Str
at_run = |label| Calc.to_sql(label, |x| x.sqrt())

expect at_run("t") == "t: refused: `sqrt` has no SQL form"

expect Calc.to_sql_try(|x| x.sqrt()) == Err(Unsupported("`sqrt` has no SQL form"))

expect Calc.to_sql_try(|x| x + 1.0) == Ok("x + 1")

main! = |_args| Ok({})
