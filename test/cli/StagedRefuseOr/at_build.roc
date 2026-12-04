# The compiler runs the translator for a top-level constant: the refusal is
# a compile error at the line of `x.sqrt()`, and the fallback is not called.
import Calc

at_build : Str
at_build = Calc.to_sql("const", |x| x.sqrt())

main! = |_args| {
	echo!("${at_build}\n")
	Ok({})
}
