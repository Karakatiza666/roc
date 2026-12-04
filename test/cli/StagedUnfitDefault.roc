# A lambda whose parameter takes the numeric default where it is reified, and
# whose default does not fit how the parameter is used.
#
# `x + 1` gives `x` the numeric default `Dec`, the way it would in a compiled
# function. The method call `.times(2.U8)` asks for a `times` that takes a
# `U8`, which `Dec` does not have, so nothing fixes `x`. (An operator cannot
# show this: its two operands are one type, so `x * 2.U8` fixes `x` to `U8`.)
# Checking refuses the use with the reason, and nothing panics.
Stage := {}.{
	describe : Code(f) -> Str
	describe = |code| "lambda/${Code.graph(code).root_row().params.len().to_str()}"
}

narrowed : Str
narrowed = Stage.describe(|x| (x + 1).times(2.U8))

main! = |_args| {
	echo!("${narrowed}\n")
	Ok({})
}
