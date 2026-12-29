# A lambda that fails to check at a `Code` position reports its type error.
#
# `(n, m)` is a tuple pattern, so this lambda takes a tuple where the `Code`
# asks for a `U64`. Checking replaces the lambda with a runtime error,
# and the site it stood at is left to that error rather than reified.
Stage := {}.{
	shape : Code(U64 -> Bool) -> Str
	shape = |code| "lambda/${Code.graph(code).root_row().params.len().to_str()}"
}

staged : Str
staged = Stage.shape(|(n, m)| n > m)

main! = |_args| {
	echo!("${staged}\n")
	Ok({})
}
