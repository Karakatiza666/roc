# A described function whose body calls a method that its receiver's type
# does not have. The checker reports the missing method, and the description
# step refuses the `Code` site because its function holds that error.
Stage := {}.{
	shape : Code(f) -> Str
	shape = |code| "lambda/${Code.graph(code).root_row().params.len().to_str()}"
}

bump : I64 -> I64
bump = |x| x.not_a_method()

main! = |_args| {
	echo!("${Stage.shape(bump)}\n")
	Ok({})
}
