# A template call argument that declares a promoted local function. The
# argument is not a constant, so the call is refused; checking names the
# function and does not panic.
Stage := {}.{
	describe : Code(f) -> Str
	describe = |code| Code.graph(code).rows().len().to_str()

	value : Code(a) -> Str
	value = |code| Code.graph(code).rows().len().to_str()

	tpl : U64 -> Code(U64 -> U64)
	tpl = |v| |x| {
		g = |y| y + 1
		g(x) + v
	}
}

r : Str
r = Stage.describe(Stage.tpl({
	g = |y| y + 1
	g(2)
}))

main! = |_args| {
	echo!("${r}\n")
	Ok({})
}
