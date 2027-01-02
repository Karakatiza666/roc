# A value at a Code(a) position that declares a promoted local function. The
# value cannot be computed into a literal, so it is refused; checking names
# the function and does not panic.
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
r = Stage.value({
	g = |y| y + 1
	g(2)
})

main! = |_args| {
	echo!("${r}\n")
	Ok({})
}
