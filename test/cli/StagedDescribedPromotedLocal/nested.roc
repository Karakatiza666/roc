# A promoted local function in a described lambda inside a described lambda.
# The description refuses the inner Code value; checking names the function
# and does not panic.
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
r = Stage.describe(|s| Stage.describe(|t| {
	g = |y| y + 1
	g(Str.count_utf8_bytes(t))
}).concat(s))

main! = |_args| {
	echo!("${r}\n")
	Ok({})
}
