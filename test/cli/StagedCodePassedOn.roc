# A function that takes a `Code` is an ordinary function, also when it returns
# a `Code` (issue 7 of the reify fork). A `Code` is inert, so such a function
# can only pass it on. So `keep(double)` describes `double`, runs `keep` as an
# ordinary call, and a translator reads the same description wherever it gets
# it: from the call, from a name, from a record field or from a nominal.
keep : Code(I64 -> I64) -> Code(I64 -> I64)
keep = |code| code

double : I64 -> I64
double = |x| x * 2

quad : I64 -> I64
quad = |x| double(double(x))

## How many rows the description has, and the parameters of its root row.
shape : Code(f) -> Str
shape = |code| {
	graph = code.graph()
	"rows ${graph.rows().len().to_str()} params ${graph.root_row().params.len().to_str()}"
}

Wrapped := { code : Code(I64 -> I64) }

main! = |_args| {
	c = keep(double)
	q = keep(quad)
	echo!("same: ${Str.inspect(c == c)} differ: ${Str.inspect(c == q)}\n")
	echo!("direct: ${shape(double)} / ${shape(quad)}\n")
	echo!("through keep: ${shape(keep(double))} / ${shape(keep(quad))}\n")
	echo!("through a name: ${shape(c)} / ${shape(q)}\n")
	r = { code: keep(quad) }
	echo!("through a record: ${shape(r.code)}\n")
	w = Wrapped.({ code: keep(quad) })
	echo!("through a nominal: ${shape(w.code)}\n")
	Ok({})
}
