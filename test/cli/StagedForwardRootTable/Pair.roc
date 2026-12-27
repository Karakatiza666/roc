# An owner whose to_inspect is a computed callable. Its function reads a
# polymorphic constant whose Code site reads the owner's first variable.
Pair(x, y) := { a : x, b : y }.{
	to_inspect = make({})

	Q(row) := { log : Str }.{
		filter : Q(row), Code(row -> Bool) -> Q(row)
		filter = |q, code| Q.({ log: "${q.log} | ${Str.inspect(code.graph().root_row().params)}" })

		show : Q(row) -> Str
		show = |q| q.log
	}

	of : row -> Q(row)
	of = |_row| Q.({ log: "of" })

	keep : Q(row) -> Q(row)
	keep = |q| q.filter(|_r| Bool.True)

	pred = { only: keep }

	make : {} -> (Pair(x, y) -> Str)
	make = |{}| |p| (pred.only)(of(p.a)).show()
}
