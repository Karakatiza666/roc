# `to_inspect` is bound to a computed callable whose entry wrapper has a Code
# inventory: `make` reads the polymorphic constant `pred` at the owner
# variable `x`, and `keep` reads a `Code(row -> Bool)` there. The erased
# entry of the binding composes the descriptor of `One(x)` for its argument,
# so it reads its wrapper's table at `x` (Boxy `servedInventory`).
One(x) := { a : x }.{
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

	make : {} -> (One(x) -> Str)
	make = |{}| |p| (pred.only)(of(p.a)).show()
}

main! = |_args| {
	echo!("direct: ${One.make({})(One.({ a: 1.U8 }))}\n")
	echo!("inspect: ${Str.inspect(One.({ a: "s" }))}\n")
	Ok({})
}
