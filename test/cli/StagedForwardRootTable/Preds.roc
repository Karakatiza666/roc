# A polymorphic constant whose Code site reads its type variable, for
# constant.roc to read from another module.
Preds := [].{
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
}
