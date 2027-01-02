# A construction inside a lambda that a block made generic omits a field
# whose default holds an instance site, at the lambda's own type variable.
DefaultLocalGenericRefused :: [].{}

Q(row) := { log : Str }.{
	filter : Q(row), Code(row -> Bool) -> Q(row)
	filter = |q, code| Q.({ log: "${q.log}|${Code.graph(code).rows().len().to_str()}" })

	show : Q(row) -> Str
	show = |q| q.log
}

Props(ctx) := {
	pick : (Q(ctx) -> Q(ctx)) ?? |q| q.filter(|_r| Bool.True),
}

# `make` captures `label`, so it stays a local function, generic in `c`.
shown : Str -> Str
shown = |label| {
	make : I64 -> Props(c)
	make = |n| if n > 0 and label != "" {} else {}
	p : Props(Str)
	p = make(1)
	((p.pick)(Q.({ log: label }))).show()
}

expect shown("a") == "a|1"
