# `to_inspect` and `is_eq` of `Par` are bound to polymorphic callable
# bindings whose value is a top-level procedure. The procedure's method
# entry composes the descriptor of `Par(a)` at its variable.
Par(r) := { row : r }.{
	to_inspect = show({})
	is_eq = same({})
}

show : {} -> (Par(a) -> Str)
show = |{}| par_show

par_show : Par(a) -> Str
par_show = |p| "Par(${Str.inspect(p.row)})"

same : {} -> (Par(a), Par(a) -> Bool)
same = |{}| par_eq

par_eq : Par(a), Par(a) -> Bool
par_eq = |p, q| Str.inspect(p.row) == Str.inspect(q.row)

main! = |_args| {
	a : Par(Str)
	a = Par.({ row: "x" })
	echo!("${Str.inspect({ p: a })} ${Str.inspect(a == Par.({ row: "x" }))}\n")
	Ok({})
}
