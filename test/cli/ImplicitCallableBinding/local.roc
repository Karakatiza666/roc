# The compiler calls `to_inspect` and `is_eq` of `Par` with no written use,
# and the bindings are in this module. Each owner type the program uses has
# its own instance of the binding (design.md "Code Instance Tables").
Par(r) := { row : r }.{
	to_inspect = show({})
	is_eq = same({})
}

show : {} -> (Par(a) -> Str)
show = |{}| |p| "Par(${Str.inspect(p.row)})"

same : {} -> (Par(a), Par(a) -> Bool)
same = |{}| |p, q| Str.inspect(p.row) == Str.inspect(q.row)

main! = |_args| {
	a : Par(Str)
	a = Par.({ row: "x" })
	b : Par({ id : U8 })
	b = Par.({ row: { id: 1 } })
	echo!("${Str.inspect(a)} ${Str.inspect(b)} ${Str.inspect({ p: b })}\n")
	same_a = { p: a } == { p: Par.({ row: "x" }) }
	same_b = { p: b } == { p: Par.({ row: { id: 2 } }) }
	echo!("${Str.inspect(same_a)} ${Str.inspect(same_b)}\n")
	Ok({})
}
