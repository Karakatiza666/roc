# The compiler calls `to_inspect` and `is_eq` of `Par` with no written use.
# Each owner type the program uses has its own instance of the binding
# (design.md "Code Instance Tables").
import Par

main! = |_args| {
	a : Par.Par(Str)
	a = Par.Par.({ row: "x" })
	b : Par.Par({ id : U8 })
	b = Par.Par.({ row: { id: 1 } })
	echo!("${Str.inspect(a)} ${Str.inspect(b)} ${Str.inspect({ p: b })}\n")
	same_a = { p: a } == { p: Par.Par.({ row: "x" }) }
	same_b = { p: b } == { p: Par.Par.({ row: { id: 2 } }) }
	echo!("${Str.inspect(same_a)} ${Str.inspect(same_b)}\n")
	Ok({})
}
