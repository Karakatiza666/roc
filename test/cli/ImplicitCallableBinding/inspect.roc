# The compiler calls `to_inspect` of `Par` with no written use. Each owner
# type the program inspects has its own instance of the binding (design.md
# "Code Instance Tables").
import Par

main! = |_args| {
	a : Par.Par(Str)
	a = Par.Par.({ row: "x" })
	b : Par.Par({ id : U8 })
	b = Par.Par.({ row: { id: 1 } })
	echo!("${Str.inspect(a)} ${Str.inspect(b)} ${Str.inspect({ p: b })}\n")
	Ok({})
}
