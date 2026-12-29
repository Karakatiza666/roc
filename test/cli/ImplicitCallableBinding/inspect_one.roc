# Both methods of `Par` are bound to another module's polymorphic callable
# bindings, and the program reads only `to_inspect`, at one owner type. The
# `is_eq` instance is computed through the implicit edge that `show`'s
# closure holds.
import Par

main! = |_args| {
	a : Par.Par(Str)
	a = Par.Par.({ row: "x" })
	echo!("${Str.inspect(a)}\n")
	Ok({})
}
