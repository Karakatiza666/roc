# `to_inspect` of `Par` is read only through a descriptor, in generic
# functions. Each caller's closed owner type has its own instance, which
# `wrap` forwards from its callers.
Par(r) := { row : r }.{
	to_inspect = show({})
}

show : {} -> (Par(a) -> Str)
show = |{}| |p| "Par(${Str.inspect(p.row)})"

any : t -> Str
any = |x| Str.inspect(x)

wrap : a -> Str
wrap = |r| any(Par.({ row: r }))

main! = |_args| {
	echo!("${wrap("x")} ${wrap(1.U8)}\n")
	Ok({})
}
