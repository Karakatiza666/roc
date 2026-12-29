# The owner and its bindings are in another module, and a generic function
# of this module composes the owner's descriptor at its own variable. Each
# caller's closed owner type has its own instance.
import Par

any : t -> Str
any = |x| Str.inspect(x)

wrap : a -> Str
wrap = |r| any(Par.Par.({ row: r }))

main! = |_args| {
	echo!("${wrap("x")} ${wrap(1.U8)}\n")
	Ok({})
}
