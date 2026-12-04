# A chain that binds a captured value, whose receiver is a call that returns
# a structural tag union in a phantom parameter (issue 10 of the reify fork).
#
# `handle`'s result is an output position, so its `[A, B]` is open, and each
# call gives the row a fresh tail. In `via_call` nothing fixes that tail and no
# scheme quantifies it, so it is a decided variable: it has one instance, the
# closed row. The method call on that receiver is then one compile-time root,
# and it binds `n` as an input slot, as the same chain on a constant does.
Handle(row) :: { name : Str }.{
	render : Handle(row), Code(I64 -> Bool) -> Code.Bound(Str)
	render = |h, code| Code.bound(code, "${h.name} ${code.graph().rows().len().to_str()}")
}

handle : {} -> Handle([A, B])
handle = |{}| Handle.({ name: "t" })

closed : Handle([A, B])
closed = Handle.({ name: "t" })

via_call : I64 -> Code.Bound(Str)
via_call = |n| handle({}).render(|x| x > n)

via_constant : I64 -> Code.Bound(Str)
via_constant = |n| closed.render(|x| x > n)

## No annotation: the tail still reaches no binding's type.
via_call_inferred = |n| handle({}).render(|x| x > n)

main! = |_args| {
	echo!("call: ${via_call(1).value()} ${Str.inspect(via_call(1).inputs())}\n")
	echo!("constant: ${via_constant(2).value()} ${Str.inspect(via_constant(2).inputs())}\n")
	echo!("inferred: ${via_call_inferred(3).value()} ${Str.inspect(via_call_inferred(3).inputs())}\n")
	Ok({})
}
