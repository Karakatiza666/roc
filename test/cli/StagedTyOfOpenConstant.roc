# `Code.ty_of` of a proxy whose type variable stays free in the type of an
# unannotated top-level constant is refused at each use of the constant
# that leaves the variable open: a tuple and a nominal type.
Table(row) :: { ty : Code.Ty }

pair : {} -> (Code.Ty, List(row))
pair = |{}| {
	p : Code.Proxy(row)
	p = Code.proxy()
	(Code.ty_of(p), [])
}

table : {} -> Table(row)
table = |{}| {
	p : Code.Proxy(row)
	p = Code.proxy()
	{ ty: Code.ty_of(p) }
}

xs = pair({})

ts = table({})

main! = |_args| {
	echo!(Str.inspect(xs.1.len()))
	echo!(Str.inspect(ts))
	Ok({})
}
