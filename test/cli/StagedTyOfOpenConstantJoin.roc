# Two unannotated top-level constants whose `Code.ty_of` proxies stay open,
# passed to a generic function that relates their variables only through a
# function argument, are refused at each use.
Table(row) :: { ty : Code.Ty }

table : {} -> Table(row)
table = |{}| {
	p : Code.Proxy(row)
	p = Code.proxy()
	{ ty: Code.ty_of(p) }
}

join : Table(a), Table(b), (a, b -> Bool) -> Str
join = |l, r, _f| Str.concat(Str.inspect(l), Str.inspect(r))

xs = table({})

ys = table({})

main! = |_args| {
	echo!(join(xs, ys, |x, y| x.k == y.k))
	Ok({})
}
