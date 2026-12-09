# `Code.ty_of` of the row variable of `{ id : k, ..new }` is the rest of the
# row: the fields without `id`. This is true for a method called with method
# syntax, for the same method called in qualified form, for a top-level
# function, for a function that takes only the table, for a generic caller,
# and for a rest that has no fields. The closed row `{ id : k, ..new }` is the
# whole row, `id` included.

Table(row) :: {}.{
	rest : Table({ id : k, ..new }), new -> Str
	rest = |_, _value| {
		p : Code.Proxy(new)
		p = Code.proxy()
		names(Code.ty_of(p))
	}
}

rest_fn : Table({ id : k, ..new }), new -> Str
rest_fn = |_, _value| {
	p : Code.Proxy(new)
	p = Code.proxy()
	names(Code.ty_of(p))
}

rest_value_first : new, Table({ id : k, ..new }) -> Str
rest_value_first = |_value, _| {
	p : Code.Proxy(new)
	p = Code.proxy()
	names(Code.ty_of(p))
}

rest_of_table : Table({ id : k, ..new }) -> Str
rest_of_table = |_| {
	p : Code.Proxy(new)
	p = Code.proxy()
	names(Code.ty_of(p))
}

generic_caller : Table({ id : k, ..r }) -> Str
generic_caller = |table| rest_of_table(table)

whole_row : Table({ id : k, ..new }) -> Str
whole_row = |_| {
	p : Code.Proxy({ id : k, ..new })
	p = Code.proxy()
	names(Code.ty_of(p))
}

names : Code.Ty -> Str
names = |ty| match ty {
	Record(fs) => "[${Str.join_with(fs.map(|f| f.name), ", ")}]"
	_ => Str.inspect(ty)
}

t : Table({ id : I64, a : I64, b : I64 })
t = Table.({})

only_id : Table({ id : I64 })
only_id = Table.({})

main! = |_| {
	echo!("method: ${t.rest({ a: 1, b: 2 })}\n")
	echo!("qualified: ${Table.rest(t, { a: 1, b: 2 })}\n")
	echo!("function: ${rest_fn(t, { a: 1, b: 2 })}\n")
	echo!("value first: ${rest_value_first({ a: 1, b: 2 }, t)}\n")
	echo!("table only: ${rest_of_table(t)}\n")
	echo!("generic caller: ${generic_caller(t)}\n")
	echo!("empty rest: ${rest_fn(only_id, {})}\n")
	echo!("whole row: ${whole_row(t)}\n")
	Ok({})
}
