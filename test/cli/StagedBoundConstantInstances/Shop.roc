# The constants of the fixture. `by_price` is the whole right side of a
# polymorphic constant: its type holds the open row of `Item`'s `rating`.
# `by_rating` is private, and reads the private constant `items`; only the
# generic function `rated` reaches it.
Shop :: {}.{
	Item : { price : I64, rating : Try(I64, [Null]) }

	Sorted(row) :: Code.Bound(Str)

	by_price : Shop.Sorted(Shop.Item)
	by_price = Shop.order(items, |i| i.price)

	rated : {} -> Shop.Sorted(Shop.Item)
	rated = |_| by_rating

	text : Shop.Sorted(row) -> Str
	text = |Shop.Sorted.(bound)| "${bound.value()} inputs ${Str.inspect(bound.inputs())}"

	order : Table(row), Code(row -> k) -> Shop.Sorted(row)
	order = |Table(name), code| {
		row = code.graph().root_row()
		Shop.Sorted.(Code.bound(code, "${name} of ${fields(row.params)} to ${row.result.name()} slots ${code.graph().slots().len().to_str()}"))
	}
}

Table(row) := [Table(Str)]

items : Table(Shop.Item)
items = Table("items")

by_rating = Shop.order(items, |i| i.rating)

fields = |params| match params {
	[Record(entries)] => Str.join_with(entries.map(|f| "${f.name}:${f.ty.name()}"), ",")
	_ => "other"
}
