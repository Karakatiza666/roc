S :: {}.{
	Item : { price : I64, rating : Try(I64, [Null]) }
	NewItem : { price : I64, note : Try(Str, [Null]) }

	search : {} -> T(S.Item)
	search = |_| items.only()

	pick : a -> T(a)
	pick = |_| rows.only()
}

Table(a, b) := [Table(Str)].{
	only : Table(a, b) -> T(a)
	only = |Table(name)| T.(name)
}

T(a) := Str.{
	text : T(a) -> Str
	text = |T.(s)| s
}

items : Table(S.Item, S.NewItem)
items = Table("items")

rows : Table(a, { note : Try(Str, [Null]) })
rows = Table("rows")
