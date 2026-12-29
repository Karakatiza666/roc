# A `where` clause on a row variable is about each record that ends in it,
# whatever the shape of its method (an encoder, a parser, a comparison;
# design.md "Methods On Open Rows"). The new row is spelled `{ ..new }`, so
# the clause is about it.

RowRemainderRequirements :: [].{}

Table(row) := { name : Str }.{
	# The new row is the table's row without its `id`.
	create_new : Table({ id : Str, ..new }), { ..new } -> (Str, Try({ ..new }, [InvalidJson(Str)]))
		where [new.Encoding.Json.Encodable([]), new.Encoding.Json.Parseable([InvalidJson(Str)])]
	create_new = |Table.({ name }), new| {
		text = Encoding.Json.to_str(new)
		("${name} ${text}", Encoding.Json.parse(text))
	}
}

Item : { id : Str, label : Str }

items : Table(Item)
items = Table.({ name: "item" })

# A nominal row whose backing is a record, with the codecs its rest needs.
Owner := { id : Str, name : Str }.{ encoder_for : _
	parser_for : _ }

owners : Table(Owner)
owners = Table.({ name: "owner" })

# A value-first method is about the whole records that end in the variable.
same : { id : U64, ..r }, { id : U64, ..r }, r -> Bool where [r.is_eq : r, r -> Bool]
same = |a, b, _rest| a == b

expect items.create_new({ label: "Early" }) == ("item {\"label\":\"Early\"}", Ok({ label: "Early" }))
expect owners.create_new({ name: "Ada" }) == ("owner {\"name\":\"Ada\"}", Ok({ name: "Ada" }))
expect same({ id: 1, n: "x" }, { id: 1, n: "x" }, { n: "y" })
