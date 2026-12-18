# A new row that is not the table's row without its `id` is rejected: a
# misspelled field, a missing field, an extra field, and the `id` itself.

RowRemainderRequirementsRejected :: [].{}

Table(row) := { name : Str }.{
	create_new : Table({ id : Str, ..new }), { ..new } -> Str where [new.Encoding.Json.Encodable([])]
	create_new = |Table.({ name }), new| "${name} ${Encoding.Json.to_str(new)}"
}

Item : { id : Str, label : Str, rank : U64 }

items : Table(Item)
items = Table.({ name: "item" })

expect items.create_new({ lable: "Early", rank: 1 }) == ""
expect items.create_new({ label: "Early" }) == ""
expect items.create_new({ label: "Early", rank: 1, color: "red" }) == ""
expect items.create_new({ id: "a", label: "Early", rank: 1 }) == ""

# An encoder clause states no other method: comparing the new row is
# reported against the annotation.
same_new : Table({ id : Str, ..new }), { ..new } -> Bool where [new.Encoding.Json.Encodable([])]
same_new = |_table, new| new == new
