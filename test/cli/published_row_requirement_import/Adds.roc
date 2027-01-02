# The requirement of `add!` crosses two stores: publication copies it into
# the interface of this module, and the importer copies it into its own. Each
# copy must copy the record the requirement is about.
Adds := [].{
	create : List({ ..row }), { ..row } -> List({ ..row }) where [row.encoder_for : Format -> (row, U64 -> Try(U64, []))]
	create = |rows, row| rows.append(row)

	run! : List(a) => {}
	run! = |_| {}

	add! : [Holstein, Jersey] => Try({}, [Bad])
	add! = |breed| {
		run!(create([], { breed, status: Active }))
		Ok({})
	}
}

Format := [Fmt].{
	rename_field : Format, Str -> Str
	rename_field = |_, name| name

	encode_record : U64, U64, (U64, (U64, Str, (U64 -> Try(U64, [])) -> Try(U64, [])) -> Try(U64, [])) -> Try(U64, [])
	encode_record = |state, _, write_fields| write_fields(state, |s, _name, write_value| write_value(s))

	encode_tag : U64, Str, U64, (U64, (U64, (U64 -> Try(U64, [])) -> Try(U64, [])) -> Try(U64, [])) -> Try(U64, [])
	encode_tag = |state, _name, _count, write_payloads| write_payloads(state, |s, write_value| write_value(s))
}
