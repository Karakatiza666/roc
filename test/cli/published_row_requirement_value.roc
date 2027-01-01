app [main!] { pf: platform "../fx-open/platform/main.roc" }

# `add!` keeps a requirement of `create` on its binding scheme: the open row
# of `{ breed, status: Active }` is not in the type of `add!`. The requirement
# is held by a row variable, so it names the record it is about. Publication
# must copy that record into the interface as it copies the callable. Before
# the fix it kept the index of the record in the module's own store, and the
# seal of the interface wrote past the end of its bit set (a Debug assert, a
# segfault in a release build).
Format := [Fmt].{
	rename_field : Format, Str -> Str
	rename_field = |_, name| name

	encode_record : U64, U64, (U64, (U64, Str, (U64 -> Try(U64, [])) -> Try(U64, [])) -> Try(U64, [])) -> Try(U64, [])
	encode_record = |state, _, write_fields| write_fields(state, |s, _name, write_value| write_value(s))

	encode_tag : U64, Str, U64, (U64, (U64, (U64 -> Try(U64, [])) -> Try(U64, [])) -> Try(U64, [])) -> Try(U64, [])
	encode_tag = |state, _name, _count, write_payloads| write_payloads(state, |s, write_value| write_value(s))
}

create : List({ ..row }), { ..row } -> List({ ..row }) where [row.encoder_for : Format -> (row, U64 -> Try(U64, []))]
create = |rows, row| rows.append(row)

run! : List(a) => {}
run! = |_| {}

add! : [Holstein, Jersey] => Try({}, [Bad])
add! = |breed| {
	run!(create([], { breed, status: Active }))
	Ok({})
}

main! : List(Str) => Try({}, [Exit(I32)])
main! = |_args| Ok({})
