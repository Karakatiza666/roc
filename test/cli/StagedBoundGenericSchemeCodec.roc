# A generic function whose `Code.Bound` call builds a record encoder at the
# function's format variable `db`. The encoder's requirement is published on
# the function's scheme, so each closing use supplies it, and the call still
# binds its inputs at each closing use (design.md "Bound Instance Roots").
Format := [Default].{
	default : () -> Format
	default = || Default
	rename_field : Format, Str -> Str
	rename_field = |_, name| name
	encode_record : U64, U64, (U64, (U64, Str, (U64 -> Try(U64, err)) -> Try(U64, err)) -> Try(U64, err)) -> Try(U64, err)
	encode_record = |state, _, write_fields| write_fields(state, |field_state, _, write_value| write_value(field_state))
	encode_u64 : U64, U64 -> Try(U64, [Zero])
	encode_u64 = |value, state| if value == 0 { Err(Zero) } else { Ok(state + value) }
}

Q(db, row) := [Q(Str)].{
	from : Str -> Q(db, row) where [db.default : () -> db, row.encoder_for : db -> (row, U64 -> Try(U64, err))]
	from = |name| {
		R : row
		D : db
		_ = R.encoder_for(D.default())
		Q(name)
	}

	filter : Q(db, row), Code(row -> Bool) -> Q(db, row)
	filter = |Q(text), code| Q("${text} ${Code.graph(code).slots().len().to_str()}")

	ready : Q(db, row) -> Code.Bound(Try(List(db), [NotFound]))
	ready = |Q(_)| Code.Bound.of(Ok([]))
}

fetch = |least| Q.from("meds").filter(|r| r.n > least).ready()

show = |bound| "${Str.inspect(bound.value().map_ok(List.len))} inputs ${Str.inspect(bound.inputs())}"

main! = |_args| {
	a : Code.Bound(Try(List(Format), [NotFound]))
	a = fetch(1.U64)
	b : Code.Bound(Try(List(Format), [NotFound]))
	b = fetch(2.U64)
	echo!("${show(a)}\n${show(b)}\n")
	Ok({})
}
