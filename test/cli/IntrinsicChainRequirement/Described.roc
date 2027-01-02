# The lambda of a Code argument is described and never runs. Its use of
# Table.public copies the requirement row.parser_for, and the derived parser
# for the record calls Stamp.parser_for, whose where clause selects
# Fmt.parse_stamp, which reaches an intrinsic. Each call that a derivation
# generates runs exactly when the relation it derives for runs, so none of
# these dispatches runs and the program is accepted.
Described :: {}

Fmt := [Fmt].{
	rename_field : Fmt, Str -> Str
	rename_field = |_, name| name

	missing_field : Fmt, Str -> Str
	missing_field = |_, name| name

	invalid_value : Fmt, Str -> Str
	invalid_value = |_, state| state

	parse_record_start : Fmt, Str -> Try([Counted({ len : U64, rest : Str }), Uncounted(Str)], Str)
	parse_record_start = |_, state| Ok(Uncounted(state))

	parse_record_field : Fmt, Encoding.FieldName.FieldNames(shape), Str -> Try([Field({ field : Encoding.FieldName(shape), rest : Str }), TryField({ name : Str, rest : Str }), TryFieldCaseless({ name : Str, rest : Str }), Continue(Str), Done(Str)], Str)
	parse_record_field = |_, _, state| Ok(Done(state))

	parse_record_after_field : Fmt, Str -> Try([Continue(Str), Done(Str)], Str)
	parse_record_after_field = |_, state| Ok(Done(state))

	skip_record_field : Fmt, Str -> Try(Str, Str)
	skip_record_field = |_, state| Ok(state)

	parse_stamp : Fmt, Str -> Try({ value : U64, rest : Str }, Str)
	parse_stamp = |_, state| Ok({ value: intrinsic_read(1), rest: state })
}

Stamp := { micros : U64 }.{
	parser_for : encoding -> (state -> Try({ value : Stamp, rest : state }, err))
		where [encoding.parse_stamp : encoding, state -> Try({ value : U64, rest : state }, err)]
	parser_for = |encoding| {
		Encoding : encoding
		|state| {
			parsed = Encoding.parse_stamp(encoding, state)?
			Ok({ value: Stamp.{ micros: parsed.value }, rest: parsed.rest })
		}
	}
}

Table(row) := { name : Str }.{
	public : Str -> Table(row)
		where [row.parser_for : Fmt -> (Str -> Try({ value : row, rest : Str }, Str))]
	public = |name| { name: name }

	key : Table(row), Code(row -> c) -> Table(row)
	key = |table, _| table
}

Person : { added : Stamp }

intrinsic_read : U64 -> U64

describe : Code(Str -> Table(Person)) -> Str
describe = |_| "described"

people : Str
people = describe(|name| Table.public(name))
