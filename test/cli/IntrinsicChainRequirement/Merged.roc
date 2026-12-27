# Two uses of Table.public in one generic function: the first in a described
# lambda, the second in code that runs. The if joins their rows, so the two
# requirements row.parser_for are equal, and generalization keeps one, with
# the runs bits of both. The kept requirement is never resolved in the body
# of both: each use of both copies it, and the copy has the site of that use
# and takes its bit. The use in used runs, so its derived parser reaches an
# intrinsic there. The use in the described lambda of described does not run,
# so the reify-only check accepts it. The reifier then refuses the Code value
# that the description of both would hold.
Merged :: {}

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

	from_code : Code(Str -> Table(row)) -> Table(row)
	from_code = |_| { name: "described" }
}

Person : { added : Stamp }

intrinsic_read : U64 -> U64

both = |name| {
	d = Table.from_code(|n| Table.public(n))
	r = Table.public(name)
	if name == "" d else r
}

described : Table(Person)
described = Table.from_code(|n| both(n))

used : Table(Person)
used = both("used")
