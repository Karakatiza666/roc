# A module with a code site and a generic constant. The body of the constant
# derives an encoder for a record literal.
#
# The open tag union in the annotation of `encoded` makes the constant
# generic, so the code reifier checks which variables each use mentions. The
# derived contract renamed the kind variable of the field `count` before that
# kind committed to `required`. The committed kind is a substitution entry
# and mentions no variable.
Format := [Default].{
	rename_field : Format, Str -> Str
	rename_field = |_, name| name

	encode_record : U64, U64, (U64, (U64, Str, (U64 -> Try(U64, [])) -> Try(U64, [])) -> Try(U64, [])) -> Try(U64, [])
	encode_record = |state, _, write_fields| {
		started = state + 1
		finished = write_fields(
			started,
			|field_state, name, write_value| write_value(field_state + Str.count_utf8_bytes(name)),
		)?
		Ok(finished + 2)
	}

	encode_u64 : U64, U64 -> Try(U64, [])
	encode_u64 = |value, state| Ok(state + value)
}

Key := [Key].{
	size : Key, value -> Try(U64, [])
		where [
			value.encoder_for : Format -> (value, U64 -> Try(U64, [])),
		]
	size = |_, value| {
		Shape : value
		encode_value = Shape.encoder_for(Format.Default)
		encode_value(value, 0)
	}
}

Stage := {}.{
	slots : Code(U64 -> U64) -> Str
	slots = |code| "slots ${Code.graph(code).slots().len().to_str()}"
}

encoded : Try(U64, [Oops])
encoded = Key.Key.size({ count: 3.U64 }).map_err(|_| Oops)

main! = |_args| {
	echo!("${Stage.slots(|n| n + 1)} ${Str.inspect(encoded)}\n")
	Ok({})
}
