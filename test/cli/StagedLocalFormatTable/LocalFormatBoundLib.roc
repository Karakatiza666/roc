# A format declared in a generic function. Its method holds a generic
# Code.Bound call at the function's variable `a`, which binds its inputs at
# each closing use of the function. The importer builds the record encoder
# for the format.
LocalFormatBoundLib :: [].{
	Q(row) := { log : Str }.{
		filter : Q(row), Code(row -> Bool) -> Q(row)
		filter = |q, code| Q.({ log: "${q.log}|${Code.graph(code).rows().len().to_str()}" })

		show : Q(row) -> Str
		show = |q| q.log
	}

	B(row) := [B(Str)].{
		filter : B(row), Code(U64 -> Bool) -> B(row)
		filter = |B(text), code| B("${text}:${code.first_slot().to_str()}")

		ready : B(row) -> Code.Bound(Str)
		ready = |B(text)| Code.Bound.of(text)
	}

	from : Str -> Q(row)
	from = |name| Q.({ log: name })

	all : Q(b) -> Q(b)
	all = |q| q.filter(|_r| Bool.True)

	Count : { count : U64 }

	with_format : a -> (Count, Str -> Try(Str, []))
		where [a.status : a -> [Ok(Str), Err(Str)]]
	with_format = |x| {
		LocalFormat := [Default(a)].{
			rename_field : LocalFormat, Str -> Str
			rename_field = |_, name| name

			encode_record : s, U64, (s, (s, Str, (s -> Try(s, [])) -> Try(s, [])) -> Try(s, [])) -> Try(s, [])
			encode_record = |state, _, write_fields| write_fields(state, |field_state, _name, write_value| write_value(field_state))

			encode_u64 : U64, Str -> Try(Str, [])
			encode_u64 = |value, state| {
				bound = B.B("m").filter(|m| m > value).ready()
				Ok("${state}${value.to_str()} ${bound.value()} ${Str.inspect(bound.inputs())}")
			}
		}
		encoder_of : value -> (value, Str -> Try(Str, []))
			where [value.encoder_for : LocalFormat -> (value, Str -> Try(Str, []))]
		encoder_of = |_sample| {
			Shape : value
			|v, st| Shape.encoder_for(LocalFormat.Default(x))(v, st)
		}
		encoder_of({ count: 0.U64 })
	}

	forward_format : b -> (Count, Str -> Try(Str, []))
		where [b.status : b -> [Ok(Str), Err(Str)]]
	forward_format = |x| with_format(x)
}
