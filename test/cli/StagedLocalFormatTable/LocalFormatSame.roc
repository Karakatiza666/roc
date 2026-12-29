# A format declared in a generic function. Its method holds an instance site
# at the function's variable `a`, and a forward use of a template with an
# inventory at `a`. The module itself builds the record encoder for the
# format.
LocalFormatSame :: [].{
	Q(row) := { log : Str }.{
		filter : Q(row), Code(row -> Bool) -> Q(row)
		filter = |q, code| Q.({ log: "${q.log}|${Code.graph(code).rows().len().to_str()}" })

		show : Q(row) -> Str
		show = |q| q.log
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
				site : Q(a)
				site = from("site").filter(|_r| Bool.True)
				fwd : Q(a)
				fwd = all(from("fwd"))
				Ok("${state}${value.to_str()} ${site.show()} ${fwd.show()}")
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

	Job := [Pending, Failed].{
		status : Job -> [Ok(Str), Err(Str)]
		status = |job| match job {
			Pending => Ok("cv")
			Failed => Err("broken")
		}
	}

	forward_format : b -> (Count, Str -> Try(Str, []))
		where [b.status : b -> [Ok(Str), Err(Str)]]
	forward_format = |x| with_format(x)
}

expect LocalFormatSame.forward_format(LocalFormatSame.Job.Pending)({ count: 7 }, "n") == Ok("n7 site|1 fwd|1")
