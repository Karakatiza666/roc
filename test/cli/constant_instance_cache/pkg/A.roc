import Defs

A :: [].{
	# A literal of this type converts under `.boxy` and reads `Defs.spec`
	# at its closed type. Thus this module holds that instance of `spec`,
	# and the instance of `lock` that it reads.
	Count := { n : U64 }.{
		from_numeral : Numeral -> Try(Count, [InvalidNumeral(Str)])
		from_numeral = |numeral| match U64.from_numeral(numeral) {
			Ok(v) => Ok(Count.{ n: v + Defs.describe(Defs.spec, "a").count_utf8_bytes() })
			Err(err) => Err(err)
		}

		value : Count -> U64
		value = |c| c.n
	}

	count : A.Count
	count = Defs.two({})

	go : Str -> Str
	go = |s| "${Defs.describe(Defs.spec, s)} ${A.count.value().to_str()}"
}
