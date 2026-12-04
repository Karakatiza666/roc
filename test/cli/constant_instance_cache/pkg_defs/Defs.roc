Defs :: [].{
	# A tag union in an output position is open. Thus `lock` is a
	# polymorphic constant, and `spec`, which holds it, is one too.
	Lock : { poll : Try(Str, [None]), granted : Str -> Bool }

	Spec : { name : Str, quote : Str -> Str, lock : Defs.Lock }

	lock : Defs.Lock
	lock = { poll: Ok("SELECT 1"), granted: |reply| reply == "t" }

	# `spec` holds a function. It reads `lock` at the type of `spec`, with
	# no edge: from the frame of the entry of `spec`.
	spec : Defs.Spec
	spec = { name: "defs", quote: |s| "<${s}>", lock: Defs.lock }

	# A constant at one type that holds the function of `spec`. Its stored
	# value names the instance of `lock` that its program read.
	config : { quote : Str -> Str }
	config = { quote: Defs.spec.quote }

	describe : Defs.Spec, Str -> Str
	describe = |sp, s| {
		poll = match sp.lock.poll {
			Ok(text) => text
			Err(None) => "none"
		}
		"${sp.name} ${(sp.quote)(s)} ${poll} ${Str.inspect((sp.lock.granted)(s))}"
	}

	# The literal converts at each caller's closed type.
	two = |_| 2

	# A literal of this type converts under `.boxy` and reads `spec` at its
	# closed type. Thus the program that converts it also evaluates the
	# instances of `spec` and `lock` that this module holds.
	Count := { n : U64 }.{
		from_numeral : Numeral -> Try(Count, [InvalidNumeral(Str)])
		from_numeral = |numeral| match U64.from_numeral(numeral) {
			Ok(v) => Ok(Count.{ n: v + Defs.describe(Defs.spec, "defs").count_utf8_bytes() })
			Err(err) => Err(err)
		}

		value : Count -> U64
		value = |c| c.n
	}

	count : Defs.Count
	count = Defs.two({})

	go : Str -> Str
	go = |s| "${Defs.describe(Defs.spec, s)} ${Defs.count.value().to_str()}"
}
