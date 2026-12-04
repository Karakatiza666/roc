# The literal `1` in `add_one` converts at `Num` under `.boxy`, and the
# conversion reads `Config.plain`. The conversion runs once at compile time
# and once at run time, so its `dbg` prints twice.
import Config

Num := { value : I64 }.{
	from_numeral : Numeral -> Try(Num, [InvalidNumeral(Str)])
	from_numeral = |num| {
		value = (Config.plain.add)(num.digits_before_pt().len().to_i64_wrap())
		dbg value
		Ok({ value: value })
	}

	plus : Num, Num -> Num
	plus = |a, b| { value: a.value + b.value }

	to_i64 : Num -> I64
	to_i64 = |a| a.value
}

add_one = |x| x.plus(1)

main! = |_| {
	five : Num
	five = { value: 5 }
	echo!(add_one(five).to_i64().to_str())
	Ok({})
}
