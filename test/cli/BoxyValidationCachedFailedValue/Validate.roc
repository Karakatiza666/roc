# Run second, with the cache `Warm.roc` filled: the literal `1` in `add_one`
# converts at `Num` under `.boxy`, and the conversion reads the failed
# `Config.bad`, whose crash the cached `Config` reported.
import Config

Num := { value : I64 }.{
	from_numeral : Numeral -> Try(Num, [InvalidNumeral(Str)])
	from_numeral = |_| Ok({ value: Config.bad })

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
