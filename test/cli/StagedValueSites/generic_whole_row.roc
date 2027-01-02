# A generic bound call whose holder has a row node that the call's result
# does not mention. The worker takes that row node from the holder's frames,
# so it reads the nominal's methods there.
Pad := { x : U8, w : U16, y : U64 }.{
	to_inspect : Pad -> Str
	to_inspect = |p| "<pad ${p.w.to_str()}>"

	from_numeral : Numeral -> Try(Pad, [InvalidNumeral(Str)])
	from_numeral = |_| Ok({ x: 9, w: 8, y: 7 })
}

bind_num : Code(a) -> Code.Bound(a) where [a.from_numeral : Numeral -> Try(a, [InvalidNumeral(Str)])]
bind_num = |code| {
	v : a
	v = 5
	Code.bound(code, v)
}

bind_str : Code(a) -> Code.Bound(Str) where [a.from_numeral : Numeral -> Try(a, [InvalidNumeral(Str)])]
bind_str = |code| {
	v : a
	v = 5
	Code.bound(code, Str.inspect(v))
}

in_result : { w : U16, ..r } -> Code.Bound({ w : U16, ..r }) where [r.from_numeral : Numeral -> Try(r, [InvalidNumeral(Str)])]
in_result = |p| bind_num(p)

not_in_result : { w : U16, ..r } -> Code.Bound(Str) where [r.from_numeral : Numeral -> Try(r, [InvalidNumeral(Str)])]
not_in_result = |p| bind_str(p)

forwarded : { w : U16, ..r } -> Code.Bound(Str) where [r.from_numeral : Numeral -> Try(r, [InvalidNumeral(Str)])]
forwarded = |p| not_in_result(p)

main! = |_args| {
	pad : Pad
	pad = { x: 1, w: 2, y: 3 }
	echo!("in result: ${Str.inspect(in_result(pad).value())}\n")
	echo!("not in result: ${not_in_result(pad).value()}\n")
	echo!("forwarded: ${forwarded(pad).value()}\n")
	Ok({})
}
