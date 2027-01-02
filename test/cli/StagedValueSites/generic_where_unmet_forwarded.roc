# generic_where_unmet.roc, with the local function's template reached
# through one more generic function. The call binds nothing, and the
# program gets the one report of the missing method.
app [main!] { pf: platform "../../fx/platform/main.roc" }

import pf.Stdout

Pad := { x : U8, w : U16, y : U64 }.{
	to_inspect : Pad -> Str
	to_inspect = |p| "<pad ${p.w.to_str()}>"

	from_numeral : Numeral -> Try(Pad, [InvalidNumeral(Str)])
	from_numeral = |_| Ok({ x: 9, w: 8, y: 7 })
}

bind_str : Code(a) -> Code.Bound(Str) where [a.from_numeral : Numeral -> Try(a, [InvalidNumeral(Str)])]
bind_str = |code| {
	v : a
	v = 5
	Code.bound(code, Str.inspect(v))
}

local = |p| {
	inner = |q| {
		_w = q.w
		bind_str(q)
	}
	inner(p).value()
}

forwarded = |p| local(p)

main! = || {
	pad : Pad
	pad = { x: 1, w: 2, y: 3 }
	Stdout.line!("local: ${local(pad)}")
	Stdout.line!("forwarded: ${forwarded(pad)}")
}
