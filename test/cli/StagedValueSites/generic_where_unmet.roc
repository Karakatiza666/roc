# A generic bound call in a generalized local function. The site's type is a
# record with a row variable (from `q.w`), and the callee's where clause asks
# for `from_numeral`, a method that does not take the value first. Checking
# does not keep such a requirement on the row, so it reports the missing
# method at the call and replaces the site with a runtime error. The call then
# binds nothing: a report, not a compiler crash.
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

main! = || {
	pad : Pad
	pad = { x: 1, w: 2, y: 3 }
	Stdout.line!("local: ${local(pad)}")
}
