# A captured value of an opaque type at a `Code.Binds` site, read only as an
# argument of a call that has a type error. Checking replaces the call with a
# runtime error, so the read does not run and needs no encoder. The compiler
# reports the type error.
app [main!] { pt: "pt/main.roc", pf: platform "../../fx/platform/main.roc" }

import pf.Stdout
import pt.Time

Fmt := [Default].{
	default : () -> Fmt
	default = || Default

	encode_i128 : I128, List(U8) -> Try(List(U8), [])
	encode_i128 = |n, out| Ok(out.concat(n.to_str().to_utf8()))
}

Event : { at : Time, id : I64 }

Stage := {}.{
	render : Code.Binds(Code(Event -> Bool), Fmt) -> Code.Bound(Str)
	render = |code| Code.bound(code, "slots ${Code.graph(code).slots().len().to_str()}")
}

later : Str, Time, Time -> Bool
later = |_label, at, cutoff| cutoff.is_before(at)

after : Time -> Str
after = |cutoff| Stage.render(|e| later(e.id, e.at, cutoff)).value()

main! = || {
	Stdout.line!("after: ${after(Time.from_nanos(41))}")
}
