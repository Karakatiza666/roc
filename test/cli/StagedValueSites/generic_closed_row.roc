# A generic bound call whose result holds a tag union that the annotation
# writes in an output position, so the row is open. The use's match closes
# the row, so the root of the closing use has a closed row node in its
# wrapper's scope. The holder's frame reads that tag union as the plain one.
app [main!] { pf: platform "../../fx/platform/main.roc" }

import pf.Stdout

find : Code(a) -> Code.Bound(Try(Str, [NotFound]))
find = |code| Code.bound(code, Ok("found"))

lookup : a -> Code.Bound(Try(Str, [NotFound]))
lookup = |k| find(k)

main! = || {
	b = lookup(1.U64)
	text = match b.value() {
		Ok(s) => s
		Err(NotFound) => "none"
	}
	Stdout.line!("lookup: ${text} inputs ${Str.inspect(b.inputs())}")
}
