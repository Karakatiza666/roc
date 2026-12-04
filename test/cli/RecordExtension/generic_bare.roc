# A function generic over `r` in `Ref(r) := { ..r }`, a nominal that is only
# its extension, called where `r` is a record and an alias of a record
# (design.md "Record Row Variables"). The Monotype lowering runs it. Boxy
# (`--specialize=no`) does not yet lower a record that is only a row variable
# (`{ ..r }`).
app [main!] { pf: platform "../../fx/platform/main.roc" }

import pf.Stdout

Ref(r) := { ..r }

Size : { w : F64, h : F64 }

kind_of : Ref(r) -> Str
kind_of = |_item| "ref"

w_of : Ref({ w : F64, ..r }) -> F64
w_of = |item| item.w

main! = || {
	id : Ref({ id : U64 })
	id = Ref.{ id: 7 }
	size : Ref(Size)
	size = Ref.{ w: 3, h: 4 }
	Stdout.line!("record: ${kind_of(id)} ${id.id.to_str()}")
	Stdout.line!("alias: ${kind_of(size)} ${w_of(size).to_str()}")
}
