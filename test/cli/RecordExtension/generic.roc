# A function generic over the row variable of a record extension slot, called
# where the slot holds a record, an alias of a record, and a nested record
# (design.md "Record Row Variables"). A method on the nominal is generic the
# same way. `--specialize=no` (Boxy) runs it too.
app [main!] { pf: platform "../../fx/platform/main.roc" }

import pf.Stdout

Labeled(r) := { label : Str, ..r }.{
	shout : Labeled(r) -> Str
	shout = |item| "${item.label}!"
}
Ref2(r) := { z : I64, ..r }
Tagged(r) : { tag : Str, ..r }

Size : { w : F64, h : F64 }

label_of : Labeled(r) -> Str
label_of = |item| item.label

z_and_tag : Ref2({ tag : Str, ..r }) -> Str
z_and_tag = |item| "${item.tag} ${item.z.to_str()}"

tagged_of : Tagged(r) -> Str
tagged_of = |item| item.tag

box : Labeled(Size)
box = Labeled.{ label: "box", w: 3, h: 4 }

tag : Labeled({ id : U64 })
tag = Labeled.{ label: "tag", id: 7 }

main! = || {
	Stdout.line!("alias: ${label_of(box)} ${box.w.to_str()}")
	Stdout.line!("record: ${label_of(tag)} ${tag.id.to_str()}")
	Stdout.line!("chained: ${z_and_tag(Ref2.{ z: 2, tag: "t", id: 9.U64 })}")
	tagged : Tagged(Size)
	tagged = { tag: "aliased", w: 1, h: 2 }
	Stdout.line!("alias row: ${tagged_of(tagged)}")
	Stdout.line!("method: ${box.shout()} ${tag.shout()}")
}
