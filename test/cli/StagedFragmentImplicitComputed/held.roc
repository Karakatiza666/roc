# `to_inspect` of `Held` is bound to a computed callable with a Code
# inventory, and only `Held.wrap` reads it, at an owner over its own
# variable. Each caller's owner type has its own description.
import Held
import Mk

main! = |_args| {
	held : Held.Held(Str)
	held = Held.Held.({ row: "x" })
	echo!("direct: ${Mk.make({})(held)}\n")
	echo!("wrap: ${Held.wrap("x")}\n")
	echo!("second: ${Held.wrap(1.U8)}\n")
	Ok({})
}
