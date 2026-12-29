# `to_inspect` of `Held` is bound to a computed callable of another module
# that has a Code inventory. Only the generic `Held.wrap` reads it, at an
# owner over its own variable, and no module holds `Held(U8)`. The table
# comes from the entry of the use's table for the edge that `wrap` holds.
import Held

main! = |_args| {
	echo!("wrap: ${Held.wrap(1.U8)}\n")
	Ok({})
}
