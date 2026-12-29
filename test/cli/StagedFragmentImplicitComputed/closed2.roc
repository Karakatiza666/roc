# `to_inspect` of `Held` is bound to a computed callable of another module
# that has a Code inventory. Only this module holds the closed owner type,
# so the instance root in `Held`'s wrapper reads the table this module
# recorded for it.
import Held

main! = |_args| {
	held : Held.Held(Str)
	held = Held.Held.({ row: "x" })
	echo!("inspect: ${Str.inspect(held)}\n")
	Ok({})
}
