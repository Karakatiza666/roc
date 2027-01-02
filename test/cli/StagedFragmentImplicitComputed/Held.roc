# A type whose `to_inspect` is bound to a computed callable of another
# module that holds a Code site, and a generic function that inspects the
# type at its own variable.
import Mk

Held(r) := { row : r }.{
	to_inspect = Mk.make({})

	wrap : a -> Str
	wrap = |r| Str.inspect(Held.({ row: r }))
}
