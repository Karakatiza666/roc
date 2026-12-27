# An instance root at a held implicit edge: `Str.inspect` of `Pair(U8, b)`
# in the generic `wrap` calls `to_inspect` at an owner over `wrap`'s
# variable. The edge forwards its instance (an entry of `wrap`'s inventory),
# and the root of the constant that `make` reads at `x = U8` reads its own
# table.
import Pair

wrap : b -> Str
wrap = |v| Str.inspect(Pair.Pair.({ a: 1.U8, b: v }))

main! = |_args| {
	echo!("wrap: ${wrap("s")}\n")
	Ok({})
}
