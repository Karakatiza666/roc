# A numeral root at a forward edge: `twice(1.U64, v)` in the generic `g`
# fixes the numeral's type, but not `g`'s own variable, and `twice` has a
# Code inventory (its generic bound call). The root's chain enters `twice`
# with no table: the conversion reads no Code site. The bound call's own
# root is at `main!`'s closing uses of `g`.
import St

shown_bound : Code.Bound(Str) -> Str
shown_bound = |b| "${b.value()} inputs ${Str.inspect(b.inputs())}"

twice = |k, _b| St.bind(k * 2)

g : b -> Str
g = |v| shown_bound(twice(1.U64, v))

main! = |_args| {
	echo!("str: ${g("s")}\n")
	echo!("i8: ${g(3.I8)}\n")
	Ok({})
}
