# A polymorphic constant whose whole right side is a `Code.Bound` call
# (design.md "Bound Instance Roots"). The call is a generic bound call of the
# constant, so each closed instance binds the call's inputs at its own type.
# `Shop.by_price` is read at two closed instances. A private constant of
# `Shop` that reads another private constant is read at a third through a
# generic function.
import Shop

plain : Shop.Sorted({ price : I64, rating : Try(I64, [Null]) }) -> Str
plain = |sorted| Shop.text(sorted)

missing : Shop.Sorted({ price : I64, rating : Try(I64, [Null, Missing]) }) -> Str
missing = |sorted| Shop.text(sorted)

hidden : Shop.Sorted({ price : I64, rating : Try(I64, [Hidden, Null]) }) -> Str
hidden = |sorted| Shop.text(sorted)

main! = |_args| {
	echo!("plain: ${plain(Shop.by_price)}\n")
	echo!("missing: ${missing(Shop.by_price)}\n")
	echo!("hidden: ${hidden(Shop.rated({}))}\n")
	Ok({})
}
