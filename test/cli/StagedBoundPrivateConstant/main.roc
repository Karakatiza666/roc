# Generic bound calls whose template reads a private constant or a private
# function of its module (design.md "Bound Instance Roots"). The root of each
# closing use calls the worker the holder's object defines for the call, so
# no lowering of this app reads what `Look` does not expose.
import Look

main! = |_args| {
	echo!("lookup: ${Look.text(Look.lookup(1.U64))}\n")
	(first, second) = Look.pair(2.I32, 3.U16)
	echo!("pair: ${Look.text(first)}, ${Look.text(second)}\n")
	echo!("loud: ${Look.text(Look.loud(4.I8))}\n")
	echo!("own: ${Look.own({})}\n")
	Ok({})
}
