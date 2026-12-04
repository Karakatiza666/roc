# A generic function calls `f`, a method bound to `make({})`, a polymorphic
# callable binding, through its dictionary. The dictionary restores the
# binding's instance at `Made, Str -> (U8, Str -> Str)`.
make = |{}| |_self, x| |_v, s| Str.concat(x, s)

Made := { row : Str }.{
	f = make({})
}

call_f = |m| m.f("a")(1.U8, "b")

main! = |_args| {
	m : Made
	m = Made.({ row: "x" })
	echo!("${call_f(m)}\n")
	Ok({})
}
