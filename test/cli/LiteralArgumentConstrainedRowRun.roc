# A local generic function with a numeric literal, called with a value whose
# type names a constrained row variable of the enclosing function, and a call
# that fixes the row to a nominal (issue 13085).
#
# A requirement on a row variable is about the whole record that ends in it
# (design.md "Methods On Open Rows"), so the caller supplies a nominal type
# over such a record, and the nominal's method answers the requirement.
Named := { id : Str, name : Str }.{
	describe : Named -> Str
	describe = |n| n.name
}

make : { id : Str, ..new } -> U64 where [new.describe : new -> Str]
make = |whole| {
	built = |x| { count: 1, got: x }
	built(whole).count
}

main! = |_args| {
	row : Named
	row = { id: "a", name: "b" }
	echo!("count: ${make(row).to_str()}")
	Ok({})
}
