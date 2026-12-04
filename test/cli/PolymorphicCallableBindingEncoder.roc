# Issue 13585: `encoder_for` is bound to `make({})`, a polymorphic callable
# binding. `Json.to_str` reaches it through a dictionary, which must restore
# the binding's instance at the type the dictionary calls it at.
make = |{}| |encoding| |_value, state| Json.encode_str(encoding, "plain", state)

Made(r) := { row : r }.{
	encoder_for = make({})
}

main! = |_args| {
	made : Made(Str)
	made = Made.({ row: "x" })
	echo!("made: ${Json.to_str(made)}\n")
	Ok({})
}
