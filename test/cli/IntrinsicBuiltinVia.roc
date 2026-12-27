# A builtin function reaches an intrinsic at run time: List.contains needs
# is_eq, and the is_eq of Hit is an intrinsic. The report names the builtin
# function from the builtin module.
Hit := { s : U64 }.{
	is_eq : Hit, Hit -> Bool
}

main! = |args| {
	if args.len() > 100 {
		h : Hit
		h = { s: 1 }
		echo!("run: ${Str.inspect(List.contains([h], h))}\n")
	}
	Ok({})
}
