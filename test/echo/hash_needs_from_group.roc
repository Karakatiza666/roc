# A derived hash of a type whose own `to_hash` calls back into the recursive
# group that hashes it. The method shares what the group requires, so inside
# the group its `7` has the type the group is called at.
hashed = |n, v| {
	if n == 0 {
		Json.to_str({ v: v })
	} else {
		keys = Set.from_list([{ k: Hk.L(1), n: n }, { k: Hk.L(2), n: n }])
		"${keys.len().to_str()} ${Json.to_str({ v: v })}"
	}
}

Hk := [L(U8)].{
	is_eq = |Hk.L(a), Hk.L(b)| a == b
	to_hash = |Hk.L(_), hasher| hashed(0, 7).to_hash(hasher)
}

main! = |_| {
	echo!("${hashed(0, 3.U8)} ${hashed(1, 3.U8)}\n")
	Ok({})
}
