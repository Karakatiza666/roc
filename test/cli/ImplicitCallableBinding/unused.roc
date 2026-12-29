# `is_eq` of `Par` is bound to a polymorphic callable binding, and nothing
# compares two `Par` values. The binding's own body composes the descriptor
# of `Par(a)` at its variable, which reads the instance its callers pass.
Par(r) := { row : r }.{
	is_eq = same({})
}

same : {} -> (Par(a), Par(a) -> Bool)
same = |{}| |_p, _q| Bool.True

main! = |_args| {
	echo!("hi\n")
	Ok({})
}
