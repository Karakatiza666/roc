# A generic function whose `Code.Bound` call reads a local procedure that
# checking does not promote. Only the declaration context of the function can
# call it, so no closing use can bind the call's inputs, and the call is
# refused (design.md "Bound Instance Roots").
Q := [Q(Str)].{
	from : Str -> Q
	from = |name| Q(name)

	filter : Q, Code(U16 -> Bool) -> Q
	filter = |Q(text), code| Q("${text} where slots ${Code.graph(code).slots().len().to_str()} from ${code.first_slot().to_str()}")

	ready : Q -> Code.Bound(Try(Str, [NotFound, ..e]))
	ready = |Q(text)| Code.Bound.of(Ok(text))
}

# `pick` reads `near`, which captures `hay`, so checking does not promote
# `pick`, and the call reads a local procedure of fetch.
fetch = |least, hay| {
	near = |_| Str.contains(hay, "x")
	pick = |u| if (near(u)) "a" else "b"
	Q.from(pick({})).filter(|m| m > least).ready()
}

show = |bound| {
	text = match bound.value() {
		Ok(t) => t
		Err(_) => "err"
	}
	"${text} inputs ${Str.inspect(bound.inputs())}"
}

main! = |_args| {
	a : Code.Bound(Try(Str, [NotFound, Other]))
	a = fetch(1, "x")
	echo!("${show(a)}\n")
	Ok({})
}
