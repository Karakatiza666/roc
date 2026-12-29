# A generic function whose `Code.Bound` call reads a local helper outside
# its sites. Checking promotes the helper, so only the call's type ties the
# call to the function, and each closing use binds the call's inputs at its
# own instance (design.md "Bound Instance Roots").
Q := [Q(Str)].{
	from : Str -> Q
	from = |name| Q(name)

	filter : Q, Code(U16 -> Bool) -> Q
	filter = |Q(text), code| Q("${text} where slots ${Code.graph(code).slots().len().to_str()} from ${code.first_slot().to_str()}")

	ready : Q -> Code.Bound(Try(Str, [NotFound, ..e]))
	ready = |Q(text)| Code.Bound.of(Ok(text))
}

# The helper refers to nothing of fetch, so checking promotes it.
fetch = |least, most| {
	name = |_| "meds"
	Q.from(name({})).filter(|m| m > least).filter(|m| m < most).ready()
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
	a = fetch(1, 9)
	b : Code.Bound(Try(Str, [NotFound]))
	b = fetch(2, 8)
	echo!("${show(a)}\n${show(b)}\n")
	Ok({})
}
