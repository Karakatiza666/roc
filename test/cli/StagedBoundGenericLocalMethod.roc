# A generic function whose `Code.Bound` call dispatches to a method of a
# type declared in the function body. The method reads nothing of the body,
# so checking promotes it, and each closing use binds the call's inputs at its
# own instance (design.md "Bound Instance Roots").
Q := [Q(Str)].{
	from : Str -> Q
	from = |name| Q(name)

	filter : Q, Code(U16 -> Bool) -> Q
	filter = |Q(text), code| Q("${text} ${Code.graph(code).slots().len().to_str()}")

	ready : Q -> Code.Bound(Try(Str, [NotFound, ..e]))
	ready = |Q(text)| Code.Bound.of(Ok(text))
}

show = |bound| {
	text = match bound.value() {
		Ok(t) => t
		Err(_) => "err"
	}
	"${text} inputs ${Str.inspect(bound.inputs())}"
}

fetch = |least| {
	Name := [Name(Str)].{
		text = |Name.Name(s)| s
	}
	Q.from(Name.Name("meds").text()).filter(|m| m > least).ready()
}

main! = |_args| {
	a : Code.Bound(Try(Str, [NotFound, Other]))
	a = fetch(1)
	b : Code.Bound(Try(Str, [NotFound]))
	b = fetch(2)
	echo!("${show(a)}\n${show(b)}\n")
	Ok({})
}
