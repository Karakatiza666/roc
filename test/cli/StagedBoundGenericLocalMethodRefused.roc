# A generic function whose `Code.Bound` call dispatches to a method of a
# type declared in the function body. The method reads a value of the body,
# which is an error of its own, and checking does not promote it, so the
# call reads a local procedure that only the function's declaration context
# can call, and it is refused too (design.md "Bound Instance Roots").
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

fetch = |least, hay| {
	Name := [Name(Str)].{
		text = |Name.Name(s)| if (Str.contains(s, hay)) "a" else "b"
	}
	Q.from(Name.Name("x").text()).filter(|m| m > least).ready()
}

main! = |_args| {
	a : Code.Bound(Try(Str, [NotFound, Other]))
	a = fetch(1, "x")
	echo!("${show(a)}\n")
	Ok({})
}
