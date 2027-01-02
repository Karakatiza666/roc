# A generic function whose `Code.Bound` call compares two records. The
# derived `is_eq` calls a method of a type declared in the function body,
# which names the function's variable `row`, so checking does not promote it.
# The call reads a local procedure that only the function's declaration
# context can call, and it is refused (design.md "Bound Instance Roots").
Q(row) := [Q(Str)].{
	from : Str -> Q(row)
	from = |name| Q(name)

	filter : Q(row), Code(U16 -> Bool) -> Q(row)
	filter = |Q(text), code| Q("${text} ${Code.graph(code).slots().len().to_str()}")

	ready : Q(row) -> Code.Bound(Try(List(row), [NotFound]))
	ready = |Q(_)| Code.Bound.of(Ok([]))
}

fetch : U16 -> Code.Bound(Try(List(row), [NotFound]))
fetch = |least| {
	Name := [Name(List(row))].{
		is_eq : Name, Name -> Bool
		is_eq = |Name.Name(a), Name.Name(b)| a.len() == b.len()
	}
	Q.from(if { n: Name.Name([]) } == { n: Name.Name([]) } "meds" else "other").filter(|m| m > least).ready()
}

show = |bound| "${Str.inspect(bound.value().map_ok(List.len))} inputs ${Str.inspect(bound.inputs())}"

main! = |_args| {
	a : Code.Bound(Try(List(U64), [NotFound]))
	a = fetch(1)
	b : Code.Bound(Try(List(Str), [NotFound]))
	b = fetch(2)
	echo!("${show(a)}\n${show(b)}\n")
	Ok({})
}
