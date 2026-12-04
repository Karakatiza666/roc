# A polymorphic constant that holds a function with a Code site (design.md "Code Instance
# Tables": an instance root carries the table of its instance). Each closed
# instance is computed once, at compile time, and its site is described at
# the types of that instance: two closed uses, a use at the open type of a
# generic function that a call closes, and the canonical instance. The
# `dbg` in the constant runs once, in the canonical instance.
Q(row) := { log : Str }.{
	filter : Q(row), Code(row -> Bool) -> Q(row)
	filter = |q, code| Q.({ log: "${q.log} | ${fields(code.graph().root_row().params)}" })

	show : Q(row) -> Str
	show = |q| q.log
}

fields = |params| match params {
	[Record(entries)] => Str.join_with(entries.map(|f| "${f.name}:${Str.inspect(f.ty)}"), ",")
	_ => "other"
}

from : Str -> Q(row)
from = |name| Q.({ log: name })

named_only : Q({ name : Str, ..r }) -> Q({ name : Str, ..r })
named_only = |q| q.filter(|x| x.name != "")

named = {
	dbg "named"
	{ only: named_only }
}

at_open : Q({ name : Str, ..r }) -> Str
at_open = |q| (named.only)(q).show()

main! = |_args| {
	pets : Q({ id : Str, name : Str })
	pets = from("pet")
	people : Q({ age : U8, name : Str })
	people = from("person")
	city : Q({ city : Str, name : Str })
	city = from("city")
	echo!("pets: ${(named.only)(pets).show()}\n")
	echo!("people: ${(named.only)(people).show()}\n")
	echo!("open: ${at_open(city)}\n")
	Ok({})
}
