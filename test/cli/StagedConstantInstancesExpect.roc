# A polymorphic constant that holds a function with a Code site (design.md "Code Instance
# Tables": an instance root carries the table of its instance), with an
# `expect` that fails. Each closed instance is computed at compile time, but
# only the canonical instance reports the `expect` (design.md "Polymorphic
# Constants"), so the failure is reported once.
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
	expect "named" == "other"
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
