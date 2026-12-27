# Field access through nested nominal types (design.md "Uncommitted Record
# Tails", the fork difference that cites upstream RFC roc-lang/roc#14884):
# reads, a `..` pattern, an open record parameter and record updates read
# through one and two nominal layers. The values are built from the argument
# count, so the reads run at run time.

Member := { name : Str, seats : U16 }

Linked(row) := row.{
	name : Linked(row) -> Str
	name = |_l| "method"
}

get_name = |r| r.name

seats_of : Linked(Member) -> U16
seats_of = |{ seats, .. }| seats

rename : Linked(Member), Str -> Linked(Member)
rename = |l, n| { ..l, name: n }

rename_deep : Linked(Linked(Member)), Str -> Linked(Linked(Member))
rename_deep = |l, n| { ..l, name: n, seats: l.seats + 1 }

main! = |args| {
	n = List.len(args)
	member : Member
	member = { name: "Ada${n.to_str()}", seats: n.to_u16_wrap() }
	one : Linked(Member)
	one = Linked.(member)
	two : Linked(Linked(Member))
	two = Linked.(one)
	renamed = rename(one, "Bo")
	deep = rename_deep(two, "Cy")
	echo!("${one.name} ${one.name()} ${get_name(one)} ${seats_of(one).to_str()} ${two.name} ${renamed.name} ${renamed.seats.to_str()} ${deep.name} ${deep.seats.to_str()}")
	Ok({})
}
