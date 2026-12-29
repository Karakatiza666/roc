# Field access through nested nominal types where a step is an alias
# (design.md "Uncommitted Record Tails", the fork difference that cites
# upstream RFC roc-lang/roc#14884): an alias of a record at the end, an alias
# in the middle, an alias of a nominal and an alias of the outer type. The
# values are built from the argument count, so the reads run at run time.

Wrap(row) := row

Site : { name : Str, seats : U16 }

Member := { name : Str, seats : U16 }

Seat : Member

Inner : Wrap(Site)

Outer : Wrap(Wrap(Site))

at_end : Wrap(Site) -> Str
at_end = |w| w.name

in_middle : Wrap(Inner) -> Str
in_middle = |w| w.name

of_nominal : Wrap(Seat) -> Str
of_nominal = |w| w.name

of_outer : Outer -> Str
of_outer = |w| w.name

seats_of : Wrap(Wrap(Site)) -> U16
seats_of = |{ seats, .. }| seats

rename : Wrap(Site), Str -> Wrap(Site)
rename = |w, n| { ..w, name: n }

main! = |args| {
	n = List.len(args)
	site : Site
	site = { name: "Ada${n.to_str()}", seats: n.to_u16_wrap() }
	one : Wrap(Site)
	one = Wrap.(site)
	mid : Wrap(Inner)
	mid = Wrap.(one)
	seat : Wrap(Seat)
	seat = Wrap.(Member.({ name: "Bo${n.to_str()}", seats: 1 }))
	outer : Outer
	outer = Wrap.(one)
	echo!("${at_end(one)} ${in_middle(mid)} ${of_nominal(seat)} ${of_outer(outer)} ${seats_of(mid).to_str()} ${rename(one, "Cy").name}")
	Ok({})
}
