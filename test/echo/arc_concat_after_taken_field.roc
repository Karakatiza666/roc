# A list field taken out of a call's record result moves into a loop
# variable, and the loop reads the field again through the record. The read
# in the loop is rewritten into an alias of the take, so the loop variable
# shares the list on entry, and the loop's `concat` must keep its runtime
# uniqueness check. Without the check, `concat` grows the list in place under
# the record's later reads.

Cell : [Absent, Txt(Str)]

S : { pre : List(Cell), n : U64 }

settled : S, List(Cell) -> S
settled = |p, inputs| { ..p, pre: p.pre.concat(inputs) }

expanded : S, List(Cell) -> S
expanded = |p, inputs| {
	s = settled(p, inputs)
	var $pre = s.pre
	var $i = 0
	while $i < 4 {
		given = s.pre.get($i) ?? Absent
		$pre = $pre.concat([given, given])
		$i = $i + 1
	}
	{ ..s, pre: $pre }
}

main! = |args| {
	inputs = List.repeat(Txt("an input long enough for the heap ${args.len().to_str()}"), 2)
	r = expanded({ pre: [], n: args.len() }, inputs)
	echo!(Str.inspect((r.pre, inputs)))
	Ok({})
}
