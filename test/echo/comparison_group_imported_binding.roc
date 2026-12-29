# A derived comparison in a recursive group, whose component method is
# another module's polymorphic callable binding. The comparison is at the
# group's own type, so each use of the group gives the method its instance.
import GroupPar

walk = |n, x| {
	if (n == 0)
		"end"
	else if ({ k: GroupPar.GroupPar.({ row: x }), n: n } == { k: GroupPar.GroupPar.({ row: x }), n: n })
		"same ${walk(n - 1, x)}"
	else
		"differs"
}

main! = |_| {
	echo!("${walk(2, "a")} ${walk(1, 3.U8)}\n")
	Ok({})
}
