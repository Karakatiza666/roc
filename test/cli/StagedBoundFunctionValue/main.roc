# A closing use of a generic bound call whose value holds a function
# (design.md "Bound Instance Roots"). The match closes the row, so the root's
# wrapper takes a table, and its needs name the table of the call's worker
# in `Look`. The app's object exports those needs to its importers.
import Look

main! = |_args| {
	echo!("closed: ${closed({})}\n")
	Ok({})
}

closed : {} -> Str
closed = |{}| {
	b = Look.lookup(5.U64)
	match b.value() {
		Ok(f) => f("!")
		Err(NotFound) => "none"
	}
}
