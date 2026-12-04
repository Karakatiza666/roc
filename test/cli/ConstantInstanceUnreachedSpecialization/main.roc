# roc-lang/roc#13598 in a specialization: `S.search` reads the polymorphic
# constant `items`, whose `NewItem` row is a variable of `search`'s scheme
# that `search`'s type does not reach. The specialization of `search` names
# the instance through the edge of the use that entered it.
import S

main! = |_args| {
	echo!("${S.search({}).text()}\n")
	Ok({})
}
