# roc-lang/roc#13598 at two instances: `S.pick` reads `rows` at its own
# variable and at a row its type does not reach. Each specialization of
# `pick` names its instance through the edge of the use that entered it.
import S

main! = |_args| {
	echo!("${S.pick(1.I64).text()} ${S.pick("x").text()}\n")
	Ok({})
}
