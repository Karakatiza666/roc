# roc-lang/roc#13598 across modules: `Duck.spec` reads `Pg.spec` at its own
# variables, and `Pg.spec.kind`'s row is a variable of `Duck.spec`'s scheme
# that `Duck.spec`'s type does not reach.
import Duck

main! = |_args| {
	echo!("${Duck.spec.name} ${Duck.spec.adapter.max_params.to_str()}\n")
	Ok({})
}
