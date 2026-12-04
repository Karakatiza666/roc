# roc-lang/roc#13598: `tiny` is a polymorphic constant whose body reads
# `spec` at `tiny`'s own variables. `spec.kind`'s row is a variable of
# `tiny`'s scheme that `tiny`'s type does not reach, so the type of that read
# is fixed only when the graph is sealed. Each instance root of `tiny` names
# the instance of `spec` by its edges (design.md "Polymorphic Constants").
spec : { kind : [Wide, Narrow], inner : [A, B] }
spec = { kind: Wide, inner: A }

tiny : [A, B]
tiny = spec.inner

pick : {} -> [A, B, ..r]
pick = |{}| tiny

main! = |_args| {
	x : [A, B, C]
	x = pick({})
	echo!("${Str.inspect(x)} ${Str.inspect(tiny)}\n")
	Ok({})
}
