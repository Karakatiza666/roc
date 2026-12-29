## Dependency module for DefaultForeign.roc: a query whose filter holds a
## Code site.
DefaultQ(row) := { log : Str }.{
	filter : DefaultQ(row), Code(row -> Bool) -> DefaultQ(row)
	filter = |q, code| DefaultQ.({ log: "${q.log}|${Code.graph(code).rows().len().to_str()}" })

	show : DefaultQ(row) -> Str
	show = |q| q.log

	from : Str -> DefaultQ(row)
	from = |name| DefaultQ.({ log: name })
}
