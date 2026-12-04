# The query module of test/cli/StagedPublishedRequirementRoot/main.roc: a
# small translator whose `ready` asks a parser of the row type, from another
# module, as a deferred generated codec requirement.
Q :: {}.{
	row.Readable : where [row.Json.Parseable([InvalidJson(Str)])]

	Db(d) :: {}.{}

	d.Dialect : where [d.dialect_name : d -> Str]

	Table(db, row) :: { name : Str }.{}

	Query(db, row) :: { name : Str }.{
		select : Q.Query(db, row), Code(row -> out) -> Q.Selected(db, out)
		select = |Query.(q), code| Selected.({ text: "${q.name} rows ${code.graph().rows().len().to_str()}" })
	}

	Selected(db, out) :: { text : Str }.{
		ready : Q.Selected(db, out) -> Q.Prepared(db, out) where [out.Q.Readable]
		ready = |Selected.(s)| Prepared.(Code.Bound.of(s.text))
	}

	Prepared(db, out) :: Code.Bound(Str).{
		text : Q.Prepared(db, out) -> Str
		text = |Prepared.(b)| b.value()

		params : Q.Prepared(Q.Db(d), out) -> Str where [d.Q.Dialect]
		params = |Prepared.(b)| b.value()
	}

	table : Str -> Q.Table(db, row)
	table = |name| Table.({ name: name })

	from : Q.Table(Q.Db(d), row) -> Q.Query(Q.Db(d), row) where [d.Q.Dialect]
	from = |Table.(t)| Query.({ name: t.name })

	null : Try(a, [MissingField]) -> Try(a, [Null])
	null = |t| t.map_err(|_| Null)
}
