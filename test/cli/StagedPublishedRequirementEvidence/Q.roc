# The module of test/cli/StagedPublishedRequirementEvidence/main.roc: `ready`
# asks a parser of its result type through a requirement alias.
Q :: {}.{
	row.Readable : where [row.Json.Parseable([InvalidJson(Str)])]

	Prepared(out) :: { text : Str }.{
		text : Q.Prepared(out) -> Str
		text = |Prepared.(p)| p.text
	}

	ready : (row -> out) -> Q.Prepared(out) where [out.Q.Readable]
	ready = |_f| Prepared.({ text: "rows" })
}
