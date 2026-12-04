# A minimal translator: `|x| x + 1` becomes SQL text, and any other operation
# is refused with `Code.refuse_or`. When the compiler runs a translator, a
# refusal stops the build. When the program runs it, the fallback is the
# result.
Calc :: {}.{
	to_sql : Str, Code(F64 -> F64) -> Str
	to_sql = |label, code| {
		row = code.graph().root_row()
		match Calc.root(row) {
			Ok(text) => "${label}: ${text}"
			Err({ node, why }) => code.refuse_or({ row: row.id, node }, why, |_| "${label}: refused: ${why}")
		}
	}

	# The same translation, with an `Err` as the fallback.
	to_sql_try : Code(F64 -> F64) -> Try(Str, [Unsupported(Str)])
	to_sql_try = |code| {
		row = code.graph().root_row()
		match Calc.root(row) {
			Ok(text) => Ok(text)
			Err({ node, why }) => code.refuse_or({ row: row.id, node }, why, |_| Err(Unsupported(why)))
		}
	}

	# The same translation, with no value for a refusal: the program crashes.
	to_sql_or_crash : Code(F64 -> F64) -> Str
	to_sql_or_crash = |code| {
		row = code.graph().root_row()
		match Calc.root(row) {
			Ok(text) => text
			Err({ node, why }) => code.refuse_or({ row: row.id, node }, why, |_| crash why)
		}
	}

	# A translator that calls another one on the same `Code`.
	wrapped : Str, Code(F64 -> F64) -> Str
	wrapped = |label, code| "wrapped(${Calc.to_sql(label, code)})"

	# The same translation through each view of the description.
	inlined : Str, Code.Inlined(F64 -> F64) -> Str
	inlined = |label, code| {
		row = code.inline().root_row()
		match Calc.root(row) {
			Ok(text) => "${label}: ${text}"
			Err({ node, why }) => code.refuse_or({ row: row.id, node }, why, |_| "${label}: inline refused: ${why}")
		}
	}

	outlined : Str, Code.Outlined(F64 -> F64) -> Str
	outlined = |label, code| {
		row = code.outline().root_row()
		match Calc.root(row) {
			Ok(text) => "${label}: ${text}"
			Err({ node, why }) => code.refuse_or({ row: row.id, node }, why, |_| "${label}: outline refused: ${why}")
		}
	}

	lawful : Str, Code.Lawful(F64 -> F64) -> Str
	lawful = |label, code| {
		row = code.graph().root_row()
		match Calc.root(row) {
			Ok(text) => "${label}: ${text}"
			Err({ node, why }) => code.refuse_or({ row: row.id, node }, why, |_| "${label}: lawful refused: ${why}")
		}
	}

	root : Code.Row -> Try(Str, { node : U32, why : Str })
	root = |row| match row.body.end {
		Value([Node(index)]) => Calc.node_sql(row, index)
		Value([Param(_)]) => Ok("x")
		_ => Err({ node: 0, why: "this body has no SQL form" })
	}

	node_sql : Code.Row, U32 -> Try(Str, { node : U32, why : Str })
	node_sql = |row, index| match row.node(index).op {
		Prim({ method, .. }) if method == "plus" => Ok("x + 1")
		Prim({ method, .. }) => Err({ node: index, why: "`${method}` has no SQL form" })
		_ => Err({ node: index, why: "this node has no SQL form" })
	}
}
