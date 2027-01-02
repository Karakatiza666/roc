# A derived parser fills a missing field with a default that holds a use of
# a function with a Code site at its own type variables.
DefaultParserRefused :: [].{}

seen : List(a), Code(a -> Bool) -> List(a)
seen = |items, code| if Code.graph(code).rows().len() > 0 items else []

helper : {} -> List(a)
helper = |_| seen([], |_x| Bool.True)

Row(a) := { name : Str, items : List(a) ?? helper({}) }.{
	parser_for : _
}

expect {
	result : Try(Row(U8), [InvalidJson(Str)])
	result = Json.parse("{\"name\":\"a\"}")
	match result {
		Ok(_) => Bool.True
		Err(_) => Bool.False
	}
}
