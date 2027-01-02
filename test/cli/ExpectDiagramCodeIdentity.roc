# The argument of a Code identity call never runs, so a diagrammed expect
# does not capture it. The call itself is captured. Every form below is an
# identity call: a direct call, a parenthesized callee and a pipe.
ExpectDiagramCodeIdentity := {}.{
	p : Code.Proxy(ExpectDiagramCodeIdentity)
	p = Code.proxy()
}

Plugin : { name : Str, id : Code.PrimId }

plugin : Str, Code.PrimId -> Plugin
plugin = |name, id| { name, id }

conflicts : List(Plugin) -> List(Str)
conflicts = |plugins| match plugins {
	[a, b] => if a.id == b.id ["${a.name} and ${b.name} both lower the same function"] else []
	_ => []
}

expect conflicts([plugin("a", Code.prim(I64.to_str)), plugin("b", Code.prim(I64.to_str))]) == ["a and b both lower the same function"]

expect (Code.prim)(Str.concat) == Code.prim(Str.concat)

expect (Str.concat |> Code.prim) == Code.prim(Str.concat)

expect (Str.concat |> (Code.prim)) == Code.prim(Str.concat)

expect (Str.concat |> Code.prim()) == Code.prim(Str.concat)

expect (Str.concat |> (Code.prim)()) == Code.prim(Str.concat)

# This one fails: the diagram shows each identity call and none of its arguments.
expect Code.prim(Str.concat) == (Str.trim |> Code.prim) or Code.type_id(ExpectDiagramCodeIdentity.p) != Code.type_id(ExpectDiagramCodeIdentity.p)
