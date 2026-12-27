# Code.prim, Code.type_id and Code.ty_of are called through the name Code.
# A call through a type alias of Code is refused, as a definition, in a pipe
# and in a diagrammed expect.
StagedIdentityAlias := {}.{
	C : Code
}

direct : Code.PrimId
direct = StagedIdentityAlias.C.prim(Str.concat)

piped : Code.PrimId
piped = Str.concat |> StagedIdentityAlias.C.prim

named : Code.PrimId
named = Code.prim(Str.concat)

expect StagedIdentityAlias.C.prim(Str.concat) == named
