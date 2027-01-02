# A translator that binds the inputs of a Code value.
St := {}.{
	bind : Code(a) -> Code.Bound(Str)
	bind = |code| Code.bound(code, "rows ${Code.graph(code).rows().len().to_str()}")
}
