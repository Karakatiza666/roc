# A generic template, and a constant with no annotation that calls it.
# The module publishes its interface before its other bodies are checked, and
# the constant's body is one the interface depends on, so checking it reads the
# module's templates before the rest of the module is checked.

Gen := {}.{
	## A template whose type has a variable.
	pair : a -> Code(a -> (a, a))
	pair = |v| |x| (v, x)

	## No annotation: the interface needs this body's type.
	paired = Gen.pair("s")
}
