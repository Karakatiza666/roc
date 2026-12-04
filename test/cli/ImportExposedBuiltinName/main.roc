# An import may not bind a type under the name of a builtin type
# (`import Foo exposing [Bool]`): that name is reserved, so the import is an
# error, and `Foo`'s own declarations get a warning that they shadow the
# builtin. Checking reports these and the uses of `Foo`'s members that follow,
# and does not panic.
import Foo exposing [Bool, Encoding]

pick : Bool -> Str
pick = |b| match b {
	Bool.Yes => "pick yes"
	Bool.No => "pick no"
	Bool.True => "pick true"
}

main! = |_args| {
	echo!(Bool.show(Bool.Yes))
	echo!(Bool.show(Bool.True))
	echo!(pick(Bool.No))
	echo!(Encoding.name(Encoding.Fancy))
	Ok({})
}
