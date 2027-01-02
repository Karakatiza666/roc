# A use of a polymorphic constant at a `Code.Binds` position (R12). The use's
# node holds the `Code(a)` of the parameter, but the value the use reads has
# the type `a`. The constant is evaluated at that type, not at `Code(a)`. The
# record holds an opaque type, so the fixed value is one encoded input slot.
app [main!] { pf: platform "../../fx/platform/main.roc" }

import pf.Stdout

Id :: { n : I64 }.{
	new : I64 -> Id
	new = |n| Id.({ n: n })

	encoder_for : Fmt -> (Id, List(U8) -> Try(List(U8), []))
	encoder_for = |_| |Id.(x), out| Fmt.encode_i64(x.n, out)
}

# The translator's format: it writes each number as its decimal digits.
Fmt := [Default].{
	default : () -> Fmt
	default = || Default

	rename_field : Fmt, Str -> Str
	rename_field = |_, name| name

	encode_i64 : I64, List(U8) -> Try(List(U8), [])
	encode_i64 = |n, out| Ok(out.concat(n.to_str().to_utf8()))

	encode_null : List(U8) -> Try(List(U8), [])
	encode_null = |out| Ok(out)

	encode_list : List(U8), U64, (List(U8), (List(U8), (List(U8) -> Try(List(U8), [])) -> Try(List(U8), [])) -> Try(List(U8), [])) -> Try(List(U8), [])
	encode_list = |out, _, items| items(out, |o, write| write(o))

	encode_tag : List(U8), Str, U64, (List(U8), (List(U8), (List(U8) -> Try(List(U8), [])) -> Try(List(U8), [])) -> Try(List(U8), [])) -> Try(List(U8), [])
	encode_tag = |out, _, _, items| items(out, |o, write| write(o))

	encode_record : List(U8), U64, (List(U8), (List(U8), Str, (List(U8) -> Try(List(U8), [])) -> Try(List(U8), [])) -> Try(List(U8), [])) -> Try(List(U8), [])
	encode_record = |out, _, fields| fields(out, |o, _, write| write(o))
}

Stage := {}.{
	# The position's `a` is known: a record with a list of numbers.
	take_at : Code.Binds(Code({ d : Id, m : List(I64) }), Fmt) -> Code.Bound(U64)
	take_at = |code| Code.bound(code, Code.graph(code).slots().len())

	# The position's `a` is a variable.
	take : Code.Binds(Code(v), Fmt) -> Code.Bound(U64)
	take = |code| Code.bound(code, Code.graph(code).slots().len())

	show : Code.Value -> Str
	show = |value| match value {
		Encoded(bytes) => "Encoded(${Str.from_utf8_lossy(bytes)})"
		_ => "other"
	}
}

shown : Code.Bound(U64) -> Str
shown = |bound| "slots ${bound.value().to_str()}: ${Str.join_with(bound.inputs().map(Stage.show), ", ")}"

# A constant whose type has a variable.
empty_row : { d : Id, m : List(a) }
empty_row = { d: Id.new(1), m: [] }

# A constant with a tag union in a nominal type.
try_row : { d : Id, m : Try(I64, [Null]) }
try_row = { d: Id.new(2), m: Ok(7) }

known : {} -> Str
known = |{}| shown(Stage.take_at(empty_row))

free : {} -> Str
free = |{}| shown(Stage.take(try_row))

annotated : {} -> Str
annotated = |{}| {
	x : { d : Id, m : List(I64) }
	x = empty_row
	shown(Stage.take(x))
}

# A constant that holds the record in a field, read through a destructure.
pair : { row : { d : Id, m : List(a) }, count : U64 }
pair = { row: { d: Id.new(3), m: [] }, count: 0 }

destructured : {} -> Str
destructured = |{}| {
	{ row, count: _ } = pair
	shown(Stage.take_at(row))
}

main! = || {
	Stdout.line!("known: ${known({})}")
	Stdout.line!("free: ${free({})}")
	Stdout.line!("annotated: ${annotated({})}")
	Stdout.line!("destructured: ${destructured({})}")
}
