# A use of a constant at a `Code.Binds(Code(a), fmt)` position whose `a` is
# another record than the constant's type is a type mismatch at the argument
# (R12). See polymorphic_constant.roc for the accepted side.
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

# The field `m` is a `Try`, not the `List(I64)` the position asks for.
try_row : { d : Id, m : Try(I64, [Null]) }
try_row = { d: Id.new(2), m: Ok(7) }

known : {} -> U64
known = |{}| Stage.take_at(try_row).value()

main! = || {
	Stdout.line!("known: ${known({}).to_str()}")
}
