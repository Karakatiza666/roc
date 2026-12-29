# An instance root at a forward edge: `f(1.U8, v)` in the generic `g` fixes
# the variable of `f` that the constant reads, but not `g`'s own variable.
# The root's type is closed, the edge's own substitution is open, so the
# root reads its own table, the constant's at the root's type. `h` reads a
# constant of another module the same way.
import Preds

Q(row) := { log : Str }.{
	filter : Q(row), Code(row -> Bool) -> Q(row)
	filter = |q, code| Q.({ log: "${q.log} | ${Str.inspect(code.graph().root_row().params)}" })

	show : Q(row) -> Str
	show = |q| q.log
}

of : row -> Q(row)
of = |_row| Q.({ log: "of" })

keep : Q(row) -> Q(row)
keep = |q| q.filter(|_r| Bool.True)

pred = { only: keep }

f : x, y -> Str
f = |a, _b| (pred.only)(of(a)).show()

g : b -> Str
g = |v| f(1.U8, v)

h_inner : x, y -> Str
h_inner = |a, _b| (Preds.pred.only)(Preds.of(a)).show()

h : b -> Str
h = |v| h_inner("t", v)

main! = |_args| {
	echo!("local: ${g("s")}\n")
	echo!("imported: ${h(2.I8)}\n")
	Ok({})
}
