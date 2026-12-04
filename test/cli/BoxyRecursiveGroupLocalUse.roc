BoxyRecursiveGroupLocalUse :: [].{}

# `expr` and `library` are one recursive group. The error row of `expr` is
# open because the annotation opens it (design.md "Sealed Result Rows"), so
# the polymorphic constant `not_constant` is a literal requirement of `expr`.
# The local functions `sql` and `plain` call `expr`. The group boundary
# generalizes their variables after their uses, so no use instantiates
# them. Each use is an edge that gives the literal argument of `expr` at the
# use's substitution, which maps each variable to itself.
# `sql` captures `a`, so it is a generalized local procedure. `plain`
# captures nothing, so it is a promoted local procedure.

Error : [Unsupported(Str), BadSchema(Str)]

not_constant = Unsupported("not a constant")

expr : I64 -> Try(Str, Error)
expr = |n| if n > 10 library(n - 10, [n - 10]) else if n > 0 Ok("x") else Err(not_constant)

library : I64, List(I64) -> Try(Str, Error)
library = |a, args| {
	sql = |node| expr(node + a - a)
	plain = |node| expr(node)
	match args {
		[x, y] => Ok("${sql(x)?} ${plain(y)?} ${a.to_str()}")
		[x] => sql(x)
		_ => Err(Unsupported("no"))
	}
}

expect library(1, [1, 2]) == Ok("x x 1")

expect library(1, [0, 2]) == Err(Unsupported("not a constant"))

expect library(1, [2, 0]) == Err(Unsupported("not a constant"))

expect expr(12) == Ok("x")
