BoxyRepeatedRowAliasInstance :: [].{}

# The result row of `eval` is open because the annotation opens it
# (design.md "Sealed Result Rows"), so it is `[Aa(Str), Zz(Str), ..e]`. The
# polymorphic constant `nope` is a literal requirement of `eval` at that row.
# `over` returns the error of `row?` and the error of `eval`, and `row` has
# the closed type `Error`. The checked substitution of the call binds `e` to
# the alias `Error`, so the type of the instance of `nope` is the row
# `[Aa(Str), Zz(Str), ..Error]`, which repeats each tag. The row means
# `[Aa(Str), Zz(Str)]` (design.md "Row Union Normalization").

Error : [Aa(Str), Zz(Str)]

nope : Error
nope = Zz("nope")

eval : I64 -> Try(Str, Error)
eval = |n| if n > 0 Ok("x") else Err(nope)

over = |row| eval(row?)

expect {
	row : Try(I64, Error)
	row = Ok(0)
	over(row) == Err(Zz("nope"))
}

expect {
	row : Try(I64, Error)
	row = Ok(1)
	over(row) == Ok("x")
}

expect {
	row : Try(I64, Error)
	row = Err(Aa("a"))
	over(row) == Err(Aa("a"))
}
