# A `Code` that a function passed on is still inert: calling it is an ordinary
# type error at the call (issue 7 of the reify fork).
keep : Code(I64 -> I64) -> Code(I64 -> I64)
keep = |code| code

double : I64 -> I64
double = |x| x * 2

main! = |_args| {
	c = keep(double)
	echo!("${c(4).to_str()}\n")
	Ok({})
}
