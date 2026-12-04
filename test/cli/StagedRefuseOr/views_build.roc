# The compiler runs each translator for a top-level constant: each view of
# the description refuses the node at the line of `x.sqrt()`.
import Calc

by_inline : Str
by_inline = Calc.inlined("inline", |x| x.sqrt())

by_outline : Str
by_outline = Calc.outlined("outline", |x| x.sqrt())

by_lawful : Str
by_lawful = Calc.lawful("lawful", |x| x.sqrt())

main! = |_args| {
	echo!("${by_inline} ${by_outline} ${by_lawful}\n")
	Ok({})
}
