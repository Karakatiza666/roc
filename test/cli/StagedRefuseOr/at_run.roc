# The program runs each translator: `label` is known only at run time, so no
# call can run while the compiler runs. Each refusal gives its fallback.
import Calc

at_run : Str -> Str
at_run = |label| Calc.to_sql(label, |x| x.sqrt())

main! = |args| {
	label = if (args.len() > 1) "many" else "one"
	echo!("before\n")
	echo!("${at_run(label)}\n")
	echo!("${Calc.wrapped(label, |x| x.sqrt())}\n")
	echo!("${Calc.inlined(label, |x| x.sqrt())}\n")
	echo!("${Calc.outlined(label, |x| x.sqrt())}\n")
	echo!("${Calc.lawful(label, |x| x.sqrt())}\n")
	echo!("${Calc.to_sql(label, |x| x + 1.0)}\n")
	echo!("after\n")
	Ok({})
}
