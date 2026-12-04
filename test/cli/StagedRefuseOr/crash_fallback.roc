# A fallback that crashes: when the program runs the translator, the program
# crashes with the reason.
import Calc

at_run : Str -> Str
at_run = |label| "${label}${Calc.to_sql_or_crash(|x| x.sqrt())}"

main! = |args| {
	label = if (args.len() > 1) "many" else "one"
	echo!("before\n")
	echo!("${at_run(label)}\n")
	echo!("after\n")
	Ok({})
}
