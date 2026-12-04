# A translator call with only constant arguments, inside a function body and
# inside a branch, runs when the program runs, so it gives its fallback.
import Calc

in_body : Str -> Str
in_body = |label| {
	sql = Calc.to_sql("body", |x| x.sqrt())
	"${label}${sql}"
}

main! = |args| {
	echo!("${in_body(if (args.len() > 5) "many " else "")}\n")
	branch = if (args.len() > 5) "none" else Calc.to_sql("branch", |x| x.sqrt())
	echo!("${branch}\n")
	Ok({})
}
