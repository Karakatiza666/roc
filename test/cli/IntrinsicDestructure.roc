# A top-level destructuring is a top-level constant. A call in it of a
# reify-only function is an error, as for any other top-level constant. The
# destructuring still binds its names, as for any other checking error: a
# name whose value is not the rejected call reads its value.
Db := {}.{
	Q(row) := { log : Str }.{
		new : {} -> Q(row)
		new = |_| Q.({ log: "" })

		filter : Q(row), Code(row -> Bool) -> Q(row)
		filter = |q, code| Q.({ log: "${q.log}[${code.graph().rows().len().to_str()}]" })

		show : Q(row) -> Str
		show = |q| q.log
	}
}

Text :: {}.{
	is_close : F64, F64 -> Bool
}

make = |k| |x| Text.is_close(x, k)

(doubler, label) = (make(2.0), "two")

main! = |args| {
	rows : Db.Q({ x : F64 })
	rows = Db.Q.new({})
	echo!("clause: ${rows.filter(|r| make(2.0)(r.x)).show()}\n")
	echo!("label: ${label}\n")
	if args.len() > 100 {
		echo!("unread: ${Str.inspect(doubler(1.0))}\n")
	}
	Ok({})
}
