# A constant holds a function that a generic function makes at a nominal
# type whose type parameter does not change its representation. The
# function's type table holds that type's descriptor at the variables of the
# generic function that called it, which is static all the same. A stored
# function's table reads no input of the body that restores it.
Db(d) := {}

Pg := [Pg]

Query(db) := { run : Str -> Str }.{
	run : Query(db), Str -> Str
	run = |Query.(qr), s| (qr.run)(s)
}

inner : {} -> Query(db)
inner = |{}| Query.({ run: |s| {
	none : List(db)
	none = []
	Str.concat(s, Str.inspect(none))
} })

outer : {} -> Query(Db(d))
outer = |{}| inner({})

q : Query(Db(Pg))
q = outer({})

main! = |_args| {
	echo!("${q.run("x")}\n")
	Ok({})
}
