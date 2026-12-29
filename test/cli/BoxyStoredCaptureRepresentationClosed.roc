# A generic function makes a function that captures a value of a nominal
# type whose type parameter does not change its representation. The call
# reads no argument, so it is a constant of the function, stored at the
# function's own variable. A top-level constant reads it at a closed type,
# and its capture is restored at the producer's type, whose layout is
# committed.
Db(d) := {}

Pg := [Pg]

Query(db) := { run : Str -> Str }.{
	run : Query(db), Str -> Str
	run = |Query.(qr), s| (qr.run)(s)
}

inner : db -> Query(db)
inner = |tag| Query.({ run: |s| Str.concat(s, Str.inspect(tag)) })

outer : {} -> Query(Db(d))
outer = |{}| inner(Db.({}))

q : Query(Db(Pg))
q = outer({})

main! = |_args| {
	echo!("${q.run("x")}\n")
	Ok({})
}
