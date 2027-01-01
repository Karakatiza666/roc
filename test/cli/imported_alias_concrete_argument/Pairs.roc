Pairs := [].{
	Pair(a, b) : { first : a, second : b }

	Closable(e) : [Closed, ..e]

	Bytes(b, e, r) : { write : b -> Try(b, Closable(e)), ..r }
}
