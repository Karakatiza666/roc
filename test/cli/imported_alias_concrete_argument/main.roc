app [main!] { pf: platform "../../fx-open/platform/main.roc" }

import Pairs

# The backing of a nominal declaration applies an imported alias. The arguments
# of that application are solved types, and some of them have no variable
# (`Str`, `{}`). The others do, so the backing is instantiated.
Holder(x) := { pair : Pairs.Pair(x, Str) }

Errors(e) : [Bad(Str), ..e]

Conn(b, e) := { bytes : Pairs.Bytes(b, Errors(e), {}), link : b }

main! : List(Str) => Try({}, [Exit(I32)])
main! = |_args| Ok({})

expect {
	holder : Holder(U64)
	holder = { pair: { first: 1, second: "a" } }
	holder.pair.first == 1 and holder.pair.second == "a"
}

expect {
	conn : Conn(U64, [])
	conn = { bytes: { write: |b| if b == 0 Err(Closed) else Ok(b + 1) }, link: 1 }
	write = conn.bytes.write
	match write(conn.link) {
		Ok(n) => n == 2
		Err(_) => Bool.False
	}
}
