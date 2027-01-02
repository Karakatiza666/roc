# A function-valued default at a type over the nominal's parameter holds an
# instance site or a forward use. Each construction that omits the field
# passes the default the Code instance table of its own type: a closed
# omission its own table, an omission in a generic function the entry of
# that function's table.
DefaultSite :: [].{}

Q(row) := { log : Str }.{
	filter : Q(row), Code(row -> Bool) -> Q(row)
	filter = |q, code| Q.({ log: "${q.log}|${Code.graph(code).rows().len().to_str()}" })

	show : Q(row) -> Str
	show = |q| q.log
}

from : Str -> Q(row)
from = |name| Q.({ log: name })

all : Q(b) -> Q(b)
all = |q| q.filter(|_r| Bool.True)

Props(ctx) := {
	pick : (Q(ctx) -> Q(ctx)) ?? |q| q.filter(|_r| Bool.True),
}

Fwd(ctx) := {
	pick : (Q(ctx) -> Q(ctx)) ?? |q| all(q),
}

closed : Props(U8)
closed = {}

make : () -> Props(c)
make = || {}

# The omission is held two generic functions out from the closing use.
outer : () -> Fwd(c)
outer = || inner()

inner : () -> Fwd(c)
inner = || {}

fwd_closed : Fwd(Str)
fwd_closed = {}

expect ((closed.pick)(from("a"))).show() == "a|1"
expect {
	p : Props(Str)
	p = make()
	((p.pick)(from("b"))).show() == "b|1"
}
expect ((fwd_closed.pick)(from("c"))).show() == "c|1"
expect {
	p : Fwd(I64)
	p = outer()
	((p.pick)(from("d"))).show() == "d|1"
}
