# Generic functions with a Code site, so each has a Code inventory. Each holds
# a generalized local function with a literal that a use in the function
# fixes to a closed type. The literal's root enters the function's frame at
# the root's types, which fix none of the function's variables, so that
# frame holds no Code instance table.
LocalLiteralRoot :: [].{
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
}

# The local function's literal is fixed to U64 at its use.
with_table : a -> Str
with_table = |x| {
	site : Q(a)
	site = LocalLiteralRoot.from("site").filter(|_r| Bool.True)
	local = |_| {
		_ = [x]
		1
	}
	n : U64
	n = local(0)
	"${site.show()} ${n.to_str()}"
}

# The same in a local function of a local function, which holds a forward use.
with_nested : a -> Str
with_nested = |x| {
	site : Q(a)
	site = LocalLiteralRoot.from("site").filter(|_r| Bool.True)
	outer = |y| {
		fwd : Q(a)
		fwd = LocalLiteralRoot.all(LocalLiteralRoot.from("fwd"))
		inner = |_| {
			_ = [x]
			_ = [y]
			2
		}
		m : U8
		m = inner(0)
		"${fwd.show()} ${m.to_str()}"
	}
	"${site.show()} ${outer("s")} ${outer(1.I64)}"
}

# The local function holds the Code site at the function's variable.
with_code_local : a -> Str
with_code_local = |x| {
	local = |_| {
		site : Q(a)
		site = LocalLiteralRoot.from("local").filter(|_r| Bool.True)
		_ = [x]
		seven : U16
		seven = 7
		Str.concat(site.show(), seven.to_str())
	}
	n : Str
	n = local(0.U8)
	three : U16
	three = 3
	"${n} ${three.to_str()}"
}

expect with_table("x") == "site|1 1"
expect with_nested(3.U16) == "site|1 fwd|1 2 fwd|1 2"
expect with_code_local(1.I32) == "local|17 3"
