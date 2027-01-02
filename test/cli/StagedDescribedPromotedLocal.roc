# A local function declared in a described body. The body is not compiled,
# but checking still promotes a local function that captures nothing to a
# procedure of its own. Its name begins with the name of the procedure around
# the `Code` site: `local.g`, `outer.g`, `c.helper.g`, `deep.g` and
# `deep.g.h`, and `Stage.tpl.g` in a template.
Stage := {}.{
	describe : Code(f) -> Str
	describe = |code| Code.graph(code).rows().len().to_str()

	tpl : U64 -> Code(U64 -> U64)
	tpl = |v| |x| {
		g = |y| y + 1
		g(x) + v
	}
}

local : Str
local = Stage.describe(|s| {
	g = |y| y + 1
	g(Str.count_utf8_bytes(s))
})

outer : U64 -> Str
outer = |_n| Stage.describe(|s| {
	g = |y| y + 1
	g(Str.count_utf8_bytes(s))
})

c : Str
c = {
	helper = |_n| Stage.describe(|s| {
		g = |y| y + 1
		g(Str.count_utf8_bytes(s))
	})
	helper(1)
}

deep : Str
deep = Stage.describe(|s| {
	g = |y| {
		h = |z| z + 1
		h(y)
	}
	g(Str.count_utf8_bytes(s))
})

templated : Str
templated = Stage.describe(Stage.tpl(2))

main! = |_args| {
	echo!("local: ${local}\n")
	echo!("outer: ${outer(1)}\n")
	echo!("c: ${c}\n")
	echo!("deep: ${deep}\n")
	echo!("templated: ${templated}\n")
	Ok({})
}
