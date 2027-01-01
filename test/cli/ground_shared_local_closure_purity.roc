app [main!] { pf: platform "../fx-open/platform/main.roc" }

# A local closure calls another local closure, and the annotation of the
# enclosing function makes both pure. Each use of `closure` shares its ground
# type, so the demand that the callees be pure must not write the anchor of
# that shared type (a Debug build panicked with "a write was aimed at the
# anchor of a frozen type class"; surreal 0.0.13 Translate.roc has this shape).
Out := [Expr(Str)]

pick : Str, List(Str) -> Out
pick = |name, parts| {
	select = |limit| Str.join_with(parts, limit)
	closure = |method| "${select("")}.${method}"
	if name == "count" Out.Expr(closure("filter")) else if name == "any" Out.Expr(closure("any")) else Out.Expr(closure("find"))
}

main! : List(Str) => Try({}, [Exit(I32)])
main! = |_args| Ok({})
