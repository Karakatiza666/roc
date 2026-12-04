# A constant whose recursive back edge sits in a record inside a tag
# (roc-lang/roc#13592). The const image writer once read the box layout
# of the back edge before it moved to the payload layout, and panicked.
Expr := [Num(I64), Sub({ inner : [No, Stored(Expr)] })]

e : Expr
e = Sub({ inner: No })

deep : Expr
deep = Sub({ inner: Stored(Sub({ inner: Stored(Sub({ inner: No })) })) })

many : List(Expr)
many = [Num(1), Sub({ inner: No }), Sub({ inner: Stored(Sub({ inner: Stored(Num(2)) })) })]

main! = |_args| {
	echo!("e: ${Str.inspect(e)}\n")
	echo!("deep: ${Str.inspect(deep)}\n")
	echo!("many: ${Str.inspect(many)}\n")
	Ok({})
}
