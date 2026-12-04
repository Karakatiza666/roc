# A `where` clause on a row variable that is only a tail, whose method takes
# the value first, is about the whole record that ends in the variable: a
# nominal type with the method answers it.

ValueFirstOnTail :: [].{}

Tagged := { id : U64, n : Str }.{
	describe : Tagged -> Str
	describe = |Tagged.({ id: _, n })| "tagged ${n}"
}

show : { id : U64, ..r } -> Str where [r.describe : r -> Str]
show = |value| value.describe()

expect show(Tagged.{ id: 1, n: "x" }) == "tagged x"
