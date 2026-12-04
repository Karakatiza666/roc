# A `where` clause on a row variable that is only a tail, whose method takes
# the value first, is about the whole record that ends in the variable: a
# plain record has no such method, so the call is rejected.

ValueFirstOnTailRejected :: [].{}

show : { id : U64, ..r } -> Str where [r.describe : r -> Str]
show = |value| value.describe()

expect show({ id: 1, n: "x" }) == ""
