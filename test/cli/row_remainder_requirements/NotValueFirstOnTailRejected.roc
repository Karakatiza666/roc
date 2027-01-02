# A `where` clause on a tail-only row variable is about each record that ends
# in it, whatever the shape of its method: the call is checked against the
# whole record, `{ id: Str, n: Dec }`, not against the method's first argument
# or the rest of the record (roc-lang/roc#13565).

NotValueFirstOnTailRejected :: [].{}

U1 := [F].{
	make : { id : Str, ..new } -> Str where [new.to_text : U1 -> (new -> Str)]
	make = |_r| "x"
}

U2 := [F].{
	make : { id : Str, ..new } -> Str where [new.to_text : U2 -> ({ id : Str, ..new } -> Str)]
	make = |_r| "x"
}

# Checks with no call: the requirement stays on the variable.
get_id : { id : Str, ..rest } -> Str where [rest.encoder_for : fmt -> (rest, st -> Try(st, []))]
get_id = |r| r.id

expect U1.make({ id: "a", n: 1 }) == "x"
expect U2.make({ id: "a", n: 1 }) == "x"
