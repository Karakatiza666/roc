# A `where` clause on a tail-only row variable whose method does not take the
# value first is about the fields the variable stands for: the call is
# checked against the rest of the record, `{ n: Dec }`, not against the
# method's first argument or the whole record (roc-lang/roc#13565).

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
