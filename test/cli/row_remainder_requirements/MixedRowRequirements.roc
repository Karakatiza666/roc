# One `where` clause on a row variable can hold a comparison and a codec: each
# is about the records that end in the variable (roc-lang/roc#13565).

MixedRowRequirements :: [].{}

mixed : { id : Str, ..new }, { id : Str, ..new }, { ..new } -> Str where [new.is_eq : new, new -> Bool, new.Encoding.Json.Encodable([])]
mixed = |a, b, new| if a == b Encoding.Json.to_str(new) else "differ"

expect mixed({ id: "a", name: "x" }, { id: "a", name: "x" }, { name: "y" }) == "{\"name\":\"y\"}"
expect mixed({ id: "a", name: "x" }, { id: "a", name: "z" }, { name: "y" }) == "differ"
