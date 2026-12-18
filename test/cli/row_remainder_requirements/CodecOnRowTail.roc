# A codec for a record that ends in an annotated row variable is stated by the
# variable's `where` clause, as every requirement on a row variable is about
# each record that ends in it (roc-lang/roc#13565).

CodecOnRowTail :: [].{}

enc_row : { id : Str, ..new } -> Str where [new.Encoding.Json.Encodable([])]
enc_row = |row| Encoding.Json.to_str(row)

enc_rest : { ..new } -> Str where [new.Encoding.Json.Encodable([])]
enc_rest = |rest| Encoding.Json.to_str(rest)

expect enc_row({ id: "k", name: "x" }) == "{\"id\":\"k\",\"name\":\"x\"}"
expect enc_rest({ name: "x" }) == "{\"name\":\"x\"}"
