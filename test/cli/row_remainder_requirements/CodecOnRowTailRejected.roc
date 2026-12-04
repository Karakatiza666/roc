# A codec derived for a record that ends in an annotated row variable needs
# the record's exact fields, so it is refused, even when the variable's
# `where` clause states the codec for the fields the variable stands for.

CodecOnRowTailRejected :: [].{}

enc_row : { id : Str, ..new } -> Str where [new.Encoding.Json.Encodable([])]
enc_row = |row| Encoding.Json.to_str(row)

enc_rest : { ..new } -> Str where [new.Encoding.Json.Encodable([])]
enc_rest = |rest| Encoding.Json.to_str(rest)

expect enc_row({ id: "k", name: "x" }) == ""
expect enc_rest({ name: "x" }) == ""
