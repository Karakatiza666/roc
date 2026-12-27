# One row variable ends two records, and its `where` clause is a requirement
# about each of them. Functions that pass the records on, annotated or not,
# pass each record's own method on, and so does a local function that captures
# one of them. The values come from the program's arguments, so the methods
# run in the built program.

app [main!] {}

line! = |text| echo!("${text}\n")

First := { id : Str, name : Str }.{
    is_eq : First, First -> Bool
    is_eq = |_, _| False
}

Second := { key : Str, name : Str }.{
    is_eq : Second, Second -> Bool
    is_eq = |_, _| True
}

Twin := { id : Str, name : Str }.{
    is_eq : Twin, Twin -> Bool
    is_eq = |_, _| True
}

both : { id : Str, ..r }, { key : Str, ..r } -> (Bool, Bool) where [r.is_eq : r, r -> Bool]
both = |a, b| (a == a, b == b)

annotated : { id : Str, ..r }, { key : Str, ..r } -> (Bool, Bool) where [r.is_eq : r, r -> Bool]
annotated = |a, b| both(a, b)

unannotated = |a, b| both(a, b)

twice = |a, b| annotated(a, b)

captured : { id : Str, ..r }, { key : Str, ..r } -> (Bool, Bool) where [r.is_eq : r, r -> Bool]
captured = |a, b| {
    with_first = |x| both(a, x)
    with_first(b)
}

same_shape : { id : Str, ..r }, { id : Str, ..r } -> Bool where [r.is_eq : r, r -> Bool]
same_shape = |a, b| {
    equals_first = |x| a == x
    equals_first(b)
}

forward_same = |a, b| same_shape(a, b)

one_shape : { id : Str, ..r }, { id : Str, ..r } -> (Bool, Bool) where [r.is_eq : r, r -> Bool]
one_shape = |a, b| (a == a, b == b)

forward_one_shape = |a, b| one_shape(a, b)

create : { id : Str, ..new }, { ..new } -> Str where [new.Json.Encodable([])]
create = |row, new| "${row.id} ${Json.to_str(new)}"

create_unannotated = |row, new| create(row, new)

create_captured = |row| |new| create_unannotated(row, new)

read : { id : Str, ..new }, Str -> Try({ ..new }, [InvalidJson(Str)]) where [new.Json.Parseable([InvalidJson(Str)])]
read = |_row, text| Json.parse(text)

read_unannotated = |row, text| read(row, text)

main! = |args| {
    text = args.first() ?? "s"
    a : First
    a = { id: text, name: text }
    b : Second
    b = { key: text, name: text }
    twin : Twin
    twin = { id: text, name: text }
    plain_a = { id: text, name: text }
    plain_b = { key: text, name: text }
    line!(Str.inspect(annotated(a, b)))
    line!(Str.inspect(unannotated(a, b)))
    line!(Str.inspect(unannotated(plain_a, b)))
    line!(Str.inspect(twice(a, plain_b)))
    line!(Str.inspect(captured(a, b)))
    line!(Str.inspect(captured(plain_a, plain_b)))
    line!(Str.inspect((forward_same(a, a), forward_same(plain_a, plain_a))))
    line!(Str.inspect((one_shape(a, twin), forward_one_shape(twin, a))))
    line!(create_unannotated(plain_a, { name: "n" }))
    line!(create_captured(plain_a)({ name: "m" }))
    line!(Str.inspect(read_unannotated(plain_a, "{\"name\":\"${text}\"}")))
    Ok({})
}
