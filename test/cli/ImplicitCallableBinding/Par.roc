# A type whose `to_inspect` and `is_eq` are bound to polymorphic callable
# bindings. Each closure reads the row through `Str.inspect`, so it runs at
# the instance of its owner type.
Par(r) := { row : r }.{
	to_inspect = show({})
	is_eq = same({})
}

show : {} -> (Par(a) -> Str)
show = |{}| |p| "Par(${Str.inspect(p.row)})"

same : {} -> (Par(a), Par(a) -> Bool)
same = |{}| |p, q| Str.inspect(p.row) == Str.inspect(q.row)
