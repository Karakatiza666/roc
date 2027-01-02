# A type whose `is_eq` is bound to a polymorphic callable binding. The closure
# reads the row through `Str.inspect`, so it runs at the instance of its owner
# type.
GroupPar(r) := { row : r }.{
	is_eq = same({})
}

same : {} -> (GroupPar(a), GroupPar(a) -> Bool)
same = |{}| |p, q| Str.inspect(p.row) == Str.inspect(q.row)
