## A generic bound call whose value holds a function. Compile-time
## evaluation stores no value for its root, so the app's object lowers the
## root's wrapper, which calls this module's worker for the call.
Look :: [].{
	lookup : a -> Code.Bound(Try(Str -> Str, [NotFound]))
	lookup = |k| find(k, "found")
}

find : Code(a), Str -> Code.Bound(Try(Str -> Str, [NotFound]))
find = |code, text| Code.bound(code, Ok(|s| Str.concat(text, s)))
