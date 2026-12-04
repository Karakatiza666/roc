## Generic bound calls that read what `Look` does not expose: a private
## constant and a private function. Each closing use, in this module or in
## the app, calls the worker this module's object defines for the call.
Look :: [].{
	## A generic bound call that reads the private constant `prefix`.
	lookup : a -> Code.Bound(Try(Str, [NotFound]))
	lookup = |k| find(k, prefix)

	## A generic bound call in a local function of the template.
	pair : a, b -> (Code.Bound(Try(Str, [NotFound])), Code.Bound(Try(Str, [NotFound])))
	pair = |a, b| {
		inner = |k| find(k, prefix)
		(inner(a), inner(b))
	}

	## A generic bound call that calls the private function `shout`.
	loud : a -> Code.Bound(Try(Str, [NotFound]))
	loud = |k| find(k, shout(prefix))

	## A closing use in this module.
	own : {} -> Str
	own = |{}| Look.text(Look.lookup(7.U8))

	## The value of a bound call and its inputs.
	text : Code.Bound(Try(Str, [NotFound])) -> Str
	text = |b| {
		value = match b.value() {
			Ok(s) => s
			Err(NotFound) => "none"
		}
		"${value} inputs ${Str.inspect(b.inputs())}"
	}
}

prefix : Str
prefix = "found"

shout : Str -> Str
shout = |s| Str.concat(s, "!")

find : Code(a), Str -> Code.Bound(Try(Str, [NotFound]))
find = |code, text| Code.bound(code, Ok(text))
