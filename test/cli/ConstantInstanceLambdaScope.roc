# A polymorphic constant holds a lambda that generalizes over its error row
# and reads another polymorphic constant at that row. The chain of an
# instance root of `bad` goes through the construction of the lambda, an
# edge at the lambda itself, which names no value (design.md "Polymorphic
# Constants").
bad = Err(Bad)

table = [{ name: "a", run: |x| if x bad else Ok(1) }]

main! = |_args| {
	for entry in table {
		echo!("${entry.name}: ${Str.inspect((entry.run)(Bool.True))}\n")
	}
	Ok({})
}
