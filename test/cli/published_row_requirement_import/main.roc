app [main!] { pf: platform "../../fx-open/platform/main.roc" }

import Adds

main! : List(Str) => Try({}, [Exit(I32)])
main! = |_args| {
	_ = Adds.add!(Holstein)
	Ok({})
}
