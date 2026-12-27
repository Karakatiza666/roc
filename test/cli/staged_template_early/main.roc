app [main!] { pf: platform "../../fx/platform/main.roc" }

import pf.Stdout
import Gen

Stage := {}.{
	shape : Code(f) -> Str
	shape = |code| {
		top = Code.graph(code).root_row()
		"|${Str.join_with(top.params.map(|p| p.name()), ", ")}| -> ${top.result.name()}"
	}
}

main! = || {
	Stdout.line!("direct: ${Stage.shape(Gen.pair(2.5.F32))}")
	Stdout.line!("through: ${Stage.shape(Gen.paired)}")
}
