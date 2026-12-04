# A number literal written at a `Code(a)` position in a top-level value takes
# the default number type, so it is described as a `Dec` literal (R12).
app [main!] { st: "st/main.roc", pf: platform "../../fx/platform/main.roc" }

import pf.Stdout
import st.Stage

shown_bound : Code.Bound(Str) -> Str
shown_bound = |b| "${b.value()} inputs ${b.inputs().len().to_str()}"

whole = Stage.bind(3)

fraction = Stage.bind(1.5)

main! = || {
	Stdout.line!("whole: ${shown_bound(whole)}")
	Stdout.line!("fraction: ${shown_bound(fraction)}")
}
