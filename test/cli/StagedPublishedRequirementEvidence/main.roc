# A compile-time root candidate whose requirement has a concrete dispatcher
# but is published on the scheme of the binding around it (design.md
# "Decided Variables").
#
# In `case`, the call `check({})` copies the `out.Q.Readable` requirement of
# `check`. Its dispatcher is the closed `View`, but its callable reaches a
# variable the type of `case` does not, so the checker publishes it on the
# scheme of `case`. Checked publication then resolves the lookup's evidence
# to that parameter of `case`. So `shown(check({}))` is not a root. Before
# the fix, the root was kept and Boxy lowering found no dictionary for the
# evidence.
import Q

View : { kind : [Admin, Member] }

view : View -> View
view = |m| m

check = |{}| Q.ready(view)

shown : Q.Prepared(out) -> Str
shown = |p| p.text()

case : Str -> { name : Str, check : Str }
case = |name| { name, check: shown(check({})) }

main! = |_args| {
	echo!("${case("a").check}\n")
	Ok({})
}
