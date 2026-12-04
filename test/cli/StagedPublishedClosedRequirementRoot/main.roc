# The shape of test/cli/StagedPublishedRequirementRoot/main.roc with a closed
# tag union in `View` (design.md "Decided Variables").
#
# The `out.Q.Readable` requirement of the call `check({})` in `case` has the
# concrete dispatcher `View`, but the checker publishes it on the scheme of
# `case`, and checked publication resolves the lookup's evidence to that
# parameter of `case`. So `shown(check({}))` is not a root. Before the fix,
# the root was kept and Boxy lowering found no dictionary for the evidence.
import Q

Plain := [Plain].{
	dialect_name : Plain -> Str
	dialect_name = |_| "plain"
}

Member : { id : I64, kind : [Admin, Member] }

View : { id : I64, kind : [Admin, Member] }

members : {} -> Q.Table(db, Member)
members = |{}| Q.table("members")

view : Member -> View
view = |m| { id: m.id, kind: m.kind }

check = |{}| Q.from(members({})).select(view).ready()

R : { steps : Str, params : Str }

shown : Q.Prepared(Q.Db(Plain), out) -> R
shown = |p| { steps: p.text(), params: p.params() }

M : { name : Str, shape : Str, tables : Str, writes : List(R), check : R, want : List(Str) }

Case : { m : M, returned : Try(List(Str), [None]), ordered : Bool, fails : Bool }

case : Str, Str, List(Member) -> Case
case = |name, shape, _rows| { m: { name, shape, tables: "members", writes: [], check: shown(check({})), want: [] }, returned: Err(None), ordered: Bool.False, fails: Bool.False }

main! = |_args| {
	echo!("${case("a", "b", []).m.check.steps}\n")
	Ok({})
}
