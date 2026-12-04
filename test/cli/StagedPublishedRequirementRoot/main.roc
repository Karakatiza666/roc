# A compile-time root whose dispatcher holds a variable that only a published
# requirement reaches (issue 10 of the reify fork, design.md "Decided
# Variables").
#
# `check` is a template: its Code site is at the open tails of `View`, which
# its type quantifies. In `case`, the call `check({})` gives those tails fresh
# variables, and the `out.Q.Readable` requirement of the call holds them. The
# checker publishes that requirement on the scheme of `case`, so the tails are
# parameters of that scheme and not decided. `shown(check({}))` is then not a
# root: it stays in the body of `case`, where the use of `check` is a forward
# use with the table of `case` in force. Before the fix, the root was kept and
# Boxy lowering found no table for the use.
import Q

Plain := [Plain].{
	dialect_name : Plain -> Str
	dialect_name = |_| "plain"
}

Member : { id : I64, team ?: I64, lead : Try(I64, [Null]) }

View : { id : I64, team : Try(I64, [Null]), lead : Try(I64, [Null]) }

members : {} -> Q.Table(db, Member)
members = |{}| Q.table("members")

view : Member -> View
view = |m| { id: m.id, team: Q.null(m.?team), lead: m.lead }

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
