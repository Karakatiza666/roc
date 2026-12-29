# Pins rule T1 for a nominal that reaches itself through a `row.{..}` backing:
# a nominal is `Recursive` exactly where the nearest enclosing `Named` of its
# name is the same type. So the link inside the description of `PatronLoop`
# differs from the description of `Linked(PatronLoop)` from its own root,
# which a record field of that type also holds.
Linked(row) := row.{
	get : Linked(row) -> row
	get = |Linked.(r)| r
}

PatronLoop := { name : Str, sponsor : List(Linked(PatronLoop)) }

CardLoop : { holder : Linked(PatronLoop) }

patron_proxy : Code.Proxy(PatronLoop)
patron_proxy = Code.proxy()

link_proxy : Code.Proxy(Linked(PatronLoop))
link_proxy = Code.proxy()

card_proxy : Code.Proxy(CardLoop)
card_proxy = Code.proxy()

# The link inside `PatronLoop`.
inner_link : Code.Ty
inner_link = Named("Linked", [Recursive("PatronLoop")], Recursive("PatronLoop"))

# `PatronLoop` inside a `Linked` that the description starts at.
patron_in_link : Code.Ty
patron_in_link = Named(
	"PatronLoop",
	[],
	Record([
		{ name: "name", ty: Str, presence: Required },
		{ name: "sponsor", ty: ListOf(Recursive("Linked")), presence: Required },
	]),
)

# `Linked(PatronLoop)` from its own root.
root_link : Code.Ty
root_link = Named("Linked", [patron_in_link], patron_in_link)

expect Code.ty_of(patron_proxy) == Named(
	"PatronLoop",
	[],
	Record([
		{ name: "name", ty: Str, presence: Required },
		{ name: "sponsor", ty: ListOf(inner_link), presence: Required },
	]),
)

expect Code.ty_of(link_proxy) == root_link

expect Code.ty_of(card_proxy) == Record([{ name: "holder", ty: root_link, presence: Required }])
