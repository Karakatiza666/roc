import Pg

Duck :: {}.{
	spec : { name : Str, adapter : Pg.Adapter }
	spec = { name: "duck", adapter: { ..Pg.spec.adapter, max_params: 7 } }
}
