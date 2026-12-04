Pg :: {}.{
	Adapter : { list_param : [JsonArray, ArrayLiteral], max_params : U64 }

	spec : { name : Str, kind : [Wide, Narrow], adapter : Pg.Adapter }
	spec = { name: "pg", kind: Wide, adapter: Pg.base }

	base : Pg.Adapter
	base = { list_param: ArrayLiteral, max_params: 65535 }
}
