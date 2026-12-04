## A constant whose value holds a function: a compilation under `.lss` stores
## it without the `.boxy` representation.
Config := [].{
	Cfg : { add : I64 -> I64 }

	make : I64 -> Config.Cfg
	make = |n| { add: |x| x + n }

	plain : Config.Cfg
	plain = Config.make(1)
}
