Base :: [].{
	# A tag union in an output position is open. Thus `lock` is a
	# polymorphic constant. `Base` reads it at no closed type, so `Base`
	# holds no instance root of it.
	Lock : { poll : Try(Str, [None]), granted : Str -> Bool }

	lock : Base.Lock
	lock = { poll: Ok("SELECT 1"), granted: |reply| reply == "t" }
}
