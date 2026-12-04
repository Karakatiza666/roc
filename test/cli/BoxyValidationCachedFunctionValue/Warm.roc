# Run first: its compilation evaluates `Config.plain` under `.lss` and files
# `Config` in the cache.
import Config

main! = |_| {
	echo!((Config.plain.add)(41).to_str())
	Ok({})
}
