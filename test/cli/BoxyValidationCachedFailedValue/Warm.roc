# Run first: its compilation evaluates `Config.bad`, reports its crash and
# files `Config` in the cache.
import Config

main! = |_| {
	echo!(Config.bad.to_str())
	Ok({})
}
