# Built after `all.roc`, on the same cache. `pkg_defs` holds only `Base` and
# `Defs`, copies of the files of `pkg`, so this build reads the cache entry
# of `Defs` that the build of `all.roc` wrote, and has no `A`, `B` or `C`.
app [run!] {
    pf: platform "../../alloc-count/platform/main.roc",
    lib: "pkg_defs/main.roc",
}

import lib.Defs

# A literal of this type converts under `.boxy` and reads `Defs.config`.
# Thus this build restores the value that `Defs` stored.
Size := { n : U64 }.{
	from_numeral : Numeral -> Try(Size, [InvalidNumeral(Str)])
	from_numeral = |numeral| match U64.from_numeral(numeral) {
		Ok(v) => Ok(Size.{ n: v + (Defs.config.quote)("d").count_utf8_bytes() })
		Err(err) => Err(err)
	}

	value : Size -> U64
	value = |s| s.n
}

size : Size
size = Defs.two({})

run! = |_| "only_defs: ${Defs.go("d")} ${size.value().to_str()}"
