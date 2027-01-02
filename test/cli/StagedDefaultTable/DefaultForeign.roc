# The importer omits the field of the library's record: the omission passes
# the library's default the table of the importer's type.
DefaultForeign :: [].{}

import DefaultLib
import DefaultQ

closed : DefaultLib(U8)
closed = DefaultLib.{}

make : () -> DefaultLib(c)
make = || DefaultLib.{}

expect ((closed.pick)(DefaultQ.from("a"))).show() == "a|1"
expect {
	p : DefaultLib(Str)
	p = make()
	((p.pick)(DefaultQ.from("b"))).show() == "b|1"
}
