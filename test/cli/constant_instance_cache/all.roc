# All the modules in one compile-time program. `Defs`, `A`, `B` and `C`
# each hold the instance of `Defs.lock` at one type. The value that `Defs`
# stores for `Defs.config` reads that instance with no edge. It must name
# the instance by the constant and the type, not by the root of the module
# that the program read first, which can be `A`, `B` or `C`.
app [run!] {
    pf: platform "../../alloc-count/platform/main.roc",
    lib: "pkg/main.roc",
}

import lib.Defs
import lib.A
import lib.B
import lib.C

run! = |_| "all: ${Defs.go("d")} ${A.go("a")} ${B.go("b")} ${C.go("c")}"
