# `constant_instance_cache` with `lock` declared in `Base`, which holds no
# instance root of it. Thus the instance root a read with no edge takes is
# the root of `Defs`, `A`, `B` or `C` by module identity, not by the module
# that declares the constant.
app [run!] {
    pf: platform "../../alloc-count/platform/main.roc",
    lib: "pkg/main.roc",
}

import lib.Defs
import lib.A
import lib.B
import lib.C

run! = |_| "all: ${Defs.go("d")} ${A.go("a")} ${B.go("b")} ${C.go("c")}"
