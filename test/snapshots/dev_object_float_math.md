# META
~~~ini
description=F32/F64 arithmetic, comparisons, and F64 to I64 conversion in host-called functions
type=dev_object
~~~
# SOURCE
## app.roc
~~~roc
app [main] { pf: platform "./platform.roc" }

main : F64, F32, I64 -> I64
main = |x, y, n| {
    scaled = x * 2.5 - I64.to_f64(n) / 3.0
    narrowed = F32.to_f64(y * 1.5 + 0.25)
    total = if scaled > narrowed { scaled - narrowed } else { narrowed + scaled }
    F64.to_i64_wrap(total)
}
~~~
## platform.roc
~~~roc
platform ""
    requires {} { main : F64, F32, I64 -> I64 }
    exposes []
    packages {}
    provides { "roc_main": main_for_host }
    targets: {
        inputs_dir: "targets/",
        x64glibc: { inputs: [app] },
    }

main_for_host : F64, F32, I64 -> I64
main_for_host = main
~~~
# MONO
~~~roc
# platform
main_for_host = <required>

# app
main = |x, y, n| {
	scaled = x * 2.5 - to_f64(n) / 3
	narrowed = to_f64(y * 1.5 + 0.25)
	total = if (scaled > narrowed) {
		scaled - narrowed
	} else {
		narrowed + scaled
	}
	to_i64_wrap(total)
}

~~~
# DEV OUTPUT
~~~ini
x64mac=5f9c9af7bab9f4cc89838ec8c3e49e2aa94348990d5f0b3e64108e66edcf4087
x64win=1b4bb5c721ede4e6f6cb6283bd668bc1bcddcca9aa2a5f6ddf59f7cfcf670b97
x64mingw=1b4bb5c721ede4e6f6cb6283bd668bc1bcddcca9aa2a5f6ddf59f7cfcf670b97
x64freebsd=98fa57ba39016bb746ab8f62a049e309e039c1571deaaaae2ba90f597b0309e5
x64openbsd=716332401af51af62be4adc89f573b61be0c73cebd956d77ae83562c3baa1066
x64netbsd=e5777076bd6236a86d0c37cc04387df5143be16ceccf0fdbbb6701dcbcdebf9e
x64musl=e5777076bd6236a86d0c37cc04387df5143be16ceccf0fdbbb6701dcbcdebf9e
x64glibc=e5777076bd6236a86d0c37cc04387df5143be16ceccf0fdbbb6701dcbcdebf9e
x64linux=e5777076bd6236a86d0c37cc04387df5143be16ceccf0fdbbb6701dcbcdebf9e
x64elf=e5777076bd6236a86d0c37cc04387df5143be16ceccf0fdbbb6701dcbcdebf9e
x64v1mac=5f9c9af7bab9f4cc89838ec8c3e49e2aa94348990d5f0b3e64108e66edcf4087
x64v1win=1b4bb5c721ede4e6f6cb6283bd668bc1bcddcca9aa2a5f6ddf59f7cfcf670b97
x64v1mingw=1b4bb5c721ede4e6f6cb6283bd668bc1bcddcca9aa2a5f6ddf59f7cfcf670b97
x64v1freebsd=98fa57ba39016bb746ab8f62a049e309e039c1571deaaaae2ba90f597b0309e5
x64v1openbsd=716332401af51af62be4adc89f573b61be0c73cebd956d77ae83562c3baa1066
x64v1netbsd=e5777076bd6236a86d0c37cc04387df5143be16ceccf0fdbbb6701dcbcdebf9e
x64v1musl=e5777076bd6236a86d0c37cc04387df5143be16ceccf0fdbbb6701dcbcdebf9e
x64v1glibc=e5777076bd6236a86d0c37cc04387df5143be16ceccf0fdbbb6701dcbcdebf9e
x64v1linux=e5777076bd6236a86d0c37cc04387df5143be16ceccf0fdbbb6701dcbcdebf9e
x64v1elf=e5777076bd6236a86d0c37cc04387df5143be16ceccf0fdbbb6701dcbcdebf9e
arm64mac=0e99de9300685a3f188c60b2ea4416d1e5dbeb441abf0984c8a930589f9d207d
arm64win=ef8abbe97c12f576a018aed5160d21d891b9bd7d562e36c49fb6bf6310d5397c
arm64mingw=ef8abbe97c12f576a018aed5160d21d891b9bd7d562e36c49fb6bf6310d5397c
arm64linux=7173cfdc1f20890b3cc4dadbc0e7d0c256a60f97680b1c4ad9657cb5065d5820
arm64musl=7173cfdc1f20890b3cc4dadbc0e7d0c256a60f97680b1c4ad9657cb5065d5820
arm64glibc=7173cfdc1f20890b3cc4dadbc0e7d0c256a60f97680b1c4ad9657cb5065d5820
arm64v1win=ef8abbe97c12f576a018aed5160d21d891b9bd7d562e36c49fb6bf6310d5397c
arm64v1mingw=ef8abbe97c12f576a018aed5160d21d891b9bd7d562e36c49fb6bf6310d5397c
arm64v1linux=7173cfdc1f20890b3cc4dadbc0e7d0c256a60f97680b1c4ad9657cb5065d5820
arm64v1musl=7173cfdc1f20890b3cc4dadbc0e7d0c256a60f97680b1c4ad9657cb5065d5820
arm64v1glibc=7173cfdc1f20890b3cc4dadbc0e7d0c256a60f97680b1c4ad9657cb5065d5820
arm32linux=NOT_IMPLEMENTED
arm32musl=NOT_IMPLEMENTED
wasm32=NOT_IMPLEMENTED
wasm32v1=NOT_IMPLEMENTED
~~~
