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
x64mac=c05a540111adb13699b93e7ac25ec21ee6a8ac1423e9d6d8968e4a308ade9ab9
x64win=7fe2e8ff3c7677a2b008fa4188b98101deb011f1cd7d45d6030ed61aa2f4232f
x64mingw=7fe2e8ff3c7677a2b008fa4188b98101deb011f1cd7d45d6030ed61aa2f4232f
x64freebsd=7c6d654be091a41eb717d2fcb32590485baa9e84305d55b84406af7d6866d849
x64openbsd=c29964306cae072a48688fa93dacb7d734df2f7efcbfc417b19e051ed2f3d818
x64netbsd=24f212f396441608fdea817c8ac0848495e33b80f2c47c1861f0f639f16855e6
x64musl=24f212f396441608fdea817c8ac0848495e33b80f2c47c1861f0f639f16855e6
x64glibc=24f212f396441608fdea817c8ac0848495e33b80f2c47c1861f0f639f16855e6
x64linux=24f212f396441608fdea817c8ac0848495e33b80f2c47c1861f0f639f16855e6
x64elf=24f212f396441608fdea817c8ac0848495e33b80f2c47c1861f0f639f16855e6
x64v1mac=c05a540111adb13699b93e7ac25ec21ee6a8ac1423e9d6d8968e4a308ade9ab9
x64v1win=7fe2e8ff3c7677a2b008fa4188b98101deb011f1cd7d45d6030ed61aa2f4232f
x64v1mingw=7fe2e8ff3c7677a2b008fa4188b98101deb011f1cd7d45d6030ed61aa2f4232f
x64v1freebsd=7c6d654be091a41eb717d2fcb32590485baa9e84305d55b84406af7d6866d849
x64v1openbsd=c29964306cae072a48688fa93dacb7d734df2f7efcbfc417b19e051ed2f3d818
x64v1netbsd=24f212f396441608fdea817c8ac0848495e33b80f2c47c1861f0f639f16855e6
x64v1musl=24f212f396441608fdea817c8ac0848495e33b80f2c47c1861f0f639f16855e6
x64v1glibc=24f212f396441608fdea817c8ac0848495e33b80f2c47c1861f0f639f16855e6
x64v1linux=24f212f396441608fdea817c8ac0848495e33b80f2c47c1861f0f639f16855e6
x64v1elf=24f212f396441608fdea817c8ac0848495e33b80f2c47c1861f0f639f16855e6
arm64mac=39cff8b4e0192dcb234ceee0fbed14a91df62a8874c44bbfce68fc1a0ff0dbfd
arm64win=b2234cff6b607379a0838e82353c386f2887bfc0c3971af9963c78d7b40670b4
arm64mingw=b2234cff6b607379a0838e82353c386f2887bfc0c3971af9963c78d7b40670b4
arm64linux=3529b0a6ee2c8778e86ee00c828d3b403cc408f1b71be634f858b1ace4f28f50
arm64musl=3529b0a6ee2c8778e86ee00c828d3b403cc408f1b71be634f858b1ace4f28f50
arm64glibc=3529b0a6ee2c8778e86ee00c828d3b403cc408f1b71be634f858b1ace4f28f50
arm64v1win=b2234cff6b607379a0838e82353c386f2887bfc0c3971af9963c78d7b40670b4
arm64v1mingw=b2234cff6b607379a0838e82353c386f2887bfc0c3971af9963c78d7b40670b4
arm64v1linux=3529b0a6ee2c8778e86ee00c828d3b403cc408f1b71be634f858b1ace4f28f50
arm64v1musl=3529b0a6ee2c8778e86ee00c828d3b403cc408f1b71be634f858b1ace4f28f50
arm64v1glibc=3529b0a6ee2c8778e86ee00c828d3b403cc408f1b71be634f858b1ace4f28f50
arm32linux=NOT_IMPLEMENTED
arm32musl=NOT_IMPLEMENTED
wasm32=NOT_IMPLEMENTED
wasm32v1=NOT_IMPLEMENTED
~~~
