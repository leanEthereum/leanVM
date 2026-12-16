# Sourced by the build scripts: BASE_CPU and BASE_FLAGS, the code generation every fuzz binary's own code gets, below
# every CPU tier so that `scripts/tier-rustc` compiles them all. The carry-less multiply stays in it (PCLMULQDQ, the
# AES extension's PMULL): without it the stable prover and the `base` tier run the software field product, slower by
# a factor that leaves a campaign a handful of runs a second.
case $(uname -m) in
x86_64)
    BASE_CPU=x86-64-v2
    BASE_FLAGS="-C target-cpu=$BASE_CPU -C target-feature=+pclmulqdq"
    ;;
aarch64 | arm64)
    BASE_CPU=generic
    BASE_FLAGS="-C target-cpu=$BASE_CPU -C target-feature=+aes"
    ;;
*)
    echo "unsupported arch $(uname -m)" >&2
    exit 2
    ;;
esac
export BASE_CPU BASE_FLAGS
