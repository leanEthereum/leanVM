#!/bin/sh
# Prove an assembled module works as a dependency with no Rust toolchain: a fresh module fetches it
# from PROXY_DIR (a GOPROXY=file:// tree from assemble-module.sh) and runs the README example. With
# --replace MODULE_DIR, the fresh module uses the module tree MODULE_DIR instead (bindings/go with
# its native archive in place, as bindings-ci.yml's Go job has it), and a Rust toolchain may be on
# PATH. With LEAN_PQ_CONSUMER_OUT set, it also copies the consumer it runs to that path.
set -eu

if [ "$#" -ne 2 ]; then
    echo "usage: $0 PROXY_DIR VERSION" >&2
    echo "       $0 --replace MODULE_DIR" >&2
    exit 64
fi

module=leanvm.org/go
script_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
readme="$script_dir/../README.md"
project=$(mktemp -d)
trap 'rm -rf "$project"' EXIT

if [ "$1" = --replace ]; then
    tree=$(CDPATH= cd -- "$2" && pwd)
    against="$tree"
else
    proxy=$(CDPATH= cd -- "$1" && pwd)
    version=$2
    against="$module@v$version"
    # Go on Windows needs a drive-letter file URL, not the shell's POSIX path.
    if command -v cygpath >/dev/null 2>&1; then
        export GOPROXY="file:///$(cygpath -m "$proxy")"
    else
        export GOPROXY="file://$proxy"
    fi
    if command -v cargo >/dev/null 2>&1 || command -v rustc >/dev/null 2>&1; then
        echo "a Rust toolchain is on PATH; this check must run without one" >&2
        exit 1
    fi
    # Versions under test are not in the public checksum database yet.
    export GONOSUMDB=leanvm.org/go
fi

export CGO_ENABLED=1
go version
echo "C compiler: $(go env CC)"

cd "$project"
go mod init example.com/consumer
if [ -n "${tree:-}" ]; then
    go mod edit -require="$module@v0.0.0" -replace="$module=$tree"
else
    go get "$module@v$version"
fi

# Insert the README's aggregate and leanPCS examples into main, before its closing brace.
example() { sed -n "/^## $1\$/,/^## /p" "$readme" | sed -n '/^```go$/,/^```$/p' | sed '1d;$d'; }
{
    example Example | sed '$d'
    example Aggregate | sed 's/^./    &/'
    example leanPCS | sed 's/^./    &/'
    printf '}\n'
} > main.go
test -s main.go

# -ldflags=-v logs the external link command, which shows the platform's link line.
binary=consumer$(go env GOEXE)
if ! go build -ldflags=-v -o "$binary" . 2> build.log; then
    cat build.log >&2
    exit 1
fi
grep '^host link:' build.log
if [ -n "${LEAN_PQ_CONSUMER_OUT:-}" ]; then cp "$binary" "$LEAN_PQ_CONSUMER_OUT"; fi
"./$binary"
echo "consumer built and ran against $against"
