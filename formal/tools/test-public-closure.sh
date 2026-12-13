#!/usr/bin/env bash
# Tests `public-closure.py` on a small tree: a firewall's base that reaches a package's forbidden
# module privately passes; publicly, through a `module` file, a file outside the module system, a
# second package or a private import below a `public meta import`, it fails. So does a module with
# no file outside the toolchain, and a tree without the packages.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

put() { mkdir -p "$(dirname "$work/$1")"; cat > "$work/$1"; }
case_() {
  local name=$1 expected=$2 actual=0
  python3 -I "$here/public-closure.py" --formal "$work" --forbid Bad. \
    --firewalls apps/aggregation/Fw.lean > "$work/$name.out" 2>&1 || actual=$?
  if [ "$actual" != "$expected" ]; then
    cat "$work/$name.out"
    printf '%s: expected exit %s, got %s\n' "$name" "$expected" "$actual" >&2
    exit 1
  fi
}

put apps/aggregation/Fw.lean <<'LEAN'
import P.Base
LEAN
put apps/aggregation/.lake/packages/Bad/Bad/X.lean <<'LEAN'
module
LEAN
put apps/aggregation/.lake/packages/Other/Other/Y.lean <<'LEAN'
module
public import Bad.X
LEAN
mid() { put apps/aggregation/P/Mid.lean; }
put apps/aggregation/P/Base.lean <<'LEAN'
module

public import P.Mid
LEAN

mid <<'LEAN'
module

import Bad.X
public import Init
LEAN
case_ private 0
mid <<'LEAN'
module

-- import Bad.X
/- public import Bad.X -/
public import Init
LEAN
case_ commented 0
mid <<'LEAN'
module

public import Bad.X
LEAN
case_ public 1
mid <<'LEAN'
module

public meta import Bad.X
LEAN
case_ meta 1
mid <<'LEAN'
import Bad.X
LEAN
case_ outside_module_system 1
mid <<'LEAN'
module

public import Other.Y
LEAN
case_ through_a_package 1
put apps/aggregation/P/Low.lean <<'LEAN'
module

import Bad.X
LEAN
mid <<'LEAN'
module

public meta import P.Low
LEAN
case_ below_a_meta_import 1
mid <<'LEAN'
module

public import P.Gone
LEAN
case_ missing_module 1
mid <<'LEAN'
module

public import Init
LEAN
case_ clean 0
mv "$work/apps/aggregation/.lake/packages" "$work/packages"
case_ no_packages 1
echo "public-closure.py: every planted violation found"
