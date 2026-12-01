#!/bin/bash
# The X86/Auto regression gate (X86/Auto/README.md, "Regression harness"): the lint, the frozen rule tests
# (X86/Auto/Tests), every Auto module (All.lean), the Auto program theorems (skipped with QUICK=1), and the lines per
# function against scripts/auto/measure-baseline.tsv (more than 10% more fails). BUILD replaces `lake build` (a build
# host's wrapper, e.g. BUILD=/root/fvb.sh with FVB_DIR set).
set -o pipefail
cd "$(dirname "$0")/.." || exit 1
python3 -I scripts/lint.py || exit 1
mods="X86.Auto.All $(ls X86/Auto/Tests/*.lean | sed 's|/|.|g; s|\.lean$||' | tr '\n' ' ')"
if [ -z "$QUICK" ]; then
  mods="$mods $(ls X86/Pilot/Auto*Program.lean | sed 's|/|.|g; s|\.lean$||' | tr '\n' ' ')"
fi
${BUILD:-lake build} $mods || exit 1
python3 -I scripts/auto/measure.py --check scripts/auto/measure-baseline.tsv
