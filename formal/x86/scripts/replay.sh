#!/usr/bin/env bash
# Replays the end statement's modules through the kernel again with `leanchecker` (shipped with the toolchain),
# which re-checks each declaration of a module as the kernel would on import: an `addDecl` that skipped the kernel,
# or a theorem added by meta code without it, fails here though `#print axioms` lists nothing. Run after the build,
# in formal/x86 (the bridge's modules from ../x86_bridge). Without `leanchecker` it says so and exits 0.
#
#   scripts/replay.sh            the end statements' modules: X86.Cfg.EndStatement, X86.Pilot.EndAssume and EndGate*,
#                                X86.Cfg.EndConc, EndStatementMT and X86.Pilot.MTGate,
#                                the bridge's X86Bridge.EndSpec and EndGuest (each module's own declarations)
#   scripts/replay.sh --all      every module under X86 (outside the generated X86/Code), one process each
#   REPLAY_FRESH=1 scripts/replay.sh   also replays each module's whole import closure (`leanchecker --fresh`)
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
if ! lake env which leanchecker > /dev/null 2>&1; then
  echo "replay: leanchecker not in the toolchain, skipped"
  exit 0
fi
flags=()
[ -n "${REPLAY_FRESH:-}" ] && flags+=(--fresh)
if [ "${1:-}" = --all ]; then
  mods=$(find X86 -name '*.lean' -not -path 'X86/Code/*' -not -name Code.lean | sed 's/\.lean$//; s|/|.|g' | sort)
else
  mods="X86.Cfg.EndStatement X86.Pilot.EndAssume X86.Pilot.EndGate X86.Pilot.EndGateAssume X86.Pilot.EndGateImage
        X86.Pilot.EndGateMem X86.Cfg.EndConc X86.Cfg.EndStatementMT X86.Pilot.MTGate"
fi
fail=0
for m in $mods; do
  lake env leanchecker "${flags[@]}" "$m" > /dev/null || { echo "replay: FAILED $m"; fail=1; }
done
if [ "${1:-}" != --all ] && [ -d ../x86_bridge/.lake ]; then
  for m in X86Bridge.EndSpec X86Bridge.EndGuest; do
    (cd ../x86_bridge && lake env leanchecker "${flags[@]}" "$m" > /dev/null) || { echo "replay: FAILED $m"; fail=1; }
  done
fi
[ $fail = 0 ] && echo "replay: ok"
exit $fail
