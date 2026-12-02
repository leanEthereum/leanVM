#!/usr/bin/env bash
# Replays the end statement's modules through the kernel again with `leanchecker` (shipped with the toolchain),
# which re-checks each declaration as the kernel would on import: an `addDecl` that skipped the kernel, or a theorem
# added by meta code without it, fails here though `#print axioms` lists nothing. Run after the build, in formal/x86
# (the bridge's modules from ../x86_bridge, which must be built). Without `leanchecker` it says so and exits 0.
#
#   scripts/replay.sh            the end statements' modules, their own declarations (minutes):
#                                X86.Cfg.EndStatement, X86.Pilot.EndAssume and EndGate*, X86.Cfg.EndConc,
#                                EndStatementMT and X86.Pilot.MTGate, the multithreaded reduction (X86.Pilot.T0End with
#                                endMT_of) and its gate (X86.Pilot.EndMTGate*), and the bridge's end modules (the
#                                prover's pins PinMoves to PinPhases, the child's PinChild* and PinStackOffsets,
#                                WitDecLens; EndSpec,
#                                EndGuest, EndGuestPins, EndGuestPinned with fvEndStatementP, EndPinnedGate)
#   scripts/replay.sh --fresh    the same modules with their whole import closures (`leanchecker --fresh`), Mathlib
#                                and lean_vm included; EndPinnedGate's closure holds the bridge's end theorems
#                                (EndSpec, EndGuest, EndGuestPins and EndGuestPinned's fvEndStatementP); about an hour
#   scripts/replay.sh --all      every module under X86 (outside the generated X86/Code), its own declarations, one
#                                process each
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
if ! lake env which leanchecker > /dev/null 2>&1; then
  echo "replay: leanchecker not in the toolchain, skipped"
  exit 0
fi
flags=()
[ "${1:-}" = --fresh ] && flags=(--fresh)
if [ "${1:-}" = --all ]; then
  flags=()
  mods=$(find X86 -name '*.lean' -not -path 'X86/Code/*' -not -name Code.lean | sed 's/\.lean$//; s|/|.|g' | sort)
else
  mods="X86.Cfg.EndStatement X86.Pilot.EndAssume X86.Pilot.EndGate X86.Pilot.EndGateAssume X86.Pilot.EndGateImage
        X86.Pilot.EndGateMem X86.Cfg.EndConc X86.Cfg.EndStatementMT X86.Pilot.MTGate X86.Pilot.T0End
        X86.Pilot.EndMTGateModel X86.Pilot.EndMTGateHost X86.Pilot.EndMTGate"
fi
fail=0
for m in $mods; do
  lake env leanchecker ${flags[@]+"${flags[@]}"} "$m" > /dev/null || { echo "replay: FAILED $m"; fail=1; }
done
if [ "${1:-}" != --all ]; then
  if [ -d ../x86_bridge/.lake/build/lib/lean/X86Bridge ]; then
    bm=X86Bridge.EndPinnedGate
    child=$(cd ../x86_bridge && ls X86Bridge/PinChild*.lean X86Bridge/PinStackOffsets.lean | sed 's/\.lean$//; s|/|.|g')
    [ ${#flags[@]} = 0 ] && bm="X86Bridge.PinMoves X86Bridge.PinAnnounce X86Bridge.PinProve X86Bridge.PinSeed
      X86Bridge.PinAnnRet X86Bridge.PinLayout X86Bridge.PinLayoutRun X86Bridge.PinOod X86Bridge.PinEqSums
      X86Bridge.PinCommit X86Bridge.PinPub X86Bridge.PinProof X86Bridge.PinNttTw X86Bridge.PinNtt X86Bridge.PinNttCode
      X86Bridge.PinMerkle X86Bridge.PinMerkleStack X86Bridge.PinPhases $child
      X86Bridge.WitDecLens X86Bridge.EndSpec X86Bridge.EndGuest X86Bridge.EndGuestPins X86Bridge.EndGuestPinned $bm"
    for m in $bm; do
      (cd ../x86_bridge && lake env leanchecker ${flags[@]+"${flags[@]}"} "$m" > /dev/null) ||
        { echo "replay: FAILED $m"; fail=1; }
    done
  else
    echo "replay: FAILED the bridge (../x86_bridge) is not built"
    fail=1
  fi
fi
[ $fail = 0 ] && echo "replay: ok"
exit $fail
