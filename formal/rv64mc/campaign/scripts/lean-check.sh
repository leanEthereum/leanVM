#!/usr/bin/env bash
# Check one Lean file through lean-slot.sh, killing its lean process if its resident memory passes a cap. For hosts
# where `ulimit -v` stops Lean from starting ("failed to create thread") and systemd scopes are unavailable.
# It passes the lakefile's Lean options (`lake env lean` does not read them), so it rejects what `lake build` rejects.
#
#   campaign/scripts/lean-check.sh Rv64mc/Proof/Foo/BarT.lean [timeout-secs] [cap-GB]
#
# Run it from formal/rv64mc. Defaults: timeout 900 s, cap 24 GB. It prints the output, the wall time and the peak
# resident memory, and exits with the check's status (137 when the watchdog killed it).
set -u
f=$1; secs=${2:-900}; cap_kb=$(( ${3:-24} * 1048576 ))
export LEAN_SLOTS=${LEAN_SLOTS:-16} LEAN_SLOT_NOSCOPE=1 LEAN_SLOT_MIN_FREE=${LEAN_SLOT_MIN_FREE:-24}
export LEAN_SLOT_DIR=${LEAN_SLOT_DIR:-/tmp/rv64mc-lean-slots}
here=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp)
/usr/bin/time -f 'time %e s, peak %M KB' "$here/lean-slot.sh" --timeout "$secs" lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false --tstack=400000 "$f" > "$out" 2>&1 &
pg=$!
abs=$(realpath "$f")
while kill -0 "$pg" 2>/dev/null; do
  for pid in $(pgrep -x lean); do
    args=$(tr '\0' ' ' < /proc/"$pid"/cmdline 2>/dev/null) || continue
    case " $args " in *" $f "*|*" $abs "*) ;; *) continue ;; esac
    [ "$(readlink /proc/"$pid"/cwd 2>/dev/null)" = "$PWD" ] || continue
    rss=$(awk '/VmRSS/ {print $2}' /proc/"$pid"/status 2>/dev/null)
    if [ -n "$rss" ] && [ "$rss" -gt "$cap_kb" ]; then echo "lean-check: killed lean $pid at $rss KB" >> "$out"; kill -9 "$pid"; fi
  done
  sleep 1
done
wait "$pg"; rc=$?
cat "$out"; rm -f "$out"
exit "$rc"
