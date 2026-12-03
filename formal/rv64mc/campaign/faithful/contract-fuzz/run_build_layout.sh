#!/bin/bash
# Wave L1b's runs for `BuildLayoutC`: the capture on every fixture, the perturbed modes `err`, `ok`, `full`, and the
# deliberate mutations (`contracts/build_layout.py`'s `MUTATIONS`), each of which must fail. WORDS is the fixtures'
# directory; every run checks the value by the Model route (Lean, through `lean-slot.sh`).
H=$(cd "$(dirname "$0")" && pwd); W=${WORDS:?set WORDS to the directory of the fixtures}
export LEAN_SLOT_NOSCOPE=1 LEAN_SLOTS=12 LEAN_SLOT_MIN_FREE=40
L=${CAPTURE_LEAN_DIR:-$H/capture-lean}
F="timeout 5400 python3 -I $H/fuzz_build_layout.py"
O="--contracts build_layout --model --model-dir $L --jobs 16"
$F capture 1401 $O --flips 1 --seed 1401 $W/*.words > $H/run_build_layout_capture_1401.log 2>&1
$F ok 1402 $O --flips 55 --seed 1402 $W/*.words > $H/run_build_layout_ok_1402.log 2>&1
$F err 1403 $O --flips 27 --seed 1403 $W/*.words > $H/run_build_layout_err_1403.log 2>&1
$F full 1404 $O --flips 13 --seed 1404 $W/*.words > $H/run_build_layout_full_1404.log 2>&1
for mm in "ok bl-P-low" "ok bl-P-net" "ok bl-logmem" "ok bl-heights" "ok bl-placement" "ok bl-coord" "ok bl-bc" \
          "ok bl-bufs-drop" "ok bl-bufs-dup" "ok bl-none-flip" "ok bl-rows7" "ok bl-apart" "err bl-errtag" \
          "full bl-stop-loose"; do
  set -- $mm
  $F $1 1405 $O --flips 3 --seed 1405 --mutate $2 $W/*.words > $H/run_build_layout_${1}_mutation_${2}_1405.log 2>&1
done
