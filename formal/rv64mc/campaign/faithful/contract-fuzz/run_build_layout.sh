#!/bin/bash
# Wave L1b's runs for `BuildLayoutC`: the capture on every fixture, the perturbed modes `err`, `ok`, `full`, and the
# deliberate mutations (`contracts/build_layout.py`'s `MUTATIONS`), each of which must fail; then (review A-1, B-2)
# mode `errpast` (the placements' `Err` exits, off the Model, so with no Model route) and the mutations on it and on
# the frame, the saves and `sret`. WORDS is the fixtures' directory; every other run checks the value by the Model
# route (Lean, through `lean-slot.sh`). The argument picks the runs: `l1b`, `a1` (the review's additions), `b2` (the
# cut review's B2: mode `err` with the `Err` word's `ErrWordOk`, and its mutation `bl-errword`) or `all`.
H=$(cd "$(dirname "$0")" && pwd); W=${WORDS:?set WORDS to the directory of the fixtures}
export LEAN_SLOT_NOSCOPE=1 LEAN_SLOTS=12 LEAN_SLOT_MIN_FREE=40
L=${CAPTURE_LEAN_DIR:-$H/capture-lean}
F="timeout 5400 python3 -I $H/fuzz_build_layout.py"
O="--contracts build_layout --model --model-dir $L --jobs 16"
WHICH=${1:-all}
if [ "$WHICH" = all ] || [ "$WHICH" = l1b ]; then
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
fi
if [ "$WHICH" = all ] || [ "$WHICH" = a1 ]; then
  $F errpast 1406 $O --flips 27 --seed 1406 $W/*.words > $H/run_build_layout_errpast_1406.log 2>&1
  for mm in "errpast bl-errtag" "errpast bl-errpast-code" "errpast bl-errpast-strict" "ok bl-frame-below" \
            "ok bl-frame-caller" "ok bl-saves" "ok bl-sret"; do
    set -- $mm
    $F $1 1407 $O --flips 3 --seed 1407 --mutate $2 $W/*.words > $H/run_build_layout_${1}_mutation_${2}_1407.log 2>&1
  done
fi
if [ "$WHICH" = all ] || [ "$WHICH" = b2 ]; then
  $F err 1895 $O --flips 9 --seed 1895 $W/*.words > $H/run_build_layout_err_1895.log 2>&1
  $F err 1896 $O --flips 3 --seed 1896 --mutate bl-errword $W/*.words \
    > $H/run_build_layout_err_mutation_bl-errword_1896.log 2>&1
fi
