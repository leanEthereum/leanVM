#!/bin/bash
# Wave L3's runs for `TablesC`: the capture on every fixture, the perturbed modes `heap`, `stack`, `full`, and the
# deliberate mutations (`contracts/tables.py`'s `MUTATIONS`), each of which must fail; then `cut_tables.py`'s `frame`,
# `saved` and `sret` mutations (review B-2). WORDS is the fixtures' directory; every `fuzz_tables.py` run checks the
# value by the Model route (Lean, through `lean-slot.sh`).
H=$(cd "$(dirname "$0")" && pwd); W=${WORDS:?set WORDS to the directory of the fixtures}
export LEAN_SLOT_NOSCOPE=1 LEAN_SLOTS=12 LEAN_SLOT_MIN_FREE=40
L=${CAPTURE_LEAN_DIR:-$H/capture-lean}
F="timeout 5400 python3 -I $H/fuzz_tables.py"
O="--contracts tables --model --model-dir $L --jobs 16"
$F capture 1501 $O --flips 1 --seed 1501 $W/*.words > $H/run_tables_capture_1501.log 2>&1
$F heap 1502 $O --flips 55 --seed 1502 $W/*.words > $H/run_tables_heap_1502.log 2>&1
$F stack 1503 $O --flips 27 --seed 1503 $W/*.words > $H/run_tables_stack_1503.log 2>&1
$F full 1504 $O --flips 27 --seed 1504 $W/*.words > $H/run_tables_full_1504.log 2>&1
for mm in "heap tb-P-low" "heap tb-P-charge" "heap tb-value" "heap tb-pad" "heap tb-bufs-drop" "heap tb-bs-stale" \
          "stack tb-pre-heap" "stack tb-out-short" "full tb-stop-loose"; do
  set -- $mm
  $F $1 1505 $O --flips 3 --seed 1505 --mutate $2 $W/*.words > $H/run_tables_${1}_mutation_${2}_1505.log 2>&1
done
C="$W/chain4-rate1.words $W/hint-rate4-flip.words $W/wots-walk-rate1-trunc.words"
for m in frame saved sret; do
  timeout 3600 python3 -I $H/cut_tables.py 1506 $m $C > $H/run_cut_tables_mutation_${m}_1506.log 2>&1
done
