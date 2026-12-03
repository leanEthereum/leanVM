#!/bin/bash
# Wave L2's runs for the seven `Flushes` contracts (`contracts/flushes.py`): the capture on every fixture, the
# perturbed modes `heap`, `stack`, `full`, `shape`, `place`, and the deliberate mutations (`MUTATIONS`), each of which must
# fail; then `sim_tables_budget.py`'s m1 sum. WORDS is the fixtures' directory; every run but the mutations' checks
# the value by the Model route (Lean, through `lean-slot.sh`).
H=$(cd "$(dirname "$0")" && pwd); W=${WORDS:?set WORDS to the directory of the fixtures}
export LEAN_SLOT_NOSCOPE=1 LEAN_SLOTS=12 LEAN_SLOT_MIN_FREE=40
L=${CAPTURE_LEAN_DIR:-$H/capture-lean}
F="timeout 5400 python3 -I $H/fuzz_flushes.py"
O="--contracts flushes --jobs 16"
M="--model --model-dir $L"
$F capture 2101 $O $M --flips 1 --seed 2101 $W/*.words > $H/run_flushes_capture_2101.log 2>&1
$F heap 2102 $O $M --flips 7 --seed 2102 $W/*.words > $H/run_flushes_heap_2102.log 2>&1
$F stack 2103 $O $M --flips 7 --seed 2103 $W/*.words > $H/run_flushes_stack_2103.log 2>&1
$F full 2104 $O $M --flips 7 --seed 2104 $W/*.words > $H/run_flushes_full_2104.log 2>&1
$F shape 2105 $O $M --flips 7 --seed 2105 $W/*.words > $H/run_flushes_shape_2105.log 2>&1
# after the review (m2, m3): `full` with the gap drawn from the targeted call's peak, `place`
$F full 2204 $O $M --flips 15 --seed 2204 $W/*.words > $H/run_flushes_full_2204.log 2>&1
$F place 2207 $O $M --flips 15 --seed 2207 $W/*.words > $H/run_flushes_place_2207.log 2>&1
S="$W/chain4-rate1.words $W/hint-rate4.words $W/fibonacci-rate4.words $W/unroll-rate4.words"
for mm in "capture fl-value" "capture fl-bufs-drop" "capture fl-live-keep" "capture fl-own-noconsume" \
          "capture fl-kept-own" "capture fl-hdr-heap" "capture fl-P-nogrow" "capture fl-P-noclone" \
          "full fl-stop-loose" "capture fl-out-short" "stack fl-c3-payload" "capture fl-cols-stack"; do
  set -- $mm
  X=; [ $2 = fl-value ] && X="$M"; [ $1 = capture ] || X="--flips 15"
  $F $1 2106 $O $X --seed 2106 --mutate $2 $S > $H/run_flushes_${1}_mutation_${2}_2106.log 2>&1
done
$F full 2206 $O --flips 15 --seed 2206 --mutate fl-stop-loose $S > $H/run_flushes_full_mutation_fl-stop-loose_2206.log 2>&1
timeout 600 python3 -I $H/sim_tables_budget.py > $H/run_flushes_m1.log 2>&1
