#!/bin/bash
# Wave L1's capture runs (`contracts/layout.py`): every dynamic call on the fixtures and one random flip of each,
# then each deliberate mutation once on one fixture. WORDS is the directory of the fixtures' `.words` files.
H=$(cd "$(dirname "$0")" && pwd); W=${WORDS:?set WORDS to the fixtures' .words directory}
timeout 7200 python3 -I $H/capture.py --contracts l1 --flips 1 --seed 1101 --jobs 16 $W/*.words \
  > $H/run_capture_l1_1101.log 2>&1
for mu in l1-col-off1 l1-as-weight l1-se-drop l1-drop-own l1-P-low; do
  timeout 1800 python3 -I $H/capture.py --contracts l1 --mutate $mu $W/chain4-rate1-flip.words \
    > $H/run_capture_l1_mut_${mu}_1102.log 2>&1
done
