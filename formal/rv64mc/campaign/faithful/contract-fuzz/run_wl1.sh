#!/bin/bash
# Wave L1's capture runs (`contracts/layout.py`), with batch I's fixed capture.py (stops, own frames, windows,
# conventions): every dynamic call on the fixtures and one random flip of each; each deliberate mutation once on
# one fixture; the peak and drift control on the twelve honest fixtures. WORDS is the fixtures' directory.
H=$(cd "$(dirname "$0")" && pwd); W=${WORDS:?set WORDS to the directory of the fixtures}
timeout 7200 python3 -I $H/capture.py --contracts l1 --flips 1 --seed 1103 --jobs 16 $W/*.words \
  > $H/run_capture_l1_1103.log 2>&1
for mu in l1-col-off1 l1-as-weight l1-se-drop l1-drop-own; do
  timeout 1800 python3 -I $H/capture.py --contracts l1 --mutate $mu $W/chain4-rate1-flip.words \
    > $H/run_capture_l1_mut_${mu}_1104.log 2>&1
done
timeout 7200 python3 -I $H/capture.py --contracts l1 --mutate l1-P-low --jobs 12 \
  $(ls $W/*.words | grep -v -- '-flip\|-trunc') > $H/run_capture_l1_mut_l1-P-low_1104.log 2>&1
