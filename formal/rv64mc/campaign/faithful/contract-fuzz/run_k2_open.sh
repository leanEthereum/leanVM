#!/bin/bash
# Wave K2's capture runs of `keccak::open`: the contract `OpenC` and its nine cut predicates over the fixtures with
# one flip each, then the two deliberate mutations (the reference row, the segment cut) on two fixtures.
H=$(cd "$(dirname "$0")" && pwd); W=${WORDS:?the words directory}; cd $H
C=""; for c in open-fill open-sumcheck open-loops open-seg open-lane open-inner open-latch open-ok open-err; do
  C="$C --cut $c"; done
timeout 7200 python3 -I capture.py --contracts k2open $C --flips 1 --seed 2121 --jobs 8 $W/*.words \
  > run_capture_k2_open_2121.log 2>&1; echo "rc=$?" >> run_capture_k2_open_2121.log
for mu in k2open-row-off k2open-cut-seg; do
  timeout 3600 python3 -I capture.py --contracts k2open $C --mutate $mu --seed 2122 --jobs 2 \
    $W/chain4-rate1.words $W/hint-rate4.words > run_capture_k2_open_mut_${mu}_2122.log 2>&1
  echo "rc=$?" >> run_capture_k2_open_mut_${mu}_2122.log
done
