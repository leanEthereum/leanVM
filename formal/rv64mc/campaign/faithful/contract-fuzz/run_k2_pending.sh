#!/bin/bash
# Wave K2's runs of `contracts/k2_pending.py`: every contract over the fixtures with one flip each, then one
# deliberate mutation per contract on four fixtures (each must fail).
H=$(cd "$(dirname "$0")" && pwd); W=${WORDS:?the words directory}; cd $H
timeout 7000 python3 -I capture.py --contracts k2pending --flips 1 --seed 1201 --jobs 8 $W/*.words \
  > run_capture_k2_pending_1201.log 2>&1; echo "rc=$?" >> run_capture_k2_pending_1201.log
F4="$W/chain4-rate1.words $W/hint-rate4.words $W/fibonacci-rate4.words $W/wots-walk-rate1.words"
for mu in k2-sample-swap k2-grind-off k2-ns-off1 k2-sc-len k2-ek-one; do
  timeout 7000 python3 -I capture.py --contracts k2pending --mutate $mu --seed 1202 --jobs 4 $F4 \
    > run_capture_k2_pending_mut_${mu}_1202.log 2>&1; echo "rc=$?" >> run_capture_k2_pending_mut_${mu}_1202.log
done
