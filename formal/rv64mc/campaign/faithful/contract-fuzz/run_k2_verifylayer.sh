#!/bin/bash
# Wave K2's capture runs for `verify_layer`: the contract and every cut predicate over the fixtures, honest, then
# one mutation of the contract (`vl-post-value`) and one of a cut (`vl-cut-proj`).
H=$(cd "$(dirname "$0")" && pwd); W=${WORDS:?the words directory}
cd $H
CUTS=$(python3 -I -c "import sys; sys.path.insert(0, '.'); import capture
print(' '.join('--cut ' + k for k in capture.CUTS if k.startswith('vl-')))")
timeout 7200 python3 -I capture.py --contracts k2verifylayer $CUTS --flips 1 --seed 2201 --jobs 8 $W/*.words \
  > run_capture_k2_verifylayer_2201.log 2>&1; echo "rc=$?" >> run_capture_k2_verifylayer_2201.log
for mu in vl-post-value vl-cut-proj; do
  timeout 3000 python3 -I capture.py --contracts k2verifylayer $CUTS --mutate $mu --seed 2202 --jobs 2 \
    $W/chain4-rate1.words $W/hint-rate4.words > run_capture_k2_verifylayer_mut_${mu}_2202.log 2>&1
  echo "rc=$?" >> run_capture_k2_verifylayer_mut_${mu}_2202.log
done
