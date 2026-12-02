#!/bin/bash
# Wave K2's runs for `verify_layer` (review of K2 statements): the contract and every cut predicate over the 36
# fixture files with one flip each; mutations of the contract's post (`vl-post-value`), a cut (`vl-cut-proj`) and
# the `Pre` (`vl-pre-weights`); the unit-constructed states of `wk2_verifylayer.py` (the unchecked path, the five
# forwarded `Err`s, `absorb`'s panic, the two failed checks) and their mutations of the stop (`vl-stop-nofail`) and of
# an error cut (`vl-errcut-tag`).
H=$(cd "$(dirname "$0")" && pwd); W=${WORDS:?the words directory}
cd $H
CUTS=$(python3 -I -c "import sys; sys.path.insert(0, '.'); import capture
print(' '.join('--cut ' + k for k in capture.CUTS if k.startswith('vl-')))")
timeout 7200 python3 -I capture.py --contracts k2verifylayer $CUTS --flips 1 --seed 2401 --jobs 8 $W/*.words \
  > run_capture_k2_verifylayer_2401.log 2>&1; echo "rc=$?" >> run_capture_k2_verifylayer_2401.log
for mu in vl-post-value vl-cut-proj vl-pre-weights; do
  timeout 3000 python3 -I capture.py --contracts k2verifylayer $CUTS --mutate $mu --seed 2402 --jobs 2 \
    $W/chain4-rate1.words $W/hint-rate4.words > run_capture_k2_verifylayer_mut_${mu}_2402.log 2>&1
  echo "rc=$?" >> run_capture_k2_verifylayer_mut_${mu}_2402.log
done
S="unchecked ground value weight:100 short:0 short:46 short:47 short:48 short:55 short:60 short:85 short:92 short:93
   unchecked+short:47 unchecked+short:60 unchecked+short:93"
timeout 3000 python3 -I wk2_verifylayer.py $W/chain4-rate1.words $S --jobs 8 > run_wk2_verifylayer_2403.log 2>&1
echo "rc=$?" >> run_wk2_verifylayer_2403.log
timeout 3000 python3 -I wk2_verifylayer.py $W/chain4-rate1.words ground --mutate vl-stop-nofail \
  > run_wk2_verifylayer_mut_vl-stop-nofail_2404.log 2>&1
echo "rc=$?" >> run_wk2_verifylayer_mut_vl-stop-nofail_2404.log
timeout 3000 python3 -I wk2_verifylayer.py $W/chain4-rate1.words short:48 --mutate vl-errcut-tag \
  > run_wk2_verifylayer_mut_vl-errcut-tag_2404.log 2>&1
echo "rc=$?" >> run_wk2_verifylayer_mut_vl-errcut-tag_2404.log
