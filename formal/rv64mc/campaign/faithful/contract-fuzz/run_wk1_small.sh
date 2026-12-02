#!/bin/bash
# Wave K1's runs for `segments` and `Zip::new`: the unit fuzzer (`wk1_small.py`) on random states and with a wrong
# reference, and `capture.py` over the fixtures, honest and with a deliberate mutation.
H=$(cd "$(dirname "$0")" && pwd); ELF=$H/../../../out/genF.elf; W=${WORDS:?the words directory}
for m in segments zip_new; do
  timeout 600 python3 -I $H/wk1_small.py $H $ELF $m 3000 921 > $H/run_wk1_${m}_921.log 2>&1
  timeout 600 python3 -I $H/wk1_small.py $H $ELF $m 300 999 1 > $H/run_wk1_${m}_mut_999.log 2>&1
done
cd $H
timeout 3000 python3 -I capture.py --contracts k1small --flips 1 --seed 941 --jobs 6 $W/*.words \
  > run_capture_k1_small_941.log 2>&1; echo "rc=$?" >> run_capture_k1_small_941.log
for mu in k1-segments-lt k1-zip-index; do
  timeout 3000 python3 -I capture.py --contracts k1small --mutate $mu --seed 942 --jobs 2 \
    $W/chain4-rate1.words $W/hint-rate4.words > run_capture_k1_small_mut_${mu}_942.log 2>&1
  echo "rc=$?" >> run_capture_k1_small_mut_${mu}_942.log
done
