#!/bin/bash
# Wave K2's runs of `keccak::open`: the contract `OpenC` and its nine cut predicates over the fixtures with one flip
# each; the unit-constructed states (`wk2_open.py`: `sumcheck`'s `Err`, `absorb`'s panic, `first`/`count` edges);
# then the deliberate mutations: the post's row and a cut on two fixtures, `Pre`, the stop, the `Err` cut and the
# `Err` post on the unit states.
H=$(cd "$(dirname "$0")" && pwd); W=${WORDS:?the words directory}; cd $H
C=""; for c in open-fill open-sumcheck open-loops open-seg open-lane open-inner open-latch open-ok open-err; do
  C="$C --cut $c"; done
F=$W/chain4-rate1.words
timeout 7200 python3 -I capture.py --contracts k2open $C --flips 1 --seed 2141 --jobs 8 $W/*.words \
  > run_capture_k2_open_2141.log 2>&1; echo "rc=$?" >> run_capture_k2_open_2141.log
timeout 3600 python3 -I wk2_open.py $F short:0 short:5 ground fc:0:0 fc:0:1 fc:0:2 fc:1:1 fc:2:0 --jobs 8 \
  > run_wk2_open_2142.log 2>&1; echo "rc=$?" >> run_wk2_open_2142.log
for mu in k2open-row-off k2open-cut-seg; do
  timeout 3600 python3 -I capture.py --contracts k2open $C --mutate $mu --seed 2143 --jobs 2 \
    $F $W/hint-rate4.words > run_capture_k2_open_mut_${mu}_2143.log 2>&1
  echo "rc=$?" >> run_capture_k2_open_mut_${mu}_2143.log
done
for ms in k2open-pre-weights:fc:0:0 k2open-stop-nofail:ground k2open-errcut-model:short:0 k2open-err-ok:short:0; do
  mu=${ms%%:*}; sc=${ms#*:}
  timeout 3600 python3 -I wk2_open.py $F $sc --mutate $mu > run_wk2_open_mut_${mu}_2144.log 2>&1
  echo "rc=$?" >> run_wk2_open_mut_${mu}_2144.log
done
