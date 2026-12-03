#!/bin/bash
# Wave K3's runs of `verify_keccak`: the contract `VerifyKeccakC` over the fixtures with one flip each; the
# unit-constructed states (`wk3_verifykeccak.py`: truncated streams at each callee, `absorb`'s panic, the unchecked
# transcript, the shapes' `require`, adversarial slot placement); then the deliberate mutations: `Pre`, the post, the
# stop, the `Err` post and `P`.
H=$(cd "$(dirname "$0")" && pwd); W=${WORDS:?the words directory}; cd $H
F=$W/chain4-rate1.words
timeout 7200 python3 -I capture.py --contracts k3 --flips 1 --seed 3141 --jobs 8 $W/*.words \
  > run_capture_k3_3141.log 2>&1; echo "rc=$?" >> run_capture_k3_3141.log
S="ground unchecked ls:3 ls:30 slotnext"
for n in 0 1 2 48 100 130 600 1180 1200 1215 1230 1240 1249; do S="$S short:$n"; done
for k in 0 7 99 1234 54321 999999; do S="$S slot:$k"; done
S="$S unchecked+short:1240 unchecked+slot:77 full:16 full:4096 full:30000 slot:5+full:1024"
timeout 7200 python3 -I wk3_verifykeccak.py $F $S --jobs 8 > run_wk3_verifykeccak_3142.log 2>&1
echo "rc=$?" >> run_wk3_verifykeccak_3142.log
for ms in k3-pre-depth:unchecked k3-post-slices:unchecked k3-stop-noroom:full:4096 k3-err-ok:short:0 k3-p-low:slot:7; do
  mu=${ms%%:*}; sc=${ms#*:}
  timeout 3600 python3 -I wk3_verifykeccak.py $F $sc --mutate $mu > run_wk3_verifykeccak_mut_${mu}_3143.log 2>&1
  echo "rc=$?" >> run_wk3_verifykeccak_mut_${mu}_3143.log
done
