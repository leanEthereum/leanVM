#!/bin/bash
# Wave K3's runs of `verify_keccak`: the contract `VerifyKeccakC` over the fixtures with one flip each; the
# unit-constructed states (`wk3_verifykeccak.py`: truncated streams at each callee, a ground challenge at the entry
# (an `Err`: it is taken as the segment's challenge; `grind_check` does not panic at 0 bits), the unchecked
# transcript, the shapes' `require`, adversarial slot placement, heap exhaustion); then the deliberate mutations:
# `Pre`, the post, the stop, the `Err` post and `P`. Then the cut predicates (`contracts/k3_cuts.py`, `vk-*`): over
# the fixtures, over the scenarios that reach every cut (each `Err` entry, the unchecked split, `log_steps` 4, 5,
# 12 and 16, `instance` and `output` on the caller's stack), and the cuts' mutations, each of which must be caught.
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

# ---- the cut predicates (`ProofF/Keccak/VerifyKeccak/Cut.lean`) ----
# rule 17: the cuts' liveness (the map's section 6 lists what is dead on purpose and why these options)
LV="--exact-args --saved 0x9e8:0xa50 --sret allocateFirstFit:24,concat:24,eqKernel:24,verifyLayer:88,open:1064"
LV="$LV,sumcheck:40,multilinearEvalE:24 --decided 29:fall,31:taken,345:fall,347:taken,683:fall,686:taken,535:fall"
# the arities of the callees whose arguments end before a register set earlier (each contract's `Pre` and `Post`;
# the panic stubs' `AbortsH` holds from any state, so they read none)
LV="$LV --arity duplex:1 --arity clmul:2 --arity concat:3 --arity eqKernel:3 --arity verifyLayer:6"
LV="$LV --arity panicBoundsCheck:0 --arity panicFmt:0 --arity sliceIndexFail:0"
LL=""; for c in 109 149 252 294 336 488 564 541 682 823 892 1094 1174 1096; do LL="$LL $c:C$c"; done
for c in 627 637 670 902 917 925 929 1034 1042 1051 948 957 1015 1023; do LL="$LL $c:E$c"; done
timeout 300 python3 -I liveness.py ../../../Rv64mc/GenF/Tmpl/Verifier/Keccak/VerifyKeccak.lean \
  --cuts ../../../Rv64mcFaithful/ProofF/Keccak/VerifyKeccak/Cut.lean --dead ../maps/verify-keccak.md $LV $LL \
  > liveness_vk.out 2>&1; echo "rc=$?" >> liveness_vk.out
CA=""
for c in 109 149 252 294 336 488 564 541 682 823 892 1094 1174 1096 \
    e627 e637 e670 e902 e917 e925 e929 e1034 e1042 e1051 e948 e957 e1015 e1023; do CA="$CA --cut vk-$c"; done
timeout 7200 python3 -I capture.py --contracts k3 $CA --flips 1 --seed 3151 --jobs 8 $W/*.words \
  > run_capture_k3cut_3151.log 2>&1; echo "rc=$?" >> run_capture_k3cut_3151.log
# chain4-rate1's call reads the stream at: committed 0, the layers 1 to 1152, the outputs' open 1153 to 1164, the
# word 1165, the pack's sumcheck 1166 to 1173, the inputs' open 1174 to 1185, the slices 1186 to 1249
S="unchecked short:0 short:1 short:100 short:1155 short:1165 flip:1165 short:1168 short:1176 short:1200 flip:1249"
S="$S short:1250 unchecked+trunc:4 unchecked+trunc:5 unchecked+inst:12 unchecked+inst:16 stackio unchecked+stackio"
# rule 16: the slot moved on the caller's stack; `Err` entries away from `log_steps = 9` (the checked cuts are
# reached only at 9, the fixtures' shape)
S="$S slot:7 slot:5+short:100 slotnext unchecked+trunc:4+short:100 unchecked+inst:12+short:100"
timeout 7200 python3 -I wk3_verifykeccak.py $F $S --jobs 8 > run_wk3_verifykeccak_cut_3152.log 2>&1
echo "rc=$?" >> run_wk3_verifykeccak_cut_3152.log
for ms in k3-cut-slot88:short:1 k3-cut-j:short:1 k3-cut-step:short:200 k3-cut-blocks:short:100 \
    k3-cut-cont:short:0 k3-cut-apart:short:1250 k3-cut-cap:short:100 k3-cut-errcap:short:1176; do
  mu=${ms%%:*}; sc=${ms#*:}
  timeout 3600 python3 -I wk3_verifykeccak.py $F $sc --mutate $mu > run_wk3_verifykeccak_cutmut_${mu}_3153.log 2>&1
  echo "rc=$?" >> run_wk3_verifykeccak_cutmut_${mu}_3153.log
done
