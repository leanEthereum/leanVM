#!/bin/bash
# The runs of `wt2b.py` whose logs are `run_wt2b_*.log`: each mode on constructed states, then once with one of
# `contracts/t2b.py`'s mutations (`merkle-P-temp`: the peak without the leaf's buffer; `sumcheck-panic-err`: the
# reference takes `absorb`'s panic for an `Err`).
H=$(cd "$(dirname "$0")" && pwd); ELF=$H/../../../out/genF.elf
r() { local log=$1; shift; timeout 7200 python3 -I $H/wt2b.py $H $ELF "$@" > $H/$log 2>&1 & }
r run_wt2b_merkle_761.log merkle 3000 761
r run_wt2b_sumcheck_762.log sumcheck 3000 762
r run_wt2b_merkle_mut_861.log merkle 500 861 merkle-P-temp
r run_wt2b_sumcheck_mut_862.log sumcheck 500 862 sumcheck-panic-err
wait
