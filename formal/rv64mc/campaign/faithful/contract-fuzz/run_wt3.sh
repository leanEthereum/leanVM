#!/bin/bash
# The runs of `wt3.py` whose logs are `run_wt3_*.log`: each mode on random states, then once with its mutations.
H=$(cd "$(dirname "$0")" && pwd); ELF=$H/../../../out/genF.elf
r() { local log=$1; shift; timeout 7200 python3 -I $H/wt3.py $H $ELF "$@" > $H/$log 2>&1 & }
for m in frob box clone fromelem rwdrop; do r run_wt3_${m}_931.log $m 3000 931; done
r run_wt3_badargs_932.log badargs 400 932
for m in frob clone fromelem rwdrop; do r run_wt3_${m}_mut_933.log $m 300 933 1; done
wait
