#!/bin/bash
# The runs of `wt2.py` whose logs are `run_wt2_*.log`: each mode on random states, then once with t2.py's mutations.
H=$(cd "$(dirname "$0")" && pwd); ELF=$H/../../../out/genF.elf
r() { local log=$1; shift; timeout 7200 python3 -I $H/wt2.py $H $ELF "$@" > $H/$log 2>&1 & }
r run_wt2_duplex_731.log duplex 3000 731
r run_wt2_sample_732.log sample 3000 732
r run_wt2_nextscalar_733.log nextscalar 5000 733
r run_wt2_grind_734.log grind 5000 734
for m in duplex sample nextscalar grind; do r run_wt2_${m}_mut_831.log $m 200 831 1; done
wait
