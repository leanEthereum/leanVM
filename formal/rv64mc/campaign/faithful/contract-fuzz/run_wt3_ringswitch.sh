#!/bin/bash
# The runs of `wt3_ringswitch.py` whose logs are `run_wt3rs_*.log`: random states, a full heap, the mutations, then the
# cut shapes (`cuts`) and their mutations.
H=$(cd "$(dirname "$0")" && pwd); ELF=$H/../../../out/genF.elf
r() { local log=$1; shift; timeout 7200 python3 -I $H/wt3_ringswitch.py $H $ELF "$@" > $H/$log 2>&1 & }
for s in 936 937 938 939; do r run_wt3rs_rand_$s.log rand 600 $s; done
r run_wt3rs_room_940.log room 400 940
r run_wt3rs_mut_941.log rand 300 941 1
for s in 974 975; do r run_wt3rs_cuts_$s.log cuts 300 $s; done
r run_wt3rs_cuts_mut_co_top_972.log cuts 40 972 rs-co-top
r run_wt3rs_cuts_mut_psi_973.log cuts 40 973 rs-cut-psi
wait
