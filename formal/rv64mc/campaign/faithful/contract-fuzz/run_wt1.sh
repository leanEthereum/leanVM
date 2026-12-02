#!/bin/bash
# The runs of `wt1.py` whose logs are `run_wt1_*.log`: each mode on random states, then once with a wrong reference.
H=$(cd "$(dirname "$0")" && pwd); ELF=$H/../../../out/genF.elf
r() { local log=$1; shift; timeout 7200 python3 -I $H/wt1.py $H $ELF "$@" > $H/$log 2>&1 & }
r run_wt1_memset_gen_701.log memset_gen 5000 701
r run_wt1_memmove_702.log memmove 3000 702
r run_wt1_memcpy_rd_703.log memcpy_rd 3000 703
r run_wt1_memcmp_704.log memcmp 5000 704
r run_wt1_keccak_f_705.log keccak_f 2000 705
r run_wt1_stubs_706.log stubs 2000 706
for m in memset_gen memmove memcpy_rd memcmp keccak_f stubs; do r run_wt1_${m}_mut_799.log $m 100 799 1; done
wait
