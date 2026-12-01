#!/bin/bash
# The runs of `bytecode_new.py` whose logs are `run_bytecode_new_*.log`, `run_keccak_*.log`, `run_aborts_*.log`.
H=$(cd "$(dirname "$0")" && pwd); ELF=$H/../../../out/genF.elf
r() { local log=$1; shift; timeout 7200 python3 -I $H/bytecode_new.py $H $ELF "$@" > $H/$log 2>&1 & }
for s in 101 102 103 104 105 106; do r run_bytecode_new_small_$s.log new 3000 $s 6; done
for s in 201 202 203 204; do r run_bytecode_new_mid_$s.log new 40 $s 10 7; done
for s in 301 302 303 304; do r run_bytecode_new_k11_$s.log new 12 $s 11 11; done
r run_bytecode_new_k12_401.log new 4 401 12 12
r run_bytecode_new_k13_402.log new 2 402 13 13
r run_bytecode_new_k14_403.log new 2 403 14 14
r run_keccak_501.log keccak 3000 501
r run_aborts_502.log aborts 300 502
r run_memcpy_gen_601.log memcpy_gen 20000 601
# block shapes forced: every free slot distinct, every op KECCAK (slots 4 to 11 free), no KECCAK (slots 7 to 15 zero:
# blocks with no nonzero word), every free slot zero
r run_bytecode_new_k11_distinct_311.log new 6 311 11 11 distinct
r run_bytecode_new_k11_keccak_312.log new 6 312 11 11 keccak
r run_bytecode_new_k11_nokeccak_313.log new 6 313 11 11 nokeccak
r run_bytecode_new_k12_zeros_314.log new 4 314 12 12 zeros
r run_bytecode_new_k14_distinct_315.log new 3 315 14 14 distinct
wait
