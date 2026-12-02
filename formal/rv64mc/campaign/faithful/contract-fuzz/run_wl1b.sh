#!/bin/bash
# Wave L1b's runs for the corrected `SpecExtendFormC`: the capture on every fixture (WORDS, the fixtures' directory),
# the unit-state fuzzer's four modes, and one mutation of the `Pre`, the post and the stop each.
H=$(cd "$(dirname "$0")" && pwd); W=${WORDS:?set WORDS to the directory of the fixtures}; E=$H/../../../out/genF.elf
timeout 3600 python3 -I $H/capture.py --contracts l1 --flips 1 --seed 1201 --jobs 16 $W/*.words \
  > $H/run_capture_l1_1201.log 2>&1
for m in empty noreserve reserve full; do
  timeout 3600 python3 -I $H/fuzz_l1b.py $E $m 2000 1202 > $H/run_fuzz_l1b_${m}_1202.log 2>&1
done
for mm in "empty pre-apart" "reserve cap-off" "noreserve cap-off" "full stop-loose"; do
  set -- $mm
  timeout 1800 python3 -I $H/fuzz_l1b.py $E $1 200 1203 $2 > $H/run_fuzz_l1b_${1}_mutation_${2}_1203.log 2>&1
done
for m in as-grow as-nogrow; do
  timeout 3600 python3 -I $H/fuzz_l1b.py $E $m 2000 1302 > $H/run_fuzz_l1b_${m}_1302.log 2>&1
  timeout 1800 python3 -I $H/fuzz_l1b.py $E $m 200 1303 as-cap-off > $H/run_fuzz_l1b_${m}_mutation_as-cap-off_1303.log 2>&1
done
timeout 3600 python3 -I $H/capture.py --contracts l1 --flips 1 --seed 1304 --jobs 12 $W/*.words \
  > $H/run_capture_l1_1304.log 2>&1
