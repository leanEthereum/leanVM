#!/bin/bash
# Wave L5's runs of `cut_build_layout.py`, every run in parallel under a timeout. WORDS is the fixtures' directory; the
# truncated fixtures (`-trunc`), which halt before `build_layout`, are left out. `modes`: the capture, `shape` and
# `stop` modes on every fixture (six shards each, one seed per shard). `mutations`: each deliberate mutation on one
# fixture. `aim`: one run per allocation or grow site, each on three fixtures (seeds from 1841). `err` (review N1):
# mode `err` on every fixture, seeds 1871 to 1878. `b2` (review B1, B2): the capture (1881 to 1886), three shards of
# `shape` (1887 to 1889), three aimed sites past the changed cuts (1890 to 1892), the mutations again (1893) and
# `errword` in mode `err` (1894). `data` (`KT`'s and `CC`'s static-data form): the capture (1901 to 1906), three
# shards of `shape` (1907 to 1909), and the mutations `base` and `regs` (1910).
H=$(cd "$(dirname "$0")" && pwd); W=${WORDS:?set WORDS to the directory of the fixtures}
F="timeout 7200 python3 -I $H/cut_build_layout.py"
IN=$(mktemp); ls $W/*.words | grep -v -- -trunc > $IN
pids=()
case ${1:-all} in modes|all)
for m in capture:1801 shape:1811 stop:1821; do
  mode=${m%:*}; s0=${m#*:}
  for k in 0 1 2 3 4 5; do
    s=$((s0 + k))
    $F $mode $s - $(awk -v k=$k 'NR % 6 == k' $IN) > $H/run_cut_build_layout_${mode}_$s.log 2>&1 &
    pids+=($!)
  done
done;; esac
case ${1:-all} in mutations|all)
for mu in heap model frame saved sret cap charge regs; do
  $F capture 1831 $mu $W/chain4-rate1.words > $H/run_cut_build_layout_mutation_${mu}_1831.log 2>&1 &
  pids+=($!)
done;; esac
case ${1:-all} in aim|all)
s=1841
for site in 91 305 347 383 460 502 538 612 626 645 659 676 761 813 831 909 970 1038 \
    724 737 747 855 958 1364 188 998 1198 1017; do
  $F aim $s sites:$site $(awk -v k=$s 'NR % 8 == k % 8' $IN | head -3) > $H/run_cut_build_layout_aim_$s.log 2>&1 &
  pids+=($!); s=$((s + 1))
done;; esac
case ${1:-all} in err|all)
for s in 1871 1872 1873 1874 1875 1876 1877 1878; do
  $F err $s - $(cat $IN) > $H/run_cut_build_layout_err_$s.log 2>&1 &
  pids+=($!)
done;; esac
case ${1:-all} in b2|all)
for k in 0 1 2 3 4 5; do
  s=$((1881 + k))
  $F capture $s - $(awk -v k=$k 'NR % 6 == k' $IN) > $H/run_cut_build_layout_capture_$s.log 2>&1 &
  pids+=($!)
done
for k in 0 1 2; do
  s=$((1887 + k))
  $F shape $s - $(awk -v k=$k 'NR % 6 == k' $IN) > $H/run_cut_build_layout_shape_$s.log 2>&1 &
  pids+=($!)
done
s=1890
for site in 1038 1364 958; do
  $F aim $s sites:$site $(awk -v k=$s 'NR % 8 == k % 8' $IN | head -3) > $H/run_cut_build_layout_aim_$s.log 2>&1 &
  pids+=($!); s=$((s + 1))
done
for mu in heap model frame saved sret cap charge regs; do
  $F capture 1893 $mu $W/chain4-rate1.words > $H/run_cut_build_layout_mutation_${mu}_1893.log 2>&1 &
  pids+=($!)
done
$F err 1894 errword $W/chain4-rate1.words $W/hint-rate4.words $W/fibonacci-rate4.words \
  > $H/run_cut_build_layout_err_mutation_errword_1894.log 2>&1 &
pids+=($!);; esac
case ${1:-all} in data|all)
for k in 0 1 2 3 4 5; do
  s=$((1901 + k))
  $F capture $s - $(awk -v k=$k 'NR % 6 == k' $IN) > $H/run_cut_build_layout_capture_$s.log 2>&1 &
  pids+=($!)
done
for k in 0 1 2; do
  s=$((1907 + k))
  $F shape $s - $(awk -v k=$k 'NR % 6 == k' $IN) > $H/run_cut_build_layout_shape_$s.log 2>&1 &
  pids+=($!)
done
for mu in base regs; do
  $F capture 1910 $mu $W/chain4-rate1.words > $H/run_cut_build_layout_mutation_${mu}_1910.log 2>&1 &
  pids+=($!)
done;; esac
for p in "${pids[@]}"; do wait $p; done
rm -f $IN
