# Hotwire benchmarks

Experimental prover, `bench/bench.sh experimental`: `--repeat 3`, 4 threads pinned to 4 cores and 8 threads to 8 (`taskset -c 0-7`). Proving time in seconds, peak RAM in GiB. Machines:

| name | CPU |
|---|---|
| Zen 4 | AMD Ryzen 7 PRO 8700GE (AVX-512, 8 cores) |
| Arrow Lake | Intel Core Ultra 7 265 (AVX2, P-cores 0 to 7) |
| Zen 5 | AMD EPYC 9355P (AVX-512, 32 cores), two machines |

Benchmarks:

- aggregate: `aggregate --xmss 1300 --log-inv-rate 2`
- recursion: `recursion --n 16 --xmss-per-leaf 1300 --leaf-log-inv-rate 2 --log-inv-rate 1`

Commits:

| commit | what |
|---|---|
| [`c2ca69cbae`](https://github.com/leanEthereum/leanVM/commit/c2ca69cbae) | main: 192-bit field, plain WHIR |
| [`5bbbd26e30`](https://github.com/leanEthereum/leanVM/commit/5bbbd26e30) | main merged into hotwire |
| [`89a8ac3bad`](https://github.com/leanEthereum/leanVM/commit/89a8ac3bad) | link round 1 |
| [`47e285279c`](https://github.com/leanEthereum/leanVM/commit/47e285279c) | link round 2 |
| [`16c29c7607`](https://github.com/leanEthereum/leanVM/commit/16c29c7607) | link round 3 |

## Merge: main → hotwire

`c2ca69cbae` → `5bbbd26e30`, one run each.

| machine | benchmark | 4 threads | 8 threads | RAM (4 threads) |
|---|---|---|---|---|
| Zen 4 | aggregate | 1.300 → 1.296 (−0.3%) | 0.870 → 0.840 (−3.4%) | 4.11 → 3.06 (−26%) |
| Zen 4 | recursion | 1.825 → 2.216 (+21.4%) | 1.320 → 1.510 (+14.4%) | 7.03 → 4.21 (−40%) |
| Arrow Lake | aggregate | 1.382 → 1.135 (−17.9%) | 0.818 → 0.674 (−17.6%) | 4.11 → 3.05 (−26%) |
| Arrow Lake | recursion | 1.858 → 2.044 (+10.0%) | 1.178 → 1.248 (+5.9%) | 7.02 → 4.21 (−40%) |
| Zen 5 | aggregate | 0.826 → 0.799 (−3.3%) | 0.444 → 0.437 (−1.6%) | 4.11 → 3.06 (−26%) |
| Zen 5 | recursion | 1.191 → 1.528 (+28.3%) | 0.691 → 0.871 (+26.0%) | 7.00 → 4.21 (−40%) |

## Why recursion was slower: traces

Recursion, 4 threads, `--tracing`, ms. "old main" and "old hotwire" are the trees before the 192-bit field, on the 128-bit field.

| tree | Zen 5: proving | Zen 5: bus + constraints, or link | Arrow Lake: proving | Arrow Lake: bus + constraints, or link |
|---|---|---|---|---|
| old main (128-bit) | 941 | 166 + 26 | 1558 | 292 + 46 |
| old hotwire (128-bit) | 1035 | 442 | 1286 | 401 |
| main | 1230 | 299 + 58 | 1887 | 324 + 104 |
| hotwire after the merge | 1460 | 736 (row side 559, index side 155) | 2074 | 711 |

The 192-bit product is 6 carry-less multiplications against 3, and the link's row side is mostly scalar products of that field, so it grew more than main's bus.

## Link optimization rounds

Each round against the commit before it. Rows are the mean of two interleaved runs, except where noted.

### Round 1: `5bbbd26e30` → `89a8ac3bad`

The baseline is one run.

| machine | benchmark | 4 threads | 8 threads | RAM (4 threads) |
|---|---|---|---|---|
| Zen 5 | aggregate | 0.802 → 0.799 (−0.4%) | 0.440 → 0.461 (+4.7%) | 3.11 → 2.99 |
| Zen 5 | recursion | 1.539 → 1.459 (−5.2%) | 0.880 → 0.856 (−2.7%) | 4.20 → 3.82 (−9%) |
| Arrow Lake | aggregate | 1.136 → 1.113 (−2.1%) | 0.675 → 0.665 (−1.6%) | 3.07 → 2.99 |
| Arrow Lake | recursion | 2.048 → 1.941 (−5.2%) | 1.250 → 1.183 (−5.4%) | 4.19 → 3.81 (−9%) |

### Round 2: `89a8ac3bad` → `47e285279c`

| machine | benchmark | 4 threads | 8 threads | RAM (4 threads) |
|---|---|---|---|---|
| Zen 5 | aggregate | 0.799 → 0.794 (−0.6%) | 0.461 → 0.457 (−0.9%) | 2.99 → 2.98 |
| Zen 5 | recursion | 1.459 → 1.411 (−3.3%) | 0.856 → 0.833 (−2.7%) | 3.82 → 3.82 |
| Arrow Lake | aggregate | 1.113 → 1.086 (−2.4%) | 0.665 → 0.655 (−1.4%) | 2.99 → 2.98 |
| Arrow Lake | recursion | 1.941 → 1.898 (−2.2%) | 1.183 → 1.164 (−1.6%) | 3.81 → 3.81 |

### Round 3: `47e285279c` → `16c29c7607`

The Zen 5 machines were shared with other jobs. Their rows are the one run of each pair with low variance; they agree across the two machines.

| machine | benchmark | 4 threads | 8 threads | RAM (4 threads) |
|---|---|---|---|---|
| Zen 5 (first) | aggregate | 0.785 → 0.747 (−4.8%) | 0.447 → 0.434 (−2.9%) | 2.97 → 3.02 |
| Zen 5 (first) | recursion | 1.408 → 1.286 (−8.7%) | 0.836 → 0.751 (−10.2%) | 3.85 → 3.87 |
| Zen 5 (second) | aggregate | 0.792 → 0.759 (−4.2%) | 0.459 → 0.459 (0%) | 2.97 → 3.03 |
| Zen 5 (second) | recursion | 1.417 → 1.300 (−8.3%) | 0.840 → 0.788 (−6.2%) | 3.85 → 3.87 |
| Arrow Lake | aggregate | 1.082 → 1.061 (−2.0%) | 0.656 → 0.640 (−2.5%) | 2.98 → 3.02 |
| Arrow Lake | recursion | 1.899 → 1.807 (−4.8%) | 1.168 → 1.106 (−5.3%) | 3.82 → 3.89 |

The peak RAM rise is allocator placement: the link holds less memory at its end, but the buffer allocated after it no longer reuses one large freed region.

Link spans before round 3, Zen 5, recursion, 4 threads, ms: link 611, index side 113 (scatter 50, tables 18, rounds 42), row side 476 (rounds 442, of which the sums of rounds 0 to 2 are 102, 107 and 71). After round 3, per the A/B runs on each part: index side about 80, round 0's sum about 70, the row setup 20 → 4 and `Ends` 15 → 5.

## Hotwire now against main

`c2ca69cbae` → `16c29c7607`. The main runs come from the merge benchmark above, a different session.

| machine | benchmark | 4 threads | 8 threads | RAM (4 threads) |
|---|---|---|---|---|
| Zen 5 | aggregate | 0.826 → 0.747 (−9.6%) | 0.444 → 0.434 (−2.3%) | 4.11 → 3.02 (−27%) |
| Zen 5 | recursion | 1.191 → 1.286 (+8.0%) | 0.691 → 0.751 (+8.7%) | 7.00 → 3.87 (−45%) |
| Arrow Lake | aggregate | 1.382 → 1.061 (−23.2%) | 0.818 → 0.640 (−21.8%) | 4.11 → 3.02 (−27%) |
| Arrow Lake | recursion | 1.858 → 1.807 (−2.7%) | 1.178 → 1.106 (−6.1%) | 7.02 → 3.89 (−45%) |
