# hotwire vs main: proving time

Proving time (s), main → hotwire, after merging main (192-bit field, plain WHIR) into hotwire. Experimental prover, `--repeat 5`, 4 threads pinned to 4 cores, 8 threads pinned to 8.

| benchmark | threads | AMD EPYC 9355P (x86, AVX-512) |
|---|---|---|
| xmss 1300, rate 2 | 4 | 0.836 → 0.841 (+0.6%) |
| xmss 1300, rate 2 | 8 | 0.452 → 0.462 (+2.2%) |
| recursion n=2, 1300 per leaf | 4 | 0.187 → 0.222 (+18.7%) |
| recursion n=2, 1300 per leaf | 8 | 0.124 → 0.147 (+18.5%) |
| sphincs 500, rate 1 | 4 | 1.517 → 1.639 (+8.0%) |
| sphincs 500, rate 1 | 8 | 0.806 → 0.882 (+9.4%) |
| blobs 32, rate 1 | 4 | 0.929 → 0.906 (−2.5%) |
| blobs 32, rate 1 | 8 | 0.535 → 0.525 (−1.9%) |

Cycles, main → hotwire: xmss 935,998 → 942,129, recursion 448,152 → 456,563, sphincs 1,885,622 → 1,888,557, blobs 2,568,538 → 2,568,809. Proof size, main → hotwire: xmss 239.1 → 233.8 KiB, recursion 321.6 → 273.8 KiB, sphincs 338.6 → 345.1 KiB, blobs 340.0 → 330.8 KiB.
