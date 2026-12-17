# Average attempts and elapsed time

**Fixed public experiment.** Before running the new sample, fix its size at `2^18 = 262144` lists. Count every list once. Use 57 uniform positions conditional on all being at least `2^17` and their quotients by 16 distinct. Call a list successful if it clears the three tails of [the mixed range](mixed.md) and the 4096-column test has binary rank 3648. The sampler draws fresh positions, dropping just out-of-range or duplicate quotients until enough are present. Each remaining quotient then has equal chance and independent low four bits. No child data, hash calls or proof generation enter this experiment.

Let `h` be the exact success probability. If **all** the lists pass, report a one-sided lower confidence bound `h>0.99966`. Under the model of independent random sampling, the probability of making this report when `h≤0.99966` is at most

`(1−0.00034)^262144 ≤ exp(−0.00034·262144) < 2^-128.`

Indeed `ln 2 < 0.694`, for example by the first five terms through degree four of the exponential series at 0.694. On any failure, do not make the report. The test uses a host random device. Its statistical model and the distinction between confidence and proof matter. The result cannot establish the premise of a deterministic bound by itself.

At this lower bound the [independent calculation](single.py) gives mean fast attempts at most `1.036624/0.99966 < 1.037`. The capped native fast coupling can add its failure allowance times `2^26`. The contribution from the low choice is below `2^-190+2^-1254` when `h≥1/2`, by the [route bound](routes.md#choosing-a-path) and [finite selector](light.md#finite-implementation). These are counts of attempts. Timings include the cost of the selector and weights and are measured separately, on real executions with private retries. A proof that one particular execution is fast would not by itself imply a population mean in seconds.
