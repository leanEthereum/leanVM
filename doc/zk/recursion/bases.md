# A partition of all eligible queries into bases

**Partial result.** Use the conditional distribution and the binary matrix in [the rank question](early.md). Write `N=16646144` for the number of permitted quotients by 16 and `R_j` for the rank on the first `j`. For a quotient `x` let `V_x` be its row space in the 4096 binary coordinates. The draw is uniform without replacement on the quotients. The low four bits have no effect on this matrix.

## A finite check

Use the 520192 groups of 32 queries described in [the split test](splits.md). I paired the groups so that in each pair the 128 products on factors 9 through 15, evaluated at the two groups and concatenated, have binary rank 128. For each of the 32 products on the remaining factors this lets a binary combination of columns prescribe its coefficient in `K` at each group separately. Interpolation in `W_4` within the two groups now gives arbitrary values at all 64 points. So the 4096 binary rows of the pair form a basis.

The [program](prototype/src/splits.rs) with `--query-bases` partitions the integer interval `[4096,524288)` into consecutive sets of 256 group indices. Within each set it looks for a matching across the two halves, allowing an edge if elimination with a 128-bit pivot word gives full rank. On the resulting pairs it checks coverage on both sides and rechecks rank with the [general elimination routine](prototype/src/weights.rs). The h3 run returned 260096 disjoint bases. The matching algorithm is only a way to find a list. The conclusion uses just the checks of coverage and rank. This is a computer calculation with the Rust field and subspace recurrence, without a proof in Lean of its execution.

## Expected rank

Fix any history of `j` draws with row span `U` of dimension `r`. Write `g(x)=dim((U+V_x)/U)`. On each basis the sum of `g(x)` is at least `4096−r`, as the images span the quotient. All sampled points contribute zero. Thus with `m=260096` and `G=R_(j+1)−R_j`,

`E[G | history] ≥ m(4096−r)/(N−j)`.

Using `R_2=128` from [the two-point calculation](splits.md), the expected gap to 4096 after 57 draws is at most

`(4096−128) ∏_(j=2,…,56) (1−m/(N−j))`.

This gives `E[R_57]>2427.206`. Since the rank is at most 3648, for an integer `t≤3648` the probability of rank at least `t` is at least `(E[R_57]−t+1)/(3648−t+1)`. At `t=2400` this is above `0.02258` and at `t=2428` above `0.000168`. At `t=3648` it gives nothing.

## Small ranks

For a second bound use also the [root count](splits.md#a-bound-for-the-full-list), which gives

`E[2^(−G) | history] ≤ (r+21−j+(N−r+2)/2^23)/(N−j)`.

For a threshold `t` start at `j=57` with `u_57(r)=1_(r<t)`. Going backwards, let `w_i=u_(j+1)(r+i)` for `i=0,…,64`. Take any nonnegative `a,b` satisfying

`w_i ≤ w_64 + a(64−i) + b·2^(−i)`

for each `i`. Taking conditional expectations bounds the probability of final rank below `t` at this history by

`w_64 + a(64−m(4096−r)/(N−j)) + b(r+21−j+(N−r+2)/2^23)/(N−j)`.

This inductive bound needs no assumption that the ranks alone form a Markov chain. Take `u_j(r)` to be the minimum of one and several such bounds, each rounded up to a multiple of `2^-224`. Use zero at `r≥t`.

The [integer check](bases.py) tests several slopes `a` and computes `b=max(0,max_(0≤i<64) 2^i(w_i−w_64−a(64−i)))` for each. In the code `mean` and `moment` give the numerators for the two coefficients of `a,b` over the common denominator `(N−j)·2^23`. The update in increasing `r` reads only the preceding row. No optimization claim is needed. The resulting upper bounds on the chance of rank below 949, 1280 and 1536 are respectively `2^-128`, `2^-69` and `2^-40`.

## Remaining gap

A partition guarantees full rank on every subset of a single basis. The probability that 57 draws land in one basis of this partition is only `m·binom(64,57)/binom(N,57)`. The expected gain estimate uses every basis even if the earlier queries came from many of them. It does not give a lower bound on the chance of gaining all 64 bits at each step. A gain of 63 instead of 64 can satisfy both moment bounds already at step two.
