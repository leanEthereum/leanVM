# A simulator for the position sumchecks

**Partial theorem on paper.** On the independent tape take `2^22` calls with any 4096 or fewer fixed calls and all others independent uniform. The marginal consisting of the tape, all twelve position sumchecks and their terminal triples is within `2^-133` of an efficient public simulation. This includes the full messages of the eleven position rounds in each layer. It is a separate marginal from [the product calculation](products.md). The two results cannot be combined by adding the two error bounds.

In fact we compare the twelve **entire arrays** entering the position sumchecks, 1600 extension elements each, with independent uniform arrays. This lets the simulator compute the actual position polynomials, including their terminal consistency relations. It needs no estimate for the distribution of any particular polynomial in those arrays.

## The arrays

For a label `t`, let `U_t(X),V_t(X)` be the two binary arrays of length 1600 entering the pack computation in a call at `X`. Each is individually uniform for a uniform input, by bijectivity. Allow arbitrary dependence across the 24 arrays. Let `u_t` be this layer's segment challenge and put

`W_t(X) = (1+u_t) U_t(X) + u_t V_t(X)`.

The array at the end of the normalized sumcheck is the sum of `W_t(X)` over calls with weights `μ_(t,i) e(pack_t,P)`. The low four bits give `i`. The remaining 18 bits give the pack `P`. The other three shifted arrays used in `prove_positions` in `crates/stable_prover/keccak_gkr/src/layer.rs` are obtained by public indexing and zero filling. The weights have the form in [the public weight estimate](weights.md), with 18 independent coordinates in each of twelve labels and 16 binary independent low weights, as in [the triples argument](triples.md).

## Weight bound

Use the proof of the public weight estimate with `n = 2^22` and the starting parameters in [the product calculation](products.md). There are now sixteen low positions, so an initial size `m` uses `log₂(m/16)` pack bits. The bound on the starting expectation is unchanged, since a nonempty sum in any low list is nonzero. After deleting any 4096 positions, the weight for a coefficient vector with `s` nonzero labels is at least `144000s`. For example, for `s=12` the bound is `2(512·1709-192·12)-4096 = 1741312`. The probability of failure is below `2^-139`, including the coupling of the nonzero ratios.

## Most functionals, and the cost of the others

For a nonzero functional with vector `l ∈ E^1600` define

`p(l) = Pr[l·(W_t(X)+W_t(X')) = 0]`

on independent copies. Use one label for now and write `u = u_t`. We first bound the worst probability, then show that only few functionals can have large probability.

**Worst probability.** Draw 1792 independent pairs. At `u=0` their differences are independent uniform binary vectors. The chance of rank below 1600 is at most `(2^1600-1) 2^-1792 < 1/q` by a union bound on binary linear functionals. Binary rank of a binary matrix agrees with its extension rank. A full rank minor at zero has degree at most 1600 in `u`. The joint probability over pairs and `u` of failure to span is therefore at most `1601/q`. For each `u` having some `p(l)>63/64`, failure has conditional probability at least `(63/64)^1792`. The exceptional measure in `u` is at most `1601(64/63)^1792/q`.

**Counting.** We need an elementary rank fact for a matrix `M(u) = A + u B` with binary matrices `A,B`. If `A` has rank `r` and `u` has degree `d` over the binary field, then

`rank_E M(u) ≥ r - floor(r/d)`.

Take a nonzero `r` by `r` minor at zero as a polynomial in a formal variable `x`. If its matrix at `u` has rank `r-k`, its determinant vanishes to order at least `k` at `u`. Apply invertible constant row operations over the extension to make the last `k` rows zero there. Each gives a factor `x-u`. Since the original polynomial is binary, its other `d-1` distinct conjugate roots have the same multiplicity. Thus `dk ≤ r`. The probability that a uniform `u` has degree below 64 is at most `2^49/q`, since its degree divides 192, every such divisor below 64 is at most 48 and the sum of `2^i` up to 48 is below `2^49`.

Fix now any `u` of degree at least 64. For `a ≥ 1/5` let `D_a` be the number of nonzero functionals with `p(l)≥a`. Take 1597 independent differences. For each counted functional all lie in its kernel with probability at least `a^1597`. Given that event, their binary parts at zero are independent between pairs, each with point mass at most `2^-1600/a`. The probability these 1597 rows are dependent at zero is at most

`sum_(j=0 to 1596) 2^(j-1600)/a < 1/(8a) ≤ 5/8`.

For any sample independent at zero the rank fact gives rank at least `1597 - 24 = 1573` at `u`. Its annihilator contains at most `q^27` functionals. Count the expected number that vanish on all the samples with independence at zero. This yields

`D_a ≤ (8/3) q^27 a^(-1597)`.

In particular `D_(1/5) < 2^9000` and `D_(19/20) < 2^5400`. The proof did not need any union bound over the `q^1600` possible functionals to establish the worst probability.

## Sum over characters

On good tapes use the distance argument with the **actual** probabilities. A character using functionals `l_t` has squared mean at most

`exp(-288000 sum_(t active) (1-p(l_t)))`.

For a single label split the nonzero choices by their probabilities.

| Range | Upper bound on number | Upper bound per squared factor |
| --- | ---: | ---: |
| `p ≤ 1/5` | `2^307200` | `exp(-230400)` |
| `1/5 < p ≤ 19/20` | `2^9000` | `exp(-14400)` |
| `19/20 < p ≤ 63/64` | `2^5400` | `exp(-4500)` |

The three products sum to less than `2^-1000`. Including the trivial characters and subtracting the all-trivial one costs at most `(1+2^-1000)^12-1` in the squared Fourier sum. The conditional distance is below `2^-490`. Adding the weight loss and the twelve bounds on the segment exceptional events gives the stated distance. Independent fixed data translate the arrays on each tape.

## Scope

The simulator can evaluate every position polynomial and the triple from its array, as the honest prover does. It also knows the value at the challenge of the last normalized sumcheck round, since this is the input claim of the position sumcheck. It does not thereby obtain the honest law of that normalized polynomial, of the pack products given the array or of the other calls' effects elsewhere in a proof.
