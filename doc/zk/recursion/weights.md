# Public multilinear weights across many tables

This page gives an estimate for a family of public linear measurements. No guest operation or simulator chooses a challenge. All the probabilities about challenges here use independent native draws. Conditioning on an event of probability `p` costs a factor at most `1/p` for a bound on failure. For statistical distance the same statement applies when the two experiments have the same law of the tape and the conditioning event is a function of it.

## A distance bound for a binary code

Write `q = |E| = 2^192` and `tr` for absolute trace. Let `t` range over at most twelve labels. For each label fix sixteen elements `μ_(t,i)` of `E` independent over the binary field, separately for each label. Draw ten independent uniform nonzero elements `r_(t,1), …, r_(t,10)` for each label, independently across labels. A position consists of an index `i < 16` and a subset `P` of the ten coordinates. There are `n = 16384` positions. Define

`A_t(i,P) = μ_(t,i) prod_(j in P) r_(t,j)`.

**Claim.** Except with probability below `2^-139`, for every `a` in `E^12` supported on `s > 0` labels, at least `320s` positions satisfy

`tr(sum_t a_t A_t(i,P)) = 1`.

With fewer labels use the actual number in place of twelve. Scaling each row by any nonzero field element has no effect, even if the scale depends on the draws. The lower bound concerns the number of ones, with no requirement that the number of zeroes be large.

### Proof

Fix a support of size `s`. Use only its labels, all coefficients nonzero. Write `w_j(a)` for the number of ones with subsets of the first `j` coordinates. Put `F_j = mean_a 2^(-w_j(a))` on that support, **excluding** zero in every coordinate. Conditional on all rows up through `j`, the next weight is

`w_(j+1)(a) = w_j(a) + w_j(a r_(j+1))`,

where the multiplication is componentwise. For each fixed `a` the second coefficient vector is uniform on the same support. Hence

`E[F_(j+1) | rows through j] = F_j²`.

We first bound `E F_j` for a suitable starting `j`, with `m = 16·2^j`. Allow zero in all coefficient coordinates and multiply the upper bound by `(q/(q-1))^s < 2` to account for restricting to the support. For a single bit `b`,

`2^(-b) = 3/4 + (-1)^b/4`.

In the product expansion the average over unrestricted coefficients vanishes for a subset of positions unless the sum of its columns in `E^s` is zero. The empty subset contributes `(3/4)^m`. For any other subset, in **each** label the sum is a nonzero polynomial of degree at most `j`. The monomials are indexed by `P`. The coefficient of a monomial with at least one selected position is a nonempty sum of distinct elements of that label's independent list. The probability all these polynomials vanish is at most `(j/(q-1))^s` by the polynomial zero bound and independence of the labels. All expansion weights are positive and their sum is one. Therefore, for `j ≤ 10`,

`E F_j ≤ 2 ((3/4)^m + (j/(q-1))^s) ≤ 4 · 2^(-min(0.414m,188s))`.

For the last numerical bound one can check `4^500 > 2^207 3^500` and `10·2^188 < q-1`.

Put `b = floor(min(0.414 m,188s)) - 158`. The last estimate gives `E F_j ≤ 2^(-b-156)`. At the starting step mark a failure if `F_j > 2^-b`. At each subsequent step double `b` and use the same rule. To check the loss, suppose the expectation of `F_j` times the indicator of success **before** the current check is at most `2^(-b-156)`. Markov's inequality costs at most `2^-156` for this step. On success through the check, `F_j² ≤ 2^-b F_j`. The conditional expectation identity gives the induction with `2b`. No independence between the exponentially many weights is used.

Use the following starting choices. On final success a single coefficient vector contributes at least `2^(-w_10(a)-192s)` to `F_10`. Thus

`w_10(a) ≥ (16384/m) b - 192s`.

| Support size | Starting positions `m` | Starting `b` | Lower bound for `w_10` |
| --- | ---: | ---: | ---: |
| 1 | 512 | 30 | 768 |
| 2 | 2048 | 218 | 1360 |
| 3 to 9 | 4096 | `188s - 158` | `560s - 632` |
| 10 to 12 | 4096 | 1537 | `6148 - 192s` |

Each entry gives at least `320s`. There are fewer than `2^12` supports and at most six checks per support. Their total loss is below `2^-139`. This proves the claim.

The same calculation works for any number of independent rows, different powers of two, any independent low list, and a factor `z^w` with `0 < z < 1`. The two coefficients in the expansion become `(1+z)/2` and `(1-z)/2`. In applications, a repeated challenge in two labels would invalidate the product probability and the conditional expectation identity. Such labels must be combined first.

## From distance to a joint law

At each position `p` draw an independent copy `X_p` of one random object `X`. For each label use a function `V_t(X)` taking values in `E^d`. The functions may be arbitrarily dependent **within** a position. They can depend on fixed auxiliary parameters. For a linear functional `l_t` on `E^d` define

`p_t(l_t) = Pr[l_t(V_t(X)) = l_t(V_t(X'))]`,

where the primed object is an independent copy. Assume this is at most `p₀` for all labels and nonzero functionals, with no requirement about a joint test on several labels. Take a fixed matrix passing the distance claim and set `Y_t = sum_p A_t(p) V_t(X_p)`.

For one character of `Y` with functionals `l_t` of support size `s`, let `b_p` be the real signed mean at position `p`. To calculate `sum_p b_p²` use **one** pair `X,X'` in the sum. Apply the distance bound to the vector with entries `l_t(V_t(X)+V_t(X'))`. Its expected support size is at least `(1-p₀)s` even with dependence across labels. Therefore

`sum_p (1-b_p²) ≥ 640(1-p₀)s`.

Independence across positions and `x ≤ exp(x-1)` bound the squared joint character mean by `exp(-640(1-p₀)s)`. Summing over supports and using [the character estimate](estimates.md) gives

`4 TV² ≤ (1 + 2^(192d) exp(-640(1-p₀)))^12 - 1`.

For `d=3` and `p₀=1/16` this distance is below `2^-142`. For example `exp(-600)<2^-865` and `(1+x)^12-1 ≤ 13x` for `0 ≤ x ≤ 2^-289`. Adding arbitrary constants to the measurements does not affect the estimate.

This argument is for sums of independent contributions across positions. It does not justify applying the result again after disclosing another function of those same positions.
