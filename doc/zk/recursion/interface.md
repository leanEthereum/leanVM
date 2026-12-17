# A limit of arguments from the permutation interface

This is a statement about an invented family of permutations and visible **table columns**. It makes no claim about the concrete hash, the validity of a child for a modified proof system, or the statistical distance between two real leanVM proofs. No properties of the round function used in leanVM are needed here.

## Equal weights on the input and the output

The guest uses full state calls. In `crates/verifier/src/layout.rs`, `keccak_columns` has `in_0` through `in_24` and then output words starting with the 25 lanes. The table terminal evaluations use the same point `χ`. For any fixed lane, adding the two evaluations gives

`D = sum_i e(χ,i) (input_i + output_i)`.

Both summands are visible. A verifier can compute this value before considering the reduction by rounds. This is different from two independent tests of marginal randomness.

Let `P` be a permutation of 1600 bits. On a fixed lane suppose `P(x) + x` has lane value zero off a set `A` of fraction `p`. Suppose there is a word `s` in `A` with a nonzero lane difference. Compare a list with one fixed call at `s` against one without it. All other fixed calls have zero lane difference. Append `d` independent uniform dummy calls to each list. Use the same law of public weights independent of the inputs in the two experiments, as on the independent tape. If the coefficient of the marked position never vanishes, their distance is at least

`2 (1-p)^d - 1 ≥ 1 - 2 d p`.

Indeed, with probability `(1-p)^d` no dummy has a nonzero difference. In that event `D` is nonzero for the first list and zero for the second. Test `D ≠ 0`. If a coefficient can vanish, subtract at most its probability of doing so. No event concerning the remaining messages can reduce this distance for the joint view.

A permutation exchanging two points in one lane and fixing everything else has `p = 2^-1599`. Even for an arbitrary distribution of dummy calls fixed independently of the two points there is a pair with hitting probability at most `2d/2^1600`. Average over pairs differing in one specified lane bit. This stronger statement does not apply to a sampler designed for a known permutation, or to a sampler whose calls depend on the hidden input.

## Even a promise of quadratic bijections does not suffice

Here is a separate example with 24 bijections, all of degree at most two over the binary field. Reserve sixteen input bits `a_1,…,a_16` and another seventeen bits `z_0,…,z_16`. Leave the other bits alone. A step keeps the `a` and sends `z` to `(I+N)z`, where `(Nz)_0=0` and `(Nz)_i=a_i z_(i-1)` for `1 ≤ i ≤ 16`. For every fixed `a` this is unit triangular, so a bijection. Repeat this step sixteen times, then apply the identity eight times. Repeated squaring in characteristic two gives `(I+N)^16=I+N^16`. The only change in the final vector is

`z_16 ← z_16 + z_0 a_1 … a_16`.

Place `z_16` in the lane tested above. Thus `p = 2^-17`. For `d ≤ 4096` the distance bound is at least `15/16`. Each state at each time on a uniform dummy input is exactly uniform.

This rules out a lemma that takes only a common batch interface, bijectivity, quadratics per step and marginal uniformity as premises and bounds the distance for **arbitrary fixed lists** padded by independent uniform calls. It does not rule out using some further structure of the protocol, a different sampling rule, a restriction to the reachable sets of lists, or a guest which keeps private inputs out of this table. It does not establish that a verifier change is necessary.

## A small number of slots

There is a second constraint using only input columns. Let there be `d ≤ 2` dummy positions and one differing fixed position, all distinct. Their equality weights are independent over `K` except with probability at most `(d+1)h/|K|` for an independent random point of length `h`. To see this, take the first `d+1` embeddings of `E` over `K` and the corresponding square matrix of the weights. In the split coordinates of [the public tests](tests.md), specialize each embedding of the point to the Boolean index of its respective position. The matrix becomes the identity. The determinant has degree at most `(d+1)h` in independent base coordinates. The usual polynomial zero bound gives the estimate. Conditioning on a public event of probability `p₀` multiplies the failure bound by at most `1/p₀`.

On success, any nonzero difference of the input lane at that one fixed position shifts the evaluation to a disjoint coset of the `K`-span of the dummy weights. The two joint laws including the point then have distance at least the success probability. This statement applies regardless of the distribution of the dummy inputs. It needs the specified fixed difference. It does not imply that two accepted children differ at just one call.
