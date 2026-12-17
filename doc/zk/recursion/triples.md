# Twelve terminal triples together

**Partial result on paper.** Take a batch containing an aligned subcube of `2^14` independent uniform dummy calls. Their low fourteen index bits vary. All other calls can be fixed arbitrarily. Use the twelve layers in `crates/verifier/src/keccak.rs` and an independent native challenge tape. Then the joint law of the tape and the 36 entries `t[0],t[1],t[2]` of these layers is within `2^-137` of the tape and 36 independent uniform elements of `E`. The statement also holds with an arbitrary number of additional calls of fixed data in the same power of two batch, subject to the verifier limits.

The intermediate states of a single dummy call can have arbitrary dependence. The only requirement on them for this argument is that each array of 1600 bits entering a pack computation, considered separately, be uniform when its input is uniform. This holds for any sequence of bijections to the states being packed. The proof uses no bound on the correlation between any two states. It uses the public measurement formulas from Annex C.

This is a projection of the proof. Other messages are **not** included. In particular a layer's incoming sumcheck data and its triple obey a deterministic check. A result of independence from the whole earlier transcript would be wrong. Also, the subcube in this result does not fit the [4096-call layout](placement.md).

## The measurements from one call

Fix one of the twelve layers. Each call supplies two arrays `U(X),V(X)` of 1600 bits in the two segments. For the local point write `e_z` for the weights of the six low coordinates and `e_l` for the weights of the five high coordinates, taking only lanes `0,…,24`. For `k = 0,1,2` let

`D_k(U) = sum_(l,z) e_l e_z U[along(l,k),z]`.

Here `along(l,k)` shifts the lane by `k` in its group of five. Write `D` for the vector of three entries and `u` for the segment challenge. The contribution of a call with index `(i,P)` is

`μ_i e(pack,P) ((1+u)D(U(X)) + u D(V(X)))`,

up to the common factor from fixed high bits. This is the definition of the three terminal claims in Annex C, using the linearity of the packing map. The segment and pack equality weights here use the new point drawn by **this** layer's sumcheck. They are not the weights used to form the initial 47 coefficients.

The sixteen `μ_i` are independent over the binary field. A binary relation at the packing point would give a binary polynomial of degree at most 23 vanishing there. The point generates `E`, by the trace argument of `layer_point` in the verifier and the specification. The polynomial would therefore vanish identically. The embedding is injective since multiplying it by the embedding of the all-ones vector and projecting recovers the vector embedded. This rules out a nontrivial relation.

Exclude zero and one for the pack coordinates and any fixed high selectors that need them. The low ten pack ratios `r_j = x_j/(1+x_j)` are independent uniform elements of `E*` **other than one**. A uniform element of `E*` differs from this law by `1/(q-1)`. Replacing all 120 costs at most `120/(q-1)` by coupling. The factored equality weights differ from the rows in [the distance lemma](weights.md) only by nonzero scales. The twelve pack points come from separate native challenges.

## A uniform bound over functionals after mixing two segments

Write `W_u(X)=(1+u)D(U(X))+uD(V(X))`. We show that for most local points and segment challenges, **every** nonzero `E`-linear functional `l` on triples has

`Pr[l(W_u(X))=l(W_u(X'))] ≤ 1/16`.

It would be invalid here to prove a bound only for a functional fixed in advance of the tape.

First, the 25 coefficients on lanes in the three forms have rank three except with probability at most `15/q`. At the Boolean lane point selecting lane zero they select three distinct lanes. A corresponding minor has degree at most 15. Second, the slice weights have binary rank at least 32 except with probability at most `(5·2^32+1)/q`. Use the first 32 weights. They have a common sixth factor, nonzero except with probability `1/q`. Each nonempty sum of the remaining weights is a nonzero multilinear polynomial in five variables by evaluation at the vertices. Take a union bound. On these two good events any nonzero functional of `D(U)` has at least 32 independent binary coefficients in one lane. With a uniform array its collision probability is at most `2^-32`, since independent bits with independent coefficients have distinct sums, even given the other bits.

Now draw eight independent pairs `(X_i,X'_i)` of independent dummy calls. Make an eight by three matrix with row `W_u(X_i)+W_u(X'_i)`. At `u=0`, the chance of rank below three is at most `binom(8,2)·2^(-32·6)`. Indeed on failure two rows, possibly augmented from a smaller spanning set, span all rows. Given two rows choose a nonzero functional vanishing on their span. Each remaining row must vanish under it, independently. Whenever there is a nonzero minor at zero, fix one such minor. It has degree at most three in `u` and so vanishes at a fresh independent uniform `u` with probability at most `3/q`. This bounds the probability of rank failure over both the pairs and `u` by `31/q`, with no independence between the two segments of one call.

For a fixed `u` with some collision probability greater than `1/16`, all eight differences fall into the corresponding kernel with probability greater than `2^-32`. Averaging in the opposite order bounds the probability of such a `u` by `31·2^32/q`. This small matrix argument is what allows the functional to depend on the tape.

## Combining the layers

Apply the [distance lemma](weights.md) across labels with `d=3` and `p₀=1/16`. The dummy inputs are independent across calls. The argument allows the functions within a call to be fully dependent. The other calls translate the result by fixed vectors on each tape. For the local and segment tests take the sum of the failure bounds over twelve layers. There are fewer than `2^10` selector or ratio exceptions at costs at most `2/(q-1)` each, including the replacement of the ratio law. Adding these losses to `2^-139` for the distance event and `2^-142` for the character estimate gives a distance below `2^-137`. The exceptional tapes in this proof are charged to the error. No one has to find, test or condition on a collision probability involving the real hash.

The proof remains valid if the other calls are sampled independently of this subcube and of the tape, and their inputs are included in the comparison. It does not say that the same subcube hides other functions of the dummy calls simultaneously.
