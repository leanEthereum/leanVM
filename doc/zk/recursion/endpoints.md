# Normalized sumchecks over packs and segments

**Reconstruction.** Use the convention of `sumcheck_round_poly` in `crates/verifier/src/transcript.rs` with `count=3` and a known equality. This is the call from `verify_layer` in `crates/verifier/src/keccak.rs` after evaluating the product polynomial. This page concerns the pack and segment coordinates. The last two endpoints of the memory opening have a [separate test](opening-endpoints.md).

## What determines the bytes

For one round let `r` be the old coordinate, `t` the new challenge and `h(X)=c₀+c₁X+c₂X²` the cofactor with the equality on this bit removed. Its endpoints are `a=h(0), b=h(1)`. The incoming claim is `v=(1+r)a+r b`. The wire contains `c₁,c₂` in that order. The verifier reconstructs `c₀=v+r(c₁+c₂)` and takes `h(t)` as its next claim. In particular the old equality on this variable is absent from that next claim.

Suppose the value `w=h(t)` is known. For `t∉{0,1}` the three values determine the cofactor by

`c₀=a,   c₂=(w+(1+t)a+t b)/(t(1+t)),   c₁=a+b+c₂`.

For each pack bit except the first, and for the segment bit, keep the two endpoints. They give the preceding evaluation by the incoming-claim formula for that bit, using its own old coordinate. The last evaluation comes from the initial position sum on the folded array, or from the first position polynomial by its ordinary Boolean sum. In the [compressed comparison](compressed-batch.md) the first position polynomials are themselves recovered backwards from their shifted coefficients, before applying this rule. No product of old equality factors has to be restored. At the first bit `v` is the product polynomial evaluated at the packing point `s`. Keep just `a` and set `b=(v+(1+r)a)/r`. This uses `r≠0`. All the exceptional coordinates here are among the tests excluding zero and one. With independent draws the direct union charge for this reconstruction on eighteen pack bits and a segment bit in twelve layers is at most `12(2·19+1)/|E|`.

For the honest prover these operations follow by substituting the actual cofactors. Conversely, for fixed tape and first claim the endpoints, next values and coefficients satisfying these equations are compatible with all these normalized verifier steps. This is an identity of coordinates. Its use for sampling needs a separate comparison of their joint law.

## The first endpoint

Use the [product notation](joint.md#a-public-simulation). Write `G_p` for the product polynomial of pack `p`, including the old segment and position weights, and `A_p` for its old pack weight. The first endpoint `a` is the sum of `G_p(s)` on even packs with the bit-zero weight removed. The other endpoint uses odd packs. In a linear test over `E` of the residual extend its functional `L` by zero on the squares of the embedding polynomials `d_i`. Put `C_(i,j)=L(d_i d_j)` for `i≠j`. A scalar test on `a` adds, after factoring out the full old pack weight, a term `γ d_i(s)d_j(s)` on even packs, with `γ` equal to its coefficient divided by `1+r`. It adds nothing on odd packs. Terms depending on a single slot vanish in the mixed difference across two distinct slots. This gives the two graphs used in [the product rank count](product-rank.md). Together they determine the functional and the scalar since the cross products span the residual space and every `d_i(s)` is nonzero on the good event. When `γ≠0` the two arrays differ on every edge.

## Including this split in the marginal comparison

In the experiment of [the joint calculation](joint.md), add one independent uniform even endpoint per layer to the simulated variables and compute the odd endpoints as above. Here is the change to its Fourier bound. On the second half of packs use two separate cuts, one per parity. Each parity has `P=2^16` packs before deleting at most 256 fixed packs. Use the sixteen common free ratios, factoring out the two nonzero fixed bit weights. The parity calculation in [joint.py](joint.py) checks the lower weights

`(5300,10600,15900,17800,20200,20200,20200,20200,22200,22400,22400,22400)`

at support sizes one through twelve. It uses the same starting estimates and charge as the [full half](joint.md#two-halves-of-packs). Take the union of the two weight tests, on the full half and on one common set of sixteen ratios. No independence of those tests is needed. The four-corner bound for any cut hitting `k` labels on a parity uses the same nonzero two-slot scalar cancellation as [the earlier test](joint.md#a-label-hit-by-the-cut). It costs at most `(1−2(14/15)PW_k/P)^(P/2) ≤ 2^(−3900k)` for the squared mean, uniformly in the accompanying linear character. Here `PW_k` is the displayed weight.

For a graph put `h=16` minus its number of connected components including isolated vertices. A random cut misses the graph with probability `2^(−h)`. If either graph has `h≤4`, there are at most `2·2^120 |E|^11=2^2233` choices for the test at this label. Choose the parity, at most ten edges and their values, and the extra scalar. These determine both graphs. For a nonzero test two nonempty graphs give at least one hit in expectation. If one is empty the other is complete and gives `1−2^-15` hits in expectation. When both have `h≥5` use at most `|E|^32=2^6144` choices and at least `31/16` hits in expectation. Choose cuts attaining at least the combined expected count. The two parity bounds multiply by independence across packs. In both cases the savings exceed 1400 bits per active label after counting its choices.

The orthogonality step on the first half in [the joint proof](joint.md#combining-without-paying-for-every-linear-character) applies with the extra endpoint in the phase. The bound from nonzero graph tests is at most `(1+2^-680)3^12·2^-1400`, in addition to the linear bound and the exceptional tapes described above. This proves only a marginal statement about this added split. Later pack endpoints involve products joining distinct packs. Their joint treatment uses [the batch calculation](batch.md).
