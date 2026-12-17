# ALG-2b. Endpoint and product ranks for the common placement

**Status.** Closes hypothesis H-end of [section 21](21-hash-quadratic.md) (its GAP 2) for the single common placement of `prototype/src/plan/joint.rs`, with the table `endpointBounds` of `EndpointBounds.lean` unchanged, and, with [section 36](36-graph-moment.md), proves hypothesis H-prod (its GAP 3): this section proves the cover, the factorization over packs, the sign means and the edge field test, and section 36 the three finite lemmas on graphs, prices and rows. The new derivation is Sections 1 to 6; H-prod is Section 7. Reviewed once; the corrections of that review and the edits that section 36 requires are applied. The checks are in [scripts/endpoint_ranks.py](scripts/endpoint_ranks.py), run on h5. Sections 2 to 6 are complete proofs given the imports listed at the end; the per-side estimates of Section 5 are proved for general parameters and the numbers are those computed by `compressed.py --cut` of the notes, whose functions implement exactly the lemmas stated here (Section 5.8 gives the correspondence).

## 0. What this section proves

**Theorem E (H-end).** Let `good_end(ω)` be the event that the tape passes the public tests of section 20 (W1, S, P when some position is high, G1 to G3), the tests `short_ranks` of `profiles/joint.rs` and the flag `c.ordinary` of `prototype/src/tape.rs` (which contains `position_check` and puts every draw of the tape outside `{0, 1}`, in particular every new pack challenge `ρ^l_k` and every coordinate of `chi`, which holds label 0's old pack point `τ_pack = chi[4..22]`), avoids section 20's set `U`, is nondegenerate (section 21, Definition 3.3), has the readout and last-rectangle minors of section 21, Section 7, nonzero, and avoids the exception `X_end` of Section 6.2. On `good_end`, for every character `t` of `Y_out` with zero label coefficients and every block `k < 18` whose higher blocks vanish,

`endpointRank(k, |supp a_k(t)|) ≤ polarRank(t)` if `k = 17`, and `≤ leftRank(t)` otherwise,

with the table `endpointBounds` of `EndpointBounds.lean` and the block map `a` of Definition 1.2 below. `X_end` is an event over the tape and the analysis pairs of the fresh calls (section 21, 1.3) with `Pr[X_end] < 2^-139.5` (H-end's part `2^-139.57`, H-prod's part the rest); it is not a public test and is charged in distance.

The block 17 bound holds on every tape passing the public tests and avoiding the charged minors of sections 20 and 21; it involves no pair randomness. The blocks 0 to 16 hold outside `X_end`.

**Proposition P (H-prod, with section 36).** On the same good event, `ProductCover` of `Earlier.lean` holds with the codes the label descriptions of section 36, Definition 3.3, decoded by the tape, and the rank of section 36, Definition 5.1 (Proposition 7.1 below), and `GraphEstimate` of `GraphMoment.lean` is proved in section 36, Theorem 5.3, from the sign means of Proposition 7.3. The three finite lemmas it needs (the extremal miss probabilities of graphs, `profiles` and `miss_bound`; the label pricing `LabelPrices` with the hit table; the correspondence of the integer rows `graphRows` with the certificate of `shared.py`), GAP 3a to 3c of an earlier version, are proved there. Everything else in the notes' H-prod argument (the factorization over packs, the sign means, the code weights of the old pack points, the field test on edges, the correction of 576 bits) is proved here.

| hypothesis | state | charge |
| --- | --- | --- |
| H-end, block 17 (right endpoint at `P_17`) | proved, `192(58s−35)` | none new (minors of section 21, X4) |
| H-end, blocks 0 to 16 | proved, table unchanged | `2^-139.57`, in `X_end` |
| H-prod, `ProductCover` and the factorization | proved, codes the descriptions of section 36 | none new (`r^0_1 ≠ 1` is in section 21's `N` and is rejected by `c.ordinary`) |
| H-prod, `GraphEstimate` | proved (section 36, Theorem 5.3) | old weights `2^-144.4`, edge test `2^-151.4`, in `X_end` |

## 1. Conventions and orientation

**1.1 Pack bits.** We use section 20's 0-based pack bits `P_0,…,P_17` of the global pack `P = 2^16 Q + p`, so `P_16 = Q mod 2` and `P_17 = ⌊Q/2⌋`. Section 21's round `k = 1,…,18` folds `P_{k−1}`, and round 19 is the segment. The quarters in physical order are `R_0, R_1, L_0, L_1` (`Q = 0,1,2,3`). The **left** is `L = L_0 ∪ L_1`, that is `P_17 = 1`; the **right** is `P_17 = 0`. This is checked against `joint.rs`: `joint_counts` assigns `Site::Fresh` to every call with `q == 3` and to the calls with `q == 2` at instance in `PROTECTED = [2,3,5,7,8,10,11,13,14]` (`plan.rs`), and the private interval to `q == 1`. Section 33 (1.1) uses the same orientation.

**1.2 Endpoints and blocks.** For a label (layer) `l < 12` and `1 ≤ j ≤ 17` write `a^l_j = h^l_{j+1}(0)` and `b^l_j = h^l_{j+1}(1)`, the endpoints of the pack round that folds `P_j` (section 21, Definition 2.2, item 3). The endpoint `a^l_0` of `P_0` is the first endpoint `a^l_1` of section 21, part of the product part. **Block map** (the `EndpointMap` of `EndpointCount.lean`):

- block `b = 0,…,15`: the 24 coefficients of `(a^l_{b+1}, b^l_{b+1})_l`, the pack bit `P_{b+1}`;
- block 16: the 12 coefficients of `b^l_17 = h^l_18(1)`, whose packs are the **left** half;
- block 17: the 12 coefficients of `a^l_17 = h^l_18(0)`, whose packs are the **right** half.

Section 21 writes "block 16 the twelve left endpoints `a_18`; block 17 the twelve right endpoints `b_18`" and "left ... pack bit 18 equal to zero". With the physical orientation the endpoint of the left half is `b_18`, so the names in section 21 are swapped (edit 1 of Section 9). The Lean statements are indexed by block only, so the instantiation simply takes the map above; no Lean constant changes.

**1.3 Groups.** For `1 ≤ j ≤ 17` and `v ∈ {0,1}`, the **groups** of the endpoint `(j, v)` are the sets of packs with `P_j = v` and fixed `P_{j+1},…,P_17`; a group has `2^j` packs. Its **rectangle** splits it on `P_{j−1}`: rows are the calls of its packs with `P_{j−1} = 0`, columns those with `P_{j−1} = 1`.

**1.4 Switches.** As in section 21, 1.3, a fresh call reads `U_{x_c}` with an analysis pair `(U_0, U_1)` of independent uniform inputs; `Δ_c` is the vector of state differences of the pair at all rounds read by the twelve layers. The order bits of section 30 that exchange two fresh calls are replaced before the call switches (section 30, the order of replacement), so at this step each fresh call reads one input selected by its own switch, and the pairs are independent uniform and independent of the tape. On the left, `L_1` is fresh at every call and `L_0` at the nine instances of `PROTECTED` in every pack (and at all instances of the full-output packs, which we do not use). No private or empty call occurs at these positions.

## 2. Polar forms of the earlier coordinates

Fix the tape. For a label `l` write `μ'^l_i = e_i(s^l)`, `ρ^l` for the 18 new pack challenges, `r^l` for the old point (`r^l_{19} =: u_l` the old segment coordinate) and `w^l` for the position weights. Put `N_l(D, D') = Σ_{m=0,1} eq(u_l, m) B^m_l(D^m, D'^m)` with `B_l(x, y) = Σ_j w^l_j (x_{j⁺¹} y_{j⁺²} + y_{j⁺¹} x_{j⁺²})`, a symmetric `F_2`-bilinear `E`-valued form on the two segments' chi inputs.

**Lemma 2.1 (polar of an endpoint).** For calls `c ≠ c'` with switch coordinates `e_c, e_{c'}`,

`B_{a^l_j}(e_c, e_{c'}) = [P_j(c) = P_j(c') = 0, P_{>j}(c) = P_{>j}(c')] · eq(r^l_{>j}, P_{>j}(c)) · W^l_c W^l_{c'} · N_l(Δ_c, Δ_{c'})`,

with `W^l_c = eq(ρ^l_{<j}, P_{<j}(c)) μ'^l_{i(c)}` and `r^l_{>j}` the old pack coordinates above `j`; the same holds for `b^l_j` with `P_j = 1`. `B(e_c, e_c) = 0`.

*Proof.* `h_{j+1}(v) = Σ_β eq(r_{>j}, β) F(ρ_{<j}, v, β)` with `F(u) = Σ_i w_i[κ(T_i + T_{i⁺²}) + T_{i⁺¹}T_{i⁺²}]` and `T_i(ρ_{<j}, v, β) = Σ_{P_j = v, P_{>j} = β_pack} eq(ρ_{<j}, P_{<j}) Σ_i μ'_i b(i; call, β_seg)` (section 21, Definition 2.2). The linear terms do not contribute to a polar. The product `T_{i⁺¹} T_{i⁺²}` reads two calls of the same group and segment; its polar between `e_c` and `e_{c'}` is the displayed product (section 21, Lemma 4.2). A polar vanishes on the diagonal since a single switch bit enters affinely. ∎

**Lemma 2.2 (coupling).** Let `c, c'` be distinct calls.

1. The product part `(R^l, a^l_0)` has zero polar on `(e_c, e_{c'})` unless `c, c'` are in the same pack.
2. The endpoint `a^l_j` or `b^l_j` has zero polar unless `c, c'` agree on `P_j,…,P_17`.
3. In particular no earlier coordinate couples a right call with a left call (section 33, Lemma 2.2, which also checks it on the stable prover).

*Proof.* `G^l` is a sum over packs of products within the pack, and `a^l_0 = h^l_1(0)` is evaluated at Boolean pack points; Lemma 2.1 for the endpoints. ∎

## 3. Rectangles and the corrections

**Lemma 3.1 (block diagonal).** Let `t` have zero label coefficients and zero coefficients on all endpoints of `P_{j+1},…,P_17` (both halves). Let `𝒢` be a set of groups of endpoints `(j, 0)` and `(j, 1)`. Then on rows `⋃_G rows(G)` and columns `⋃_G cols(G)` the binary matrix `(t(B(e_c, e_{c'})))` is block diagonal with blocks the rectangles, and on the rectangle of `G` it equals `Σ_l Tr(α^G_l eq(r^l_{>j}, β_G) W^l_c W^l_{c'} N_l(Δ_c, Δ_{c'}))` with `α^G_l` the coefficient of `t` on `a^l_j` or `b^l_j` according to the value of `P_j` on `G`.

*Proof.* A row of `G` and a column of `G' ≠ G` differ at some bit `P_i`, `i ≥ j`; only endpoints of bits above `i` could couple them (Lemma 2.2), and these have coefficient zero (for `i = j`, the endpoint of `P_j` itself does not couple different values). Inside `G` a row and a column differ at `P_{j−1}`, so the product part and the endpoints of `P_1,…,P_{j−1}` vanish there; the top part is killed by `t`. ∎

So the rank of the union is the sum of the ranks of the rectangles. These ranks are of the matrix **before** any restriction to `ker m`; the randomness of the different rectangles is independent given the tape when they use distinct calls (Section 5.3).

**Proposition 3.2 (left correction).** Assume the tape passes the tests of section 20 and avoids `U`. Let `S_L` be the span of the switch vectors of a set of left fresh calls, `t` with zero label coefficients, and `M_t` the binary matrix of `t∘B` on rows `S_L` and left columns. Then `leftRank(t) ≥ rank(M_t) − 576`.

*Proof.* By section 20, Lemma 5.1a, `Φ(S_L) ⊆ T`, and by Corollary 5.3 the right switches realize `T_R`, of `E`-codimension 3 in `T`, with a binary right inverse `κ` (Proposition 7.3). So `H = {h ∈ S_L : Φ(h) ∈ T_R}` has binary codimension at most `576` in `S_L`, and `h ↦ h + κ(Φ(h))` maps `H` into `ker m` (Import I1: on dummy and fresh switch vectors `m` is the linear part of `Φ`). For a left column `x`, `t(B(κ(Φ(h)), x)) = 0`, because a right vector and a left vector couple only through the top part (Lemma 2.2), which `t` does not see. Hence the rows of `leftRows(t)` at `h + κ(Φ(h))` are the rows of `M_t` at `h`. Restricting the rows (only the rows) to a subspace of codimension `576` lowers the rank by at most `576`. ∎

The restriction is one-sided: `leftRank` and `polarRank` restrict only their first argument to `ker m` (`LeftRectangle.lean`, `leftRows`), so the loss is the codimension, not twice it. The 576 bits are those of `T/T_R` (the table scalar `F_21` and the two level-17 hybrid relations), independent of `t`.

**Proposition 3.3 (products).** For a character `t` with zero label and endpoint coefficients, `leftRank(t) ≥ Σ_p rank D_p(t) − 576`, the sum over the left packs `p` and `D_p(t)` the matrix of `t∘B` on the fresh calls of `p` (nine instances in `L_0`, sixteen in `L_1`).

*Proof.* Lemma 2.2: with all endpoint coefficients zero only the product part remains, which is block diagonal over packs. Proposition 3.2. ∎

## 4. Block 17: the right endpoint at `P_17`

**Theorem 4.1.** On every tape passing the tests S (on the 61 matched sets of `C_1` in `R_1` and `L_0` and the kernel sets of `C_2` in `R_0`), P when some position is high, W1, avoiding `U`, nondegenerate, and with the last-rectangle minors of section 21, Section 7 nonzero: for every `t` with zero label coefficients and `s` nonzero coefficients on `a^l_17` (block 17),

`polarRank(t) ≥ 192(58s − 35)`.

*Proof.* *Rows.* For each `g ∈ C_1` let `S^R_g ⊂ R_1` (2896 sites, all fifteen labels) and `S^L_g ⊂ L_0` (2320 sites, labels `1,…,12`) be its matched sets, at the same instance `i_g` (section 20, Definition 1.6). By test S there are binary linear right inverses: for `v ∈ E^{12}` a vector `u_L(v)` on `S^L_g` with `Σ_c u_c w_{l+1}(c) = v_l` for `l = 0,…,11`, and for `(v, z) ∈ E^{12} × E^3` a vector `u_R(v, z)` on `S^R_g` with layer weights `v` and weights `z` on the labels `0, 13, 14`. Put `z(v) =` the weights of `u_L(v)` on labels `0, 13, 14` and `u_g(v) = u_R(v, z(v)) + u_L(v)`. Its total weight is zero on every pure label; since all its sites have the instance `i_g`, also on every per-instance family `S_{t,i}`, `SQ_{a,i}` and the bus families (they merge into the pure classes at a fixed instance, section 20, Lemma 3.4), and it is invisible to low positions (Lemma 3.2 there). If some position is high, add the projected correction `κ_P(v)` on the sixteen projected sets of `R_1`: by test P and Proposition 4.1 of section 20 it cancels every high word with **zero** weight on all fifteen pure labels. What remains of `Φ(u_g(v) + κ_P(v))` is in the 34 hybrids and `F_21`: 35 `E`-coordinates. Let `V ⊆ (E^{12})^{C_1}` be the binary subspace on which `Σ_g` of these residuals vanishes; its codimension is at most `35·192`, and for `v ∈ V`, `h(v) = Σ_g (u_g(v_g) + κ_P(v_g)) ∈ ker m` (Import I1).

*Columns.* For `g' ∈ C_2` let `K_{g'} ⊂ R_0` be its kernel set; the columns are all switch vectors `x` on `⋃ K_{g'}` (no kernel condition on columns). Test S gives binary rank at least 2880 of the fifteen label weights on `K_{g'}`, so `ξ_{g'}(x) = (Σ_{c ∈ K_{g'}} x_c w_{l+1}(c))_l` ranges over all of `E^{12}`.

*Entries.* Rows lie in `R_1 ∪ L_0`, columns in `R_0`. A call of `L_0` and a call of `R_0` couple only through the top part (Lemma 2.2). A call of `R_1` and one of `R_0` differ at `P_16`, so among the earlier coordinates only `a^l_17` couples them. With `W^l_c = w_{l+1}(c)/(1 + ρ^l_18)` on the right (Lemma 2.1 with `j = 17`; `ρ^l_18 ≠ 1` on `N`) and every site of a set reading the difference `Δ_g` of its pair,

`t(B(h(v), x)) = Σ_l Tr(α'_l Σ_{g ∈ C_1, g' ∈ C_2} v_{g,l} ξ_{g',l}(x) N_l(Δ_g, Δ_{g'}))`,   `α'_l = α_l (1 + ρ^l_18)^{-2}`,

where `α_l` is the block 17 coefficient. The projected corrections contribute nothing: their weights on the layer labels vanish, so their folded arrays are zero. Labels use disjoint row coordinates `v_{·,l}` and column coordinates `ξ_{·,l}`, so the binary rank on `(E^{12})^{C_1} × columns` is `Σ_{l : α_l ≠ 0} 192 · rank_E(N_l |_{C_1 × C_2})`. The certificate C6 of section 20 and its transfer (section 21, Lemma 7.3 to 7.5 and the paragraph after 7.5: the mixed difference of `G(s)` between the two lists is a nonzero multiple of `N_l(Δ_g, Δ_{g'})`) gives `rank_E ≥ 58` on the good event. Restricting the rows to `V` loses at most `35·192`. ∎

This is the entry `192(58s − 35)` of `endpointBounds 17` (the script checks all twelve). On the low range there is no high position and no projected correction; the rest is unchanged.

## 5. Per-side estimates on the left

### 5.1 Setting

Fix `1 ≤ j ≤ 17`, a value `v`, a quarter set and a slot set: for `j ≤ 15`, either `L_0` with the nine instances of `PROTECTED` (`n = 9`) or `L_1` with all sixteen (`n = 16`); for `j = 16`, `L_0` (`v = 0`) or `L_1` (`v = 1`), both on the nine instances; for `j = 17`, the one left group `L` split on `P_16`, rows `L_0` and columns `L_1`, nine instances. Call this a **configuration**. Its groups `G` number `g = 2^{max(0, 15−j)}`; each side of a rectangle has `N = n · 2^{j−1}` calls, indexed by `(i, π)` with `i` an instance and `π ∈ {0,1}^{j−1}` the bits `P_0,…,P_{j−2}`. All groups of a configuration are complete: no call in them is private, empty or a dummy.

For a coefficient vector `α ∈ E^{12}` with support `S`, `|S| = s ≥ 1`, write `R(α) = Σ_G rank M_G(α)`, the sum of the rectangle ranks of Lemma 3.1. On the rectangle of `G`, after dividing the common nonzero factors, the entry at row `c` and column `c'` is `Tr(Σ_{l∈S} α_l σ^G_l W^l_c W'^l_{c'} N_l(Δ_c, Δ_{c'}))` with `σ^G_l = eq(r^l_{>j}, β_G)`, row weights `W^l_c = (1+ρ^l_{j−1}) eq(ρ^l_{<j−1}, π(c)) μ'^l_{i(c)}` and column weights `W'^l_{c'}` the same with `ρ^l_{j−1}` in place of `1 + ρ^l_{j−1}`.

**Independence of the label variables.** Label `l`'s rectangle uses the variables `t^l` (through `μ'`), `ρ^l_1,…,ρ^l_{j−1}`, `u_l = ρ^{l−1}_{19}` (or the table's segment coordinate for `l = 0`), the variables of `w^l` (`ξ^{l−1}`, `β^{l−1}`, or the seven word coordinates for `l = 0`), and in `σ` the coordinates `ρ^{l−1}_{j+1},…,ρ^{l−1}_{17}` (`τ_pack` for `l = 0`). Two labels share no variable: label `l` uses `ρ^{l−1}` only above `j` and at 19, label `l−1` only below `j`. All are independent uniform coordinates of the tape (Import I2). The new pack challenges `ρ^l_k` are `∉ {0,1}` on section 21's `N`. Label 0's old pack coordinates `τ_pack,k` (`chi[3+k]` of the prototype's tape, `k = 1, …, 18`), which `σ` and the high ratios use for `l = 0`, are not constrained by `N`; they are draws of the tape, so the flag `c.ordinary`, part of `good_end`, puts them outside `{0,1}`. So every pack coordinate used here, new or old, is `∉ {0,1}` on `good_end`, and the ratios `ρ/(1+ρ)` of all of them, `τ_pack` included, are coupled to independent uniform elements of `E∖{0}` at cost `2/q` per coordinate (Section 6.2).

### 5.2 From inverse rank moments to ranks

**Lemma 5.1 (sign mean).** For a binary matrix `M`, `2^{−rank M} = E_{a,b} (−1)^{aᵀ M b}` with `a, b` uniform. ∎

**Lemma 5.2 (Markov and union).** Fix a configuration, a support `S` and the tape. If `Σ_{α : supp α = S} E_pairs[2^{−R(α)}] ≤ 2^{−Σ}`, then `Pr_pairs[∃ α, supp α = S, R(α) < Σ − 160] ≤ 2^{−160}`. If `E_pairs[2^{−R(α)}] ≤ 2^{−Σ'}` for every such `α`, the hypothesis holds with `Σ = Σ' − 192 s`.

*Proof.* `Pr[R(α) < r] ≤ 2^r E[2^{−R(α)}]`; sum over the fewer than `2^{192 s}` vectors. ∎

**Lemma 5.3 (factorization).** Given the tape, the rectangles of a configuration use disjoint calls with independent pairs, so `E_pairs[2^{−R(α)} | tape] = Π_G E[2^{−rank M_G(α)} | tape]`. Each factor equals `Φ_tape((α_l σ^G_l)_l)` for one function `Φ_tape` on `E^S`, the same for all groups: the law of the rectangle given the scaled coefficients does not depend on `β_G`. ∎

### 5.3 The row deficit

**Lemma 5.4.** Fix the tape and, in one group, the column test vector `b` and the column pairs; put `D_l = Σ_{c'} b_{c'} W'^l_{c'} Δ_{c'}` and `γ_l(Δ) = α_l σ_l N_l(Δ, D_l)`. For an instance-and-bits position `c` define the code word `wt(γ) = #{c : Tr(Σ_{l∈S} γ_l W^l_c) = 1}`. Then

`E_{a, row pairs} (−1)^{aᵀ M b} ≤ exp(−E_Δ wt(γ(Δ)))`,

where `Δ` is one difference of an independent uniform pair. If `wt(γ) ≥ w_h` whenever exactly `h ≥ 1` of the `γ_l` are nonzero, and if `a` labels of `S` satisfy `p_l(D_l) := Pr_Δ[N_l(Δ, D_l) = 0] ≤ y`, then the right side is at most `J_a(y) = (1 − (1−y) W_a / N)^N`, `W_a = min_h ⌊w_h a / min(h, a)⌋`.

*Proof.* `aᵀ M b = Σ_c a_c φ_c(Δ_c)` with `φ_c(Δ) = Σ_l Tr(γ_l(Δ) W^l_c)`, linear in `Δ`. Averaging `a_c` and the pair of call `c`: `(1 + ε_c²)/2` with `ε_c = E_U (−1)^{φ_c(f(U))}`, because `Δ_c = f(U_1) + f(U_0)`. So the mean is `Π_c (1 − d_c)` with `d_c = Pr_Δ[φ_c(Δ) = 1]` (the same identity read backwards with one common `Δ`), and `Σ_c d_c = E_Δ wt(γ(Δ))`. Then `Π(1 − d_c) ≤ (1 − Σ d_c / N)^N ≤ exp(−Σ d_c)`. For the second bound let `h'` be the number of the `a` selected labels with `γ_l ≠ 0`; `E h' ≥ a(1−y)` since `γ_l = 0` exactly when `N_l(Δ, D_l) = 0` (`α_l σ_l ≠ 0`). With `h ≥ h'` the number of all nonzero `γ_l`, `h' ≤ min(h, a)` gives `W_a h'/a ≤ w_h h'/min(h, a) ≤ w_h ≤ wt` when `h ≥ 1`, and `wt ≥ 0 = W_a h'/a` when `h = 0`; so `E_Δ wt ≥ (1−y) W_a`, and `(1 − x/N)^N` decreases in `x ≤ N`. No monotonicity of `w_h` and no independence between labels is used. ∎

The same lemma holds with the roles of rows and columns exchanged. The code `C_S = {(Tr(Σ_l γ_l W^l_c))_c}` depends only on the tape and is the same on both sides and in every group, up to scaling each label by a nonzero constant.

### 5.4 Code weights

**Lemma 5.5 (weights of the pack codes).** Let `μ_{l,i}` (`i` in a slot set of size `n`) be binary independent for each label, and `r_{l,1},…,r_{l,J}` independent uniform on `E∖{0}`, independent across labels. Positions are `(i, P)`, `P ⊆ {1,…,J}`, and `A_l(i, P) = μ_{l,i} Π_{k∈P} r_{l,k}`. Fix a support `T` of size `h`, a start `J_0 ≤ J`, a list of `m = n·2^{J_0}` low positions and `z ∈ (0,1)`. Then with probability at least `1 − 4·2^{−c}` every `γ` with support exactly `T` has weight at least

`(2^{J−J_0} (min(m log₂(2/(1+z)), (192 − ⌈log₂(J_0+1)⌉) h) − c) − 192 h) / log₂(1/z)`.

*Proof.* Let `w_k(γ)` count ones among positions with `P ⊆ {1,…,k}` and `F_k = mean_{γ ∈ (E∖0)^T} z^{w_k(γ)}`. Since `w_{k+1}(γ) = w_k(γ) + w_k(γ ∘ r_{k+1})` and `γ ∘ r_{k+1}` is uniform on `(E∖0)^T` for fixed `γ`, `E[F_{k+1} | past] = F_k²`. Start: allowing zero coordinates costs a factor `(q/(q−1))^h < 2`; expanding `z^{bit} = (1+z)/2 + (−1)^{bit}(1−z)/2` over the `m` positions, the mean over `γ ∈ E^T` keeps a subset of positions only if, in every label, the sum of its entries vanishes; this is a nonzero polynomial of degree at most `J_0` in that label's ratios (the coefficient of a monomial is a nonempty sum of independent `μ_{l,i}`), which vanishes with probability at most `J_0/(q−1)`, independently across labels. So `E F_{J_0} ≤ 2(((1+z)/2)^m + (J_0/(q−1))^h) ≤ 4·2^{−μ}` with `μ` the minimum in the statement. Put `a_{J_0} = 2^{−(μ − c)}`, `a_{k+1} = a_k²` and `Z_k = F_k / a_k`, so `E Z_{J_0} ≤ 4·2^{−c}`; stopped at its first excess over one, `Z` is a supermartingale (`Z_k ≤ 1` gives `E[Z_{k+1}|past] = Z_k² ≤ Z_k`), so `Pr[∃k : F_k > a_k] ≤ 4·2^{−c}` (one charge per sequence, `fresh.md`, checked). On success `z^{w_J(γ)} ≤ (q−1)^h F_J ≤ 2^{192h} a_J`. ∎

This is `distance(J, h, c, n)` of `quadratic.py` (maximized over the start and over `z = i/512` before any draw). In the pack codes `J = j − 1`, `μ_{l,i} = e_i(s^l)` are binary independent for every `s^l` (section 21, Lemma 4.5: a nonempty sum `Σ_{i∈I} e_i` is a nonzero binary polynomial of degree below 192), and `r_{l,k} = ρ^l_k/(1+ρ^l_k)`. For `h = 1`, `groups.py` also uses a prefix of `b ≤ 4` ratios whose `n·2^b` products are tested independent (the tests `independent(... 144 ...)` and `independent(... 128 ...)` of `short_ranks`), and `r ≤ 3` disjoint extensions; a good extension gives the full weight by nonzero rescaling for each value of the other bits, and the extensions use disjoint ratios, so all fail with probability at most `(4·2^{−⌈153/r⌉−2})^r ≤ 2^{−153}`.

### 5.5 The column tail

The difficulty of the column side is the old segment coordinate `u_l`: only the segment-0 component of a difference is uniform, so `p_l(D)` cannot be bounded pointwise in `u_l` without information on the correlation of two rounds. The lemmas below handle `u_l` by specialization to `0`, polynomial minors and one exceptional set of segment draws per label.

**Lemma 5.6 (short lists).** Fix a label, `8 ≤ h ≤ 20`, `x` with `x^h ≥ 2^{−15}`, and put `y = x`, `L = 16`, `D_0 = 192(h−7) − 16`. Outside a set of `u_l` of probability `(h−7) 2^{33}/(q−2)` (and given that all `w^l_j ≠ 0`), for every random array `D` of the column side and every `b ≥ 1` labels `T` treated together,

`Pr_D[∀ l ∈ T : p_l(D_l) > y] ≤ 2^{bL} Σ_{t=0}^{b} binom(b,t) 2^{−t D_0} J_{b−t}(y)`.

*Proof.* (i) *Lists.* Let `X_1..X_h`, `Y_1..Y_h` be independent differences and `M_u = (N_u(X_i, Y_k))`. At `u = 0`, `N_0(X, Y) = B(X^0, Y^0)` with `X^0, Y^0` independent uniform on `F_2^{1600}`. `B` has `E`-rank at least 1280 when all weights are nonzero (on each five-cycle the four-vertex path minor is `(w_a w_c)²`). An `E`-linear map of rank `ρ` sends a uniform binary vector to a fixed point with probability at most `2^{−ρ}` (fix all but `ρ` pivot bits). So the rows are `E`-independent except with probability `2^{h−1280}`, and then each column fails to enlarge the column space of current dimension `r` with probability at most `2^{−(h−r)}`; summing over the positions of the first eight failures gives `Pr[rank M_0 < h−7] ≤ 2^{−64} Π_{i≥1}(1−2^{−i})^{−1} < 4·2^{−64}`. A nonzero `(h−7)`-minor at `u = 0` is a polynomial of degree at most `h−7` in `u`; by Markov over `u`, outside probability `(h−7)2^{33}/(q−2)` the fraction of samples losing rank at `u` is at most `2^{−33}`. So `ε := Pr[rank M_u < h−7] < 2^{−32}`.

(ii) *One label.* Call a list `Y` good if `Pr_X[rank < h−7] ≤ x^h/2`; `Pr[Y bad] ≤ 2ε/x^h ≤ y^h/2`. If `p(D) > y` then `Pr_Y[Y good, ∀k N_u(Y_k, D) = 0] ≥ y^h/2`. For a fixed good `Y`, `Pr_D[∀k N_u(Y_k, D) = 0] = E_{z ∈ E^h} E_D (−1)^{Tr N_u(Σ_k z_k Y_k, D)}`. When `p(Σ z_k Y_k) ≤ x` the inner mean is a character mean of the column side, bounded by Lemma 5.4. If `p(Σ z_k Y_k) > x`, then `Pr_X[zᵀ M = 0, rank M ≥ h−7] > x^h/2`; since a matrix of rank at least `h−7` kills at most `q^7` vectors `z`, the bad `z` have density below `2 x^{−h} q^{7−h} ≤ 2^{−D_0}`.

(iii) *Several labels.* Use independent lists for the labels of `T` and independent `z^l`: multiply the indicators `1[p_l > y] ≤ (2/y^h) Pr_{Y^l}[…]`, so a factor `(2/y^h)^b ≤ 2^{bL}`; the joint character mean over the column side is `J_{b−|B|}(y)` when the labels in `B ⊆ T` are the bad ones, and `Pr[B ⊆ bad] ≤ 2^{−D_0|B|}` by independence of the `z^l`. ∎

**Lemma 5.7 (weighted cover).** Fix a label, odd `d ∈ [9,31]` and odd `p ∈ [3,23]`, `y = p/100 + 1/32`, and let `λ` be the least integer with `(p/100)^λ 2^{λ(d+1)} > 2^{1606}`, `a = ⌊log₂(64 (100/p)^λ)⌋`, `R = 1280 − 2a`, `L = 9 + d(192−d)`, `D_0 = (192 − 2d)R − L`. Outside a set of `u_l` of probability `2^{14}·1280/(q−2)`, the bound of Lemma 5.6 holds with these `y, L, D_0` (when `D_0 > 0`).

*Proof.* Let `μ` be the law of a difference on `F_2^{3200}`. *Cover.* While the remaining mass exceeds `1/64`, descend from the whole space: replace the current subspace `H` by a subspace of codimension at least `d+1` in `H` holding at least a fraction `p/100` of the remaining mass in `H`, while one exists; remove the remaining mass in the final `H` as one piece. A subspace `H` has `μ(H) ≤ 2^{dim π_0(H) − 1600}` (`π_0` the segment-0 projection, uniform), so fewer than `λ` restrictions occur, every piece has mass above `2^{−a}`, and `dim π_0(H) ≥ 1600 − a`. *Small images.* If `p(v) = μ(ker v) > y` for a functional `v`, then the pieces with `dim_{F_2} v(H) ≤ d` have mass above `1/64` (a piece with larger image puts less than a fraction `p/100` of its mass in `ker v`). *Pairs.* At `u = 0`, `N` restricted to two carrying spaces has `E`-rank at least `R`; the minors have degree at most `R` in `u`, and by Markov the pairs losing rank at `u` have weighted mass at most `2^{−14}` outside the stated set of `u`; then the pieces with more than `1/128` bad partner mass have mass at most `1/128`. *Counting.* `Pr_A[p(M(A,·)) > y] ≤ 128 max_H Σ_B Pr_A[M(A,H) ⊆ B]` over the at most `4·2^{d(192−d)}` binary subspaces `B` of dimension `d`. By orthogonality `Pr_A[M(A, H) ⊆ B]` is the mean over `z_k` uniform in `B^⊥` of the character mean of `A` at `M(·, Σ z_k y_k)` (`y_k` a basis of `H`). Good `z` give `J`; for a bad `z` some good partner `H'` and some `B'` satisfy `M(H', Σ z_k y_k) ⊆ B'`; fixing all but `R` pivot coordinates, the map from the pivot `z_k` to `R` outputs is injective, so this has probability at most `2^{dR}/2^{(192−d)R}`. Several labels as in Lemma 5.6 (iii). ∎

Both lemmas are the parameter list `parameters()` of `groups.py` (short lists: `L = 16`, `D_0 = 192(h−7)−16`, `y = x`; covers: `y = (40p+125)/4000`).

### 5.6 Small groups

**Lemma 5.8.** Fix a configuration with `j ≤ 11`, a support `S`, and a start `0 ≤ k ≤ 15 − j` chosen before the draws. Put `d = min(184 s, ⌊(n − 1.1) 2^{j−1+k}⌋ − 4)` and `b_0 = d − 2 − c`. Then except with probability `2^{−c}` (over the tape and pairs) every `α` with support `S` has `R(α) ≥ 2^{−k} g b_0 − 1 − 192 s − 160`, outside a further `2^{−160}`.

*Proof.* Group the `g` groups in blocks of `2^k` differing in `P_{j+1},…,P_{j+k}`. *Start.* The mean over `α ∈ E^S` of the product over one block of the factors of Lemma 5.3 is `Pr[∀ l ∈ S : Σ_G σ^G_l N_l(A^G_l, D^G_l) = 0]` (orthogonality), and `(q/(q−1))^s < 2` passes to `(E∖0)^S`. For fixed test vectors and pairs, the label-`l` expression is a polynomial of degree below 255 in label `l`'s variables (two embeddings 92 after the quadratic `layer_point`, `2(j−1)`, `u_l` one, `w^l` 13, `k` high ratios), and these sets of variables are disjoint across labels (5.1). *Identity.* Specialize `u_l = 0` and the low and high ratios to a vertex (one matched pair of packs, one row pack and one column pack). Keep the weights `w^l` formal: they stay polynomials in their tape coordinates (`ξ^{l−1}, β^{l−1}`, or the seven word coordinates for `l = 0`), as the degree 13 above counts them. Let `A`, `B'` be the instances with test bit one in the two packs. If both are nonempty, pick `i ∈ A`, `i' ∈ B'` and a degree `δ` with `[X^δ] e_i e_{i'} = 1`, and `K_{ιι'} = [X^δ] e_ι e_{ι'}`. The coefficient of `X^δ` is `Σ_{pos} w_{pos} c_{pos}` with `c_{pos} = Σ_{ι∈A, ι'∈B'} K_{ιι'} (Δ_{ι,pos⁺¹} Δ'_{ι',pos⁺²} + Δ'_{ι',pos⁺¹} Δ_{ι,pos⁺²}) ∈ F_2`, where at `u_l = 0` the `Δ` are the segment-0 differences, independent uniform bits. The 1600 weight polynomials are linearly independent over `F_2` (layer 0: each lane is a full output word with weights `x^z` under its own word monomial; later layers: `L^T` is invertible), so the coefficient is a nonzero polynomial as soon as one `c_pos` is one. Each `c_pos` is a nonzero bilinear form in the bits of the two packs (its monomial `Δ_{i,pos⁺¹} Δ'_{i',pos⁺²}` has coefficient `K_{ii'} = 1`), zero with probability at most `3/4`. In each of the 320 five-cycles the positions `x` and `x + 2` read the disjoint bit pairs `{x+1, x+2}` and `{x+3, x+4}`, so 640 of the `c_pos` are independent, and all `c_pos` vanish with probability at most `(3/4)^{640} < 2^{−265}`. (Fixing `w^l` at one point instead would leave the single bilinear form `Σ_pos w_pos c_pos`, which can vanish with probability up to `3/4`; the independent tests need the weights formal.) So a label's polynomial is identically zero with probability at most `(2·2^{−n} + 2^{−265})^{2^{j−1+k}} ≤ 2^{−(n−1.1)2^{j−1+k}}`; otherwise Schwartz-Zippel gives `(255/(q−1))^s ≤ 2^{−184 s}`. So the start mean is at most `2^{2−d}`. *Recurrence.* With the remaining high ratios `r'_{l,i}` (old coordinates, independent of everything in `Φ_tape`), the block products for the bit `i` multiply as `Ψ(α) Ψ(α ∘ r'_i)`, so the mean over `α` squares in conditional expectation (as in Lemma 5.5), and the stopped estimate costs `2^{−c}` once. On success the sum over `α` of `E[2^{−R(α)}|tape]` is at most `2^{192 s − 2^{−k} g b_0 + 1}`; Lemma 5.2. ∎

This is the inner loop of `pack_part` in `compressed.py` (`d = min(184*s, (10*n - 11) * 2**(k-1+j) // 10 - 4)`, starting charge 160, and 150 or 147 for one label). The modification `(F + 2^{−d})/(1 + 2^{−d})` of the notes serves only to omit incomplete groups; on the left all groups are complete, so it is unnecessary and its cost (at most one bit) is kept by the script.

### 5.7 The per-side saving

**Theorem 5.9.** For every configuration of 5.1 with `(n, j)` among the keys `short` or `covers` of `compressed.py`, and every support size `s`, outside the exceptions of Lemmas 5.5 to 5.7,

`E_pairs[2^{−R(α)} | tape] ≤ 2^{−g·Σ_{n,j}(s)}` for every `α` with `|supp α| = s`,

where `Σ_{n,j}(s)` is `savings(n, j)[s]/g` of `groups.py`: the best over the parameters of Lemmas 5.6 and 5.7 and `1 ≤ b ≤ s` of `min(−log₂ J_{s−b+1}(y), min_t(−log₂ J_{b−t}(y) + t D_0) − bL) − b − ⌈log₂ binom(s,b)⌉ − 2`, with `J` computed on the code weights of Lemma 5.5 (`weights(n, j−1)`).

*Proof.* Lemma 5.3 and, per group, Lemma 5.4 conditioned on the column side: either at least `a = s−b+1` labels of `S` have `p_l ≤ y` (bound `J_a(y)`), or some `b`-subset has all `p_l > y` (Lemmas 5.6, 5.7, union over `binom(s,b)` subsets). The sum of the two terms and of the `b+1` terms in `t` is paid by the deduction. ∎

### 5.8 Correspondence with the script

`pack_part(n, j)` of `compressed.py --cut` returns, for each `s`, `max(g·Σ_{n,j}(s), max_k(block bound of Lemma 5.8)) − 192 s − 160` (only the applicable estimates). `pack_bounds(j)` bounds one value of `P_j` and subtracts 576: for `j ≤ 15` it adds the two quarters (`pack_part(9, j)` on `L_0`, `pack_part(16, j)` on `L_1`); for `j = 16` and `j = 17` it sets the second quarter to `[0]*13` and uses `pack_part(9, j)` once, which is one value of `P_16` (the quarter `L_0` or `L_1`, nine instances) for `j = 16` and the single left group for `j = 17`. `paired` adds the two values of `P_j` (blocks 0 to 15), so for `j = 16` the nine-instance bound enters twice through `paired`, not through `pack_bounds`. The script charges the full `576` once per value, hence twice in a paired block where Proposition 3.2 needs it once: this is conservative. `--cut` is the option for the common placement: it sets the slot sets (`slots`, nine and sixteen), the right bound with `last_minor = 58` and `34 + 1` field equations, the correction `restriction = 3·192`, and no deleted call on the left; nothing in it refers to an older placement of the left half, and no fix is needed.

## 6. Proof of Theorem E

### 6.1 Assembly

Let `t` have zero label coefficients, `k < 18` and all blocks above `k` zero.

- `k = 17`: Theorem 4.1.
- `k = 16` (endpoint `b_17`, the left half): one group, rows `L_0`, columns `L_1` (nine instances). Lemma 3.1, Proposition 3.2, Theorem 5.9 or Lemma 5.8 for the configuration `j = 17`: `leftRank(t) ≥ pack_part(9, 17)[s] − 576 = bounds[16][s]`.
- `k ≤ 15` (the endpoint of `P_j`, `j = k+1`): the left groups with `P_j = 0` and with `P_j = 1`, in `L_0` and in `L_1` (for `j = 16`, the value 0 is `L_0` and the value 1 is `L_1`). All their rectangles are blocks of one block-diagonal matrix (Lemma 3.1; both values of `P_j` included, since a row and a column with different `P_j` do not couple at `P_j`), so `leftRank(t) ≥ Σ_{v, quarter} R_v − 576`, which is at least `r[i] + r[i']` for the supports `i, i'` of the two values, with `r = bounds[k]`. The Lean entry is the minimum over `i + i' = n`.

The script checks that the resulting table is `endpointBounds` entry by entry (output: "endpoint table equals EndpointBounds.lean in all 18 blocks"). The higher endpoint coefficients are zero by hypothesis, and the lower endpoint and product coefficients do not enter (Lemma 3.1): the bound is uniform in them, as `EndpointTests` requires. ∎

### 6.2 Exceptions

**Tested on the tape (rejection).** Section 20's tests; `short_ranks`: the slot weights, the 128 old-point products on every window of seven coordinates (H-prod), the 144 products of nine slots and four ratios, and the 128 products of sixteen slots and three ratios (Lemma 5.5, `h = 1`); the flag `c.ordinary` of `tape.rs`, which contains `position_check` (the 128 position weights of H-prod) and the condition that every draw of the tape lies outside `{0, 1}` (`Reader::draw` clears the flag on a draw equal to 0 or 1). These are in the prototype's `check` (`profiles/joint.rs` rejects `!c.ordinary`). The failure probabilities of the tests used here (section 20's, `short_ranks`, `position_check`) are below `2^-40` in total and are part of section 20's and 30's rejection figures; the draw condition fails with probability below `2^-180` (fewer than `2^11` draws at `2/q` each). The other conjuncts of `c.ordinary` (distinct capacities, the bus condition, the out-of-domain filter, the nonce limit) are not used here; naming the whole flag in `good_end` adds no rejection beyond the keep rule, which already requires it, and their probabilities belong to the sections that use them. It is what puts label 0's old pack coordinates `τ_pack = chi[4..22]`, which section 21's `N` does not constrain, outside `{0, 1}` (Section 5.1, Proposition 7.3), and it also rejects `r^0_1 = chi[4] = 1`, the condition section 36 adds to `N`.

**Untested (`X_end`, charged in distance).** Computed by `endpoint_ranks.py`:

| exception | bound |
| --- | --- |
| Markov of Lemma 5.2, 63 configurations, 4095 supports | `2^-142.02` |
| Lemma 5.8, stopped sequences, one label (charges 147, 150) | `2^-140.25` |
| Lemma 5.8, stopped sequences, larger supports | `2^-142.54` |
| Lemma 5.5, fifteen `(n, j)`, all supports | `2^-144.09` |
| Lemma 5.5, one-label extensions | `2^-145.51` |
| Lemma 5.6, segment draws (`h = 8..20`, twelve labels) | `2^-148.91` |
| Lemma 5.7, segment draws (132 parameters, twelve labels) | `2^-157.05` |
| nonzero position weights, ratio coupling | `2^-171.98` |
| H-prod: old pack weights, three cubes | `2^-144.35` |
| H-prod: field test on edges, segment draws (Lemma 7.2) | `2^-151.42` |
| **total** | **`2^-139.52`** |

The inventory `exceptions()` of `endpoint_ranks.py` is a hand transcription of the choices that `compressed.py --cut` makes: the 63 configurations (bits 1 to 15 on both quarters and both values, bit 16 on `L_0` and `L_1`, bit 17 once), the 44 small-group configurations (bits 1 to 11, where `pack_part` tries Lemma 5.8), and the charges 147 (bit 6) and 150 (other bits) for one label and 160 otherwise. It is consistent with `pack_part` but not derived from it by the script. The row "nonzero position weights, ratio coupling" covers the coupling of the ratios of every pack coordinate the left uses, new and old, for all twelve labels, `τ_pack` included: at most `12·18 + 18 = 234` coordinates at `2/q` each, `468/q`, far below the row's `(2^20 + 2^14)/(q−2)`.

The H-end part alone is `2^-139.57`. The total fits the term `rare ≈ 2^-139.02` of section 21, Remark 8.1 (`budget.py --cut` prints `0.708·2^-139` for the same structure; the small difference is its rounding of 68 for 63 Markov configurations and 4096 for 4095 supports). The minors of Theorem 4.1 are already in section 21, X4 (`< 2^-159`).

**Pointwise versus averaged.** The rank bounds of Theorem E hold pointwise on `good_end`, as `EndpointTests` requires; no average is used pointwise. The exceptions are probabilities over the joint law of tape and pairs, before any conditioning on public tests, and they are charged once in distance. The pairs are analysis objects independent of the tape and of the selection (Import I2), so conditioning on the public tests does not bias them.

## 7. H-prod

### 7.1 What `GraphMoment.lean` asks

`graphClasses` needs label prices `c` with `LabelPrices c` (at most `2^{64i+5}` local codes at price index `i`), a rank `r(ω, x)` per code, and, for every code of positive total price `T` and every row `g` of `graphRows` with `g.lo ≤ T ≤ g.hi`, `GraphEstimate(mean_ω 2^{−r(ω,x)}, g)`; `earlierCount_of_tests` also needs `ProductCover` on good tapes.

### 7.2 Proved parts

The codes cannot be the product masks themselves. `LabelPrices c` needs a price `c` fixed on the codes, but the price of a mask is the smaller of its two parity prices, and the graph of the even parity map depends on `r^l_1` and `s^l` (section 36, Lemma 1.1 and Section 3.4). So the codes are descriptions with a price fixed in advance, which the tape decodes into masks; `ProductCover` allows the map from codes to masks to depend on the tape (`emit : Ω → D → Dual 𝔽 Y` in `earlierCount_of_tests`).

**Proposition 7.1 (`ProductCover`).** Let the codes be `x = (x_l)_l ∈ Π_l D_l` with `D_l` the label descriptions of section 36, Definition 3.3 (a parity, an endpoint flag and one of six map families, with price index `c_l(x_l) = ⌈cost/64⌉ ≤ 96`, independent of the tape), `G = graphClasses` with these prices (`LabelPrices` is section 36, Theorem 3.4), `emit_ω(x)` the product mask whose label `l` part is the pair `(λ_l, α_l)` that `x_l` decodes to at the tape of `ω` (section 36, Lemma 1.1), and the rank of section 36, Definition 5.1: `r(ω, x) = Σ_p rank D_p(emit_ω(x))`, the sum over the left packs of Proposition 3.3, if `ω ∈ good` and `x` is valid at the tape of `ω` (section 36, Definition 3.5), and `r(ω, x) = 2^{40}` otherwise. Here `good` is `good_end` of Theorem E, which equals section 21's `good`; both contain `c.ordinary` and `N` with `r^0_1 ≠ 1`, so the intersection with `r^0_1 ≠ 1` in section 36, Theorem G changes nothing. Then `ProductCover G ω emit_ω` holds on every `ω ∈ good`.

*Proof.* Let `ω ∈ good` and `t` a nonzero product-only mask with zero label coefficients; label by label `t` is a pair `(λ_l, α_l)` with `λ_l : W → E` `F_2`-linear and `α_l ∈ E` (section 36, 1.2). *Surjectivity.* On `good`, `r^l_1 ∉ {0, 1}` for every label: for `l ≥ 1`, `r^l_1 = ρ^{l−1}_1` and section 21's `N` gives it; for `l = 0`, `N` contains `r^0_1 ≠ 0` and `r^0_1 ≠ 1` (section 21, Definition 3.3), and `c.ordinary` also rejects both, since `r^0_1 = chi[4]` is a draw. So section 36, Lemma 3.6 gives for each label a description, valid at the tape, of index the label price `⌈π_l(τ)/64⌉`, that decodes to `(λ_l, α_l)`. The code `x` they form satisfies `emit_ω(x) = t`; its total price is positive because some pair is nonzero (section 36, 3.2) and at most `12·96 = 1152`, so `x ∈ priceCodes c j = G.codes j` for `j = total − 1`. *Rank.* `x` is valid and `ω ∈ good`, so `r(ω, x) = Σ_p rank D_p(t) ≤ leftRank(t) + 576` by Proposition 3.3, whose hypotheses (the tests of section 20, `U`) are in `good`. ∎

Three properties of this choice, each needed by section 36, Theorem 5.3 or by `ProductCover`:

1. *The covering code gets the sum.* On `good` the code chosen above is valid, so it is charged `Σ_p rank D_p(emit_ω x) ≤ leftRank(t) + 576`, never `2^{40}`. The value `2^{40}` is used only on codes invalid at the tape and on `ω ∉ good`. Every tape outside the conditions of Proposition 7.3 (the old pack weight bounds, `position_check`, `u_l` outside the set of Lemma 7.2, `τ_pack` outside `{0, 1}`) is outside `good`, since these are in `X_end` or in `c.ordinary`. On a tape inside those conditions, `2^{40}` at `ω ∉ good` only lowers `2^{−r}`: `Σ_p rank D_p ≤ 2^16·9 + 2^16·16 < 2^21`, so `2^{−2^{40}} ≤ 2^{−Σ_p rank D_p}` pointwise, and the bound of Proposition 7.3 on the mean over pairs still applies.
2. *Surjectivity.* At every good tape every product-only mask has a valid description of the price it is charged, the label price at that tape (Lemma 3.6 of section 36, which needs `r^l_1 ∉ {0, 1}` for every label).
3. *No new charge.* `r^0_1 ≠ 1` is `chi[4] ≠ 1`, already enforced by `c.ordinary`, which is part of `good`. Section 21 also lists it in `N`, charged conservatively within `944/q < 2^-182`.

**Lemma 7.2 (field test on edges).** Fix a label, a coloring of the instances of a pack and a nonzero coefficient on at least one contributing edge `(ι, ι')`. On a tape with the 128 position weights of `position_check` independent and `u_l` outside a set of probability `2^{37}/(q−2)`, the field coefficient `Z_l = Σ_{edges} E_{ιι'} N_l(Δ_ι, Δ_{ι'})` vanishes with probability at most `2^{−9}`.

*Proof.* Fix all differences but those at `ι, ι'`; `Z_l` is `E_{ιι'} N(Δ_ι, Δ_{ι'})` plus terms affine in each. If it vanishes with probability `p`, two Cauchy-Schwarz steps on the zero indicator give `p⁴ ≤ Pr[N_u(X, Y) = 0]` with `X, Y` sums of two independent differences. At `u = 0`, `X^0, Y^0` are uniform; averaging a uniform dual element, the 128 selected weights (one per disjoint five-cycle, binary independent) give binary rank at least two on each cycle whose bit is one, so `Pr[B(X^0, Y^0) = 0] ≤ (5/8)^{128} < 2^{−86}`. If `B(X^0, Y^0) ≠ 0`, at most one `u` makes `N_u(X, Y) = 0`; by Markov over `u`, outside probability `2^{37}/(q−2)` this adds at most `2^{−37}`. So `p ≤ (2^{−86} + 2^{−37})^{1/4} < 2^{−9}`. ∎

The notes' `graph-count.md` charges `2^{85}/q` per label for a threshold `2^{-85}`; as a distance charge that is `2^-103`, too large, unless it is a public test. With the threshold `2^{-37}`, which suffices for the `511/512` of `GraphTable.lean`, the charge is `12·2^{37}/q < 2^-151`.

**Proposition 7.3 (sign means).** On a tape with every old pack coordinate `r^l_k`, `k = 1, …, 18`, outside `{0, 1}` and with the old pack weight bounds `w_15`, `w_16` of `shared.py` (`envelope`, Lemma 5.5 applied to the old points with `c = 160` and the one-label extensions, charge `3(4096·2^{−158}+12·2^{−154})`), for a code whose designated labels have hit probabilities `p_t` (ordered by price), and packs of one parity in a cube of `2^n` packs on one slot set:

`mean_p E[2^{−rank D_p}] ≤ 1 − 2(511/512) Σ_t (w_n(t) − w_n(t−1)) p_t / 2^n`,

and the product over those packs is at most the `2^n`-th power of this by AM-GM. *Proof.* Lemma 5.1 per pack with one common coloring and one common set of differences for the sum over packs (the marginal law is the same at every pack); a pack contributes `−1` exactly when the binary code word of the old-point weights at the vector `(Z_l)_l` is one there; concavity of `w_n` (`envelope` asserts it) and Lemma 7.2 give the expected weight. ∎

The condition on the old coordinates makes the old pack weights `A_l(p) = eq(r^l_{2..18}, ·)` and the constants `eq(r^l_{17,18}, ·)` nonzero and the ratios `r^l_k/(1 + r^l_k)` of Lemma 5.5 defined and nonzero. For `l ≥ 1` the old coordinates are `ρ^{l−1}_k`, outside `{0, 1}` on section 21's `N`. For `l = 0` they are `τ_pack,k = chi[3+k]`, which `N` does not constrain; `c.ordinary`, part of `good`, puts them outside `{0, 1}` (Section 6.2), and their ratios are coupled within the allowance of Section 6.2.

With `f_p` the per-pack means (deterministic functions of the tape) this gives `GraphEstimate(x, g)` with constant factors `signFactor(g.first)` and `signFactor(g.second)` once the hit bounds and the row weights are related, which section 36 does (Theorem 3.7 for the hit table, Theorem 4.3 for the rows, Theorem 5.3 for the assembly); the mean over tapes is then at most the same product because the bound holds for every valid code on every tape satisfying the conditions above, and elsewhere `2^{−r} = 2^{−2^{40}}` lies below it (Proposition 7.1, property 1).

### 7.3 Formerly open parts

The three lemmas this section left open, GAP 3a to 3c, are closed in [section 36](36-graph-moment.md), not yet reviewed independently:

- **GAP 3a (miss probabilities).** Closed in section 36 (Theorems 2.4 and 2.6): the extremal probability `p_n(e)` that a uniform four-coloring misses a graph with `e` edges equals `profiles`, by a shifting lemma, and `miss_bound` bounds every non-star graph.
- **GAP 3b (prices).** Closed in section 36 (Theorems 3.4 and 3.7): `LabelPrices` with descriptions as codes, at most `2^{64i+3}` descriptions per index, and the hit table `hits` of `shared.py` a lower bound for every valid description of that index.
- **GAP 3c (integer rows).** Closed in section 36 (Theorem 4.3): every row of `graphRows` equals the minimum of the weights derived from `min_weights` and `score` of `shared.py` over its interval, with the normalization of the two lengths `2^15` and `2^16` to the denominator `65536` of `signFactor`.

For the common placement nothing in these three items depends on the placement beyond what Section 1 confirms: nine fresh instances on every pack of `L_0`, sixteen on every pack of `L_1`, both parities complete, and the correction of 576 bits (Proposition 3.3).

## 8. Numbers

All run on h5 in `/data/zkr-0c8e-rank` with `python3 -I`, and rerun unchanged after the corrections in `/data/zkr-0c8e-ed34`.

| quantity | value |
| --- | --- |
| endpoint table from `compressed.py --cut` | equal to `endpointBounds`, all 18 blocks |
| block 17 | `192(58s−35)`, `s = 1..12` |
| uncharged margin (needs 470) | 572 |
| product class margin (needs 410) | 654 |
| five-cycle zero probability of the bilinear row test | `77/512` per row (the notes bound `3/4` per pair) |
| H-end and H-prod untested exceptions | `2^-139.52` |
| averaged quadratic bound of section 21, Theorem 6.1 | `2^-181`, unchanged (energy below `2^-375`) |

Theorem 6.1 of section 21 consumes the table only through `rankBands` and `graphRows`, which are unchanged, so its conclusion `2^-181` stands with H-end proved here and H-prod proved here and in section 36.

## 9. Edits required elsewhere

**Section 21** (all applied; items 3, 5 and 7 in the form section 36 requires).

1. Section 6, definition of `left`: "pack bit 18 equal to one (`P_17 = 1`, the quarters `L_0, L_1`)". In the description of the blocks: "block 16 the twelve left endpoints `b_18 = h_18(1)`; block 17 the twelve right endpoints `a_18 = h_18(0)`" (the same edit as section 33, item 2 of its list).
2. H-end: replace "*Open, GAP 2.*" by "*Proved in section 34, Theorem E, on the good event there; the untested part of the good event costs `2^-139.57`, charged in `rare`.*"
3. H-prod: replace "*Open, GAP 3.*" by "*Proved in sections 34 (Section 7) and 36 (Theorem G) on `good`, with codes that the tape decodes.*"
4. Remark 8.1: the `rare` term now has a derivation: H-end and H-prod account for `2^-139.52` of it (section 34, 6.2).
5. Open gaps 2, 3 and 7: closed (gap 3 with section 36).
6. Lean coverage table, row `EndpointBounds.lean`, `EndpointCount.lean`: hypotheses left to instantiate become "the block map of section 34, 1.2; H-end proved there".
7. Definition 3.3: the condition `r^0_1 ≠ 1` (section 36), `472` conditions and `944/q < 2^-182`; Theorem Q's `good` names `c.ordinary`.

**Lean.** No constant changes: `endpointBounds`, `rankBands`, `productPrice`, `productSaving`, `graphRows`, `cutBits` and the margins stay. The instantiation of `EndpointMap` takes block 16 as the coefficients of `h_18(1)` and block 17 as those of `h_18(0)`. The docstring of `EndpointBounds.lean` may cite section 34 for the derivation ("from `compressed.py --cut`, proved in `doc/zk/recursion/paper/34-endpoint-product-ranks.md`"). The product codes `D l` are the descriptions of section 36, Definition 3.3, `emit` the tape's decoding, and `ProductClasses.rank` the constant `2^40` on bad tapes and on codes invalid at the tape (Proposition 7.1), which the statements already allow.

## Exports

- **X1 (Theorem E).** H-end on `good_end` with the unchanged table, the block map of 1.2.
- **X2 (Propositions 3.2, 3.3).** Left ranks lose at most 576 bits to the disclosure, one-sided; product masks have `leftRank ≥ Σ_p rank D_p − 576`.
- **X3 (charges).** Untested exceptions: H-end `2^-139.57`, with H-prod's parts `2^-139.52`. No charge for `r^0_1 ≠ 1` beyond section 21's `N`: it is rejected by `c.ordinary`.
- **X4 (Proposition 7.1, Lemma 7.2, Proposition 7.3).** This section's part of H-prod: `ProductCover` on `good` with the descriptions of section 36 as codes and its rank, the edge field test, and the sign means. With section 36, Theorem G, H-prod holds.
- **X5 (`good_end`).** The good event of Theorem E, which contains `c.ordinary`; it is section 21's `good`.

## Imports

- **I1 (sections 20, 21, 33).** On good tapes, `m` restricted to dummy and fresh switch vectors is the linear part of `Φ` (section 21, Lemma 9.1 with section 20's declared readings; section 20, GAP 2 and section 21, GAP 6 concern its completeness); section 20, Theorem 5.1, Corollary 5.3 and Proposition 7.3; section 33, Lemma 2.2.
- **I2 (native layer).** Tape coordinates independent uniform in `E`; switch bits and analysis pairs uniform and independent of the tape and of the selection.
- **I3 (section 21, Section 7).** The last-rectangle minor of order 58 per layer (certificate C6) and its transfer, charged in X4 there.
- **I4 (section 30).** The order bits exchanging fresh calls are replaced before the call switches.
- **I5 (guest, section 40).** The fresh calls of `L_0` and `L_1` read fresh uniform inputs and nothing else of the view depends on them except through the declared readings and the quadratic coordinates (section 21, Hypothesis A).
- **I6 (section 36).** The descriptions (Definition 3.3), their validity (Definition 3.5) and existence on tapes with `r^l_1 ∉ {0, 1}` (Lemma 3.6), the parity maps (Lemma 1.1), the rank (Definition 5.1), `LabelPrices` (Theorem 3.4) and `GraphEstimate` (Theorem 5.3).
- **I7 (prototype).** The flag `c.ordinary` of `tape.rs` is part of the keep rule (`profiles/joint.rs`, `check`) and is false whenever a draw of the tape is 0 or 1; `τ_pack = chi[4..22]` (as `short_ranks` and `grid_part` read it).

## Open gaps

1. **GAP 3a to 3c (H-prod): closed in section 36** (Theorems 2.4 and 2.6; Theorems 3.4 and 3.7; Theorem 4.3), not yet reviewed independently. Section 7.3.
2. **GAP 4 (inherited).** Theorem 4.1 uses the 58-minors of certificate C6, a Rust computation without a kernel bridge (section 21, GAP 4).
3. **Script versus lemma (routine).** Section 5.8 matches the functions of `compressed.py`, `groups.py`, `quadratic.py` to Lemmas 5.4 to 5.8 by reading; the integer rounding (means rounded up to multiples of `2^-24`, powers of 512 or 4096) was read, not re-implemented independently.

## Differences from the notes

- **Orientation.** The left is `P_17 = 1`; the endpoint of the left half at the last bit is `b_18`, not `a_18`.
- **One correction, one-sided.** The notes subtract 576 per side and per block, and once talk of "twice the codimension"; Proposition 3.2 needs 576 once per block, on the rows only. The table keeps the notes' conservative double deduction.
- **Block 17 written out.** The 35 field equations are the 34 hybrids and `F_21`; every other reading is cancelled exactly (pure labels by the matched sets, per-instance and bus families by the common instance, high words by projected corrections with zero pure weights, low words absent).
- **One designated label suffices.** Lemma 5.4 needs a small collision probability at one active label only; the notes' union over twelve labels in `pack-rank.md` is unnecessary but harmless.
- **Edge test charge.** `graph-count.md` charges `2^85/q` per label for the segment draws; as a distance charge that would be `2^-103`. Lemma 7.2 uses the threshold `2^-37`, enough for `511/512`, at `12·2^37/q`.
- **Codes are descriptions.** The notes, and an earlier version of this section, took the product masks as codes. The price of a mask depends on the tape through the even parity map, so the codes are section 36's descriptions, decoded by the tape (Proposition 7.1).
- **Old pack coordinates of label 0.** The notes treat every pack coordinate as nondegenerate. Section 21's `N` covers only the new challenges `ρ^l_k` and `r^l_1 ≠ 0`; label 0's old coordinates `τ_pack` are kept outside `{0, 1}` by the public flag `c.ordinary`, now named in `good_end`.
- **No incomplete group on the left.** The notes' allowances for fixed calls in a group (`−4096` in a weight, the modified factors) are unnecessary in the common placement; the script keeps them, which only lowers the bounds.
