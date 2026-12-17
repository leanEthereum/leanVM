# ALG-2b. Joint realization of the response tables (H-real)

**Status.** Closes hypothesis H-real of [section 21](21-hash-quadratic.md) (its GAP 1) for the common placement of `prototype/src/plan/joint.rs`, in the high, low and mixed query ranges, uniformly in the child. The proof needs no new test, no change of placement, no spare position and no new distance charge. It rests on [section 20](20-hash-linear.md) (Theorem 5.1 and Corollary 5.3, whose hypotheses include the test G3 that the prototype does not run) and on H-read of section 21 (Section 7 there). Sections 2 to 5 are complete proofs given those imports. The structural lemma on the left outputs (Lemma 2.2) is also checked on the unchanged stable prover by [scripts/cross_half](scripts/cross_half/src/main.rs), and the counts of Section 6 by [scripts/realization_counts.py](scripts/realization_counts.py), both run on h5.

## 0. What this section proves

Fix the public statement, the placement of `joint.rs` and an eligible list `Λ` (section 20, Definition 2.1). Assume `H` when some position is high (section 20, Definition 2.1). Call **good** the tapes `ω` that pass the tests W1, S, P (when some position is high), G1, G2, G3 of section 20, avoid its untested set `U` (section 20, 4.3), are nondegenerate (section 21, Definition 3.3) and have the twelve readout minors `D_l(τ) ≠ 0` (section 21, Lemma 7.5).

**Theorem R.** On every good tape, H-real holds in the exact form used by Theorem 6.1 of section 21 (Definition 1.2 below), with `P` the left switch vectors, `left` the inclusion and the columns `col` of Definition 2.4. The vector `h` can be taken supported on right dummy switch sites. The statement holds for every eligible `Λ` in the high, low and mixed ranges, and every object in it (the kernel, the polar form, the columns, the good event) is a function of `ω`, `Λ`, the placement and the public pairs, not of the child.

The proof has two parts. First (Section 2), every right switch vector has only top outputs against every left vector, and its top output against a column is a fixed bilinear function of one folded array per label. This reduces H-real to the surjectivity of one binary linear map `Θ` on the right switches (Section 3). Second (Section 4), `Θ` is onto by the character argument of section 20, Theorem 5.1, run with the twelve layer readings enlarged by their sixteen polar responses; the only place where that proof uses the layer readings is Proposition 4.5, and its enlarged form is exactly H-read.

## 1. The statement

**1.1 Notation.** We use section 20's numbering of calls, quarters, labels and families, and section 21's notation for the quadratic messages. Section 21's label `l = 0,…,11` (layer `l`) is section 20's label `l+1`. The physical quarters are `R_0, R_1, L_0, L_1`; the **right** is `R = R_0 ∪ R_1` (top pack bit `P_17 = 0`) and the **left** is `L = L_0 ∪ L_1` (`P_17 = 1`). Section 21 numbers pack bits `1` to `18`, so its bit 18 is `P_17`. `X` is the switch space of section 21 (dummy switches and, for the analysis, one switch per fresh call). `X_R` and `X_L` are the vectors supported on right and left coordinates. `Y_out = E^792 × Π_l V_l`, `e_l : V_l → Y_out` the inclusion of the top part of label `l`, `B` the polar form of `q = Ret` (section 21, Lemma 4.2) and `m = m_ω` the linear part of the disclosure (section 21, Lemma 9.1).

**Definition 1.2 (H-real, as Theorem 6.1 uses it).** Hypothesis `hj` of `tv_certificate_tests` (`Earlier.lean`), at a tape `ω`: there are an index type `P`, a map `left : P → X` with image in `X_L`, and a map `col : L → Fin 16 → E → P` such that for every family `d = (d_l)_{l<12}` with `d_l ∈ E^376` and `y_l(d_l) = 0` there is `h ∈ ker m` with

- (R1) `B(h, left(col(l, i, z))) = e_l(z · b_l(d_l)_i)` for all `l < 12`, `i < 16`, `z ∈ E`;
- (R2) for every `p ∈ P`, `B(h, left(p)) ∈ Σ_l e_l(V_l)`.

Here `y_l`, `b_l` are the maps of section 21, 7.1: `y_l(d) = Σ_c d_c Y^l_0(Δ^c)` and `b_l(d)_j = β_l(Σ_c d_c Δ^c, Δ^{c_j})`, with `Δ^c` the scalar-free state differences of the 376 common pairs at the two rounds of layer `l`, `c_0,…,c_15` the first sixteen common pairs, and `β_l = (B_1,…,B_{m_l})` the scalar-free polar forms of the top coordinates of layer `l` (`m_0 = 8`, `m_l = 11` otherwise). The left rank of section 21 (`leftRank`, `LeftRectangle.lean`) depends on `left` only through the span of its image; with `P = X_L` and `left` the inclusion it is the rank on all left columns. H-end and H-prod must use the same `left`.

## 2. Left outputs and columns

**Definition 2.1 (folded arrays).** For `x ∈ X` and a layer `l < 12` put

`A_l(x) = Σ_c x_c · w_{l+1}(c) · Δ^{g(c)}_l ∈ (E^1600)^2`,

the sum over switch coordinates `c` of `X`, where `w_{l+1}(c) = eq(ρ^l_{≤18}, P(c)) · e_{i(c)}(s^l)` is the profile of section 20's label `l+1` (section 20, Definition 1.7), `g(c)` the pair or fresh pair of `c`, and `Δ^g_l` the pair's chi-input difference at the round of layer `l` in each of the two segments (section 21, Lemma 4.1). By section 21, Definition 2.2, `A_l(x)` is the variation of the fully pack-folded arrays `(T^l_j(ρ^l_{≤18}, m))_{j, m}` of layer `l` when the switches flip by `x`.

**Lemma 2.2 (cross-half polar).** For `h ∈ X_R` and `x ∈ X_L`,

`B(h, x) = Σ_{l<12} e_l(β_l(A_l(h), A_l(x)))`.

In particular every `h ∈ X_R` satisfies (R2) for every choice of `P ⊆ X_L`.

*Proof.* `Ret` has the earlier part `Z_l = (R^l, a^l_1, (a^l_k, b^l_k)_{k=2..18})` and the top part `V_l = (a^l_19, b^l_19, α^l_{i,·})` per layer (section 21, Definition 3.2). Each coordinate is an `E`-linear combination, with coefficients fixed by the tape, of products `L_1(x) L_2(x)` of affine maps and of affine maps (section 21, Lemma 4.2), and the polar of `L_1 L_2` is `L'_1(h)L'_2(x) + L'_1(x)L'_2(h)` with `L'_i` the linear parts.

*Earlier part.* `R^l` is a combination of the coefficients of `G^l`, whose products `S_{m,p,j⁺¹}(X) S_{m,p,j⁺²}(X)` are within one pack `p` (section 21, Definition 2.2, item 1). The cofactor value `h_k(X₀)`, `X₀ ∈ {0,1}`, `k ≤ 18`, is `Σ_β eq(r_{>k}, β) F(ρ_{<k}, X₀, β)` with `β` Boolean on the pack bits above `k` and the segment; at such a point every `T_j` is a sum over calls whose pack bits `k,…,18` equal `(X₀, β)`, so both factors of each product read calls of one half only (for `k = 18` the half is fixed by `X₀`, for `k < 18` by `β`). If that half is the right, `L'_i(x) = 0`; if it is the left, `L'_i(h) = 0`. So every earlier coordinate has zero polar on `X_R × X_L`.

*Top part.* `a_19 = F(ρ_{≤18}, 0)`, `b_19 = F(ρ_{≤18}, 1)` and the position polynomials `P_1, P_2, P_3` are quadratic forms in the arrays `T^l_j(ρ_{≤18}, m)`, `m = 0, 1` (the position rounds read their segment combination by `ρ_19`), plus terms linear in them; the weights `w^l`, `κ` and the challenges are fixed by `ω`. These arrays vary by `A_l(x)`, so the polar of the top coordinates of layer `l` is `β_l(A_l(h), A_l(x))`, with `β_l` symmetric and `E`-bilinear (each component is `Σ_j w_j (A_{j⁺¹} A'_{j⁺²} + A'_{j⁺¹} A_{j⁺²})` composed with fixed `E`-linear folds and shifts). Top coordinates of layer `l` read only layer `l`'s arrays. ∎

*Check on the prover.* `scripts/cross_half` runs the unchanged stable reduction at `Shape::new(2, 12)` (five pack bits) with the fixed coins of `protocol/src/response.rs`, takes the four-proof mixed difference of two switched calls and decodes it with the verifier's recurrences. For two calls in different halves (calls `0, 256` and `5, 377`) the 47 product coefficients and the endpoints of all five pack rounds have zero mixed difference in all twelve layers, and the segment endpoints and shifted coefficients do not. Controls: the same pack (calls `0, 1`) gives nonzero everywhere, and packs differing only in pack bit 0 (calls `0, 16`) give zero product coefficients and zero endpoints in pack round 0 only. Output: "cross-half structure passes" (h5, `/data/zkr-0c8e-real`).

**Lemma 2.3 (scalars).** For `x` supported on sites of one pair `g`, `A_l(x) = (Σ_{c} x_c w_{l+1}(c)) · Δ^g_l`. *Proof.* Definition 2.1. ∎

**Definition 2.4 (columns).** For `j < 16` let `S^L_j` be the left matched set of the common pair `c_j` (2320 sites of `L_0` at instance 0 for `j < 10` and instance 1 for `10 ≤ j < 16`, label mask `LAYERS`, `joint.rs`, the loop over `MATCHED`). On a good tape test S gives binary rank `192·12` to the vectors `(w_1(c),…,w_12(c))`, `c ∈ S^L_j`, so their binary span is `E^12` (Definition 1.1 of section 20: binary rank `192·12` in `E^12` is the whole space). For `l < 12`, `j < 16`, `z ∈ E` let `col(l, j, z)` be the least binary vector `x` on `S^L_j`, in a fixed public order, with `Σ_c x_c w_{t+1}(c) = z·[t = l]` for `t = 0,…,11`. Put `P = X_L` and `left` the inclusion.

**Corollary 2.5.** For `h ∈ X_R`, `B(h, col(l, j, z)) = e_l(z · β_l(A_l(h), Δ^{c_j}_l))`. *Proof.* Lemmas 2.2 and 2.3: `A_t(col(l,j,z)) = z [t = l] Δ^{c_j}`, and `β_l` is `E`-linear in its second argument. ∎

## 3. The linear system

**Definition 3.1 (responses of a pair).** For a pair `g` and a layer `l` put `b_l(g) = (β_l(Δ^g_l, Δ^{c_j}_l))_{j<16} ∈ V_l^16`. It is `E`-linear in the difference, and for the common pairs it is the column `b_l(u_g)` of section 21, 7.1, so `b_l(d) = Σ_c d_c b_l(c)`.

**The unknowns.** `h ∈ GF(2)^{R_sw}`, one bit per right dummy switch site. By `joint.rs` they are grouped as follows (counts from `realization_counts.py`, consistent with the spare counts asserted by `Plan::joint`).

| sets | pair | sites | used in (section 20, Theorem 5.1) |
| --- | --- | ---: | --- |
| 118 kernel sets of `R_0` | `C_2 ∪ C_3` | 56·8368 + 64·5968 = 850560 (with the next row) | Step 6(a), Step 8 |
| 2 special kernel sets of `R_0` | `e`, `e'` | (included above) | Step 4 |
| grid, instances 0 to 3 | `e` | 4·25088 | Steps 1, 5 (G3) |
| grid auxiliary bins, instances 4 to 7 | `e` | 4·6544 | Step 1 |
| projected sets | basis pairs `0..15` | 16·6544 | Step 2 |
| two halves, instance 0 | `e'` | 2·2896 | Step 3 |
| instances 1 to 15, labels `{0,13}` | `e'` | 15·400 | Step 5 |
| instances 4 to 15, ALL | `e` | 12·2896 | Step 5 |
| right matched sets, ALL | `C_1` | 61·2896 | Step 6(a) |
| bus copies | first 8 of `C_1` | 24·208 | Step 6(b) |
| growth sets, LAYERS | `C_4` | 197·2320 | Step 6(d) |
| **total** | | **1767024** | |

**The equations.** For each family `f` of section 20, Definition 1.9, other than `F_21` and `H_{a,17}`:

`(E_f)   Σ_{c ∈ R_sw} h_c · ω_f(c) · λ_f(D_{g(c)}) = 0` in `T_f`,

and for each layer `l < 12`:

`(E'_l)   Σ_{c ∈ R_sw} h_c · w_{l+1}(c) · b_l(g(c)) = b_l(d_l)` in `V_l^16`.

On right sites `F_21` has weight zero, and `H_{a,17}` equals `r_{a,17}(0)` times the `Q_a` coordinate of `P_14` (section 20, Corollary 5.3), so `(E_{P_14})` implies their equations. Write `Θ(h) = (Φ(h), (Σ_c h_c w_{l+1}(c) b_l(g(c)))_l)`. The system is `Θ(h) = (0, (b_l(d_l))_l)`. Its binary size is at most `540864 + 47424 + 396288 = 984576` equations (the right image `T_R` without words is 2817 elements of `E`, the words at most `13·64·57` bits, the responses `16·129` elements of `E`) in 1767024 unknowns.

**Proposition 3.2 (reduction).** Let `ω` be good. If `Θ : GF(2)^{R_sw} → T_R × Π_l V_l^16` is onto, then H-real holds at `ω` with `P`, `left`, `col` of Definition 2.4.

*Proof.* Given `d`, take `h` with `Θ(h) = (0, (b_l(d_l))_l)`. Extended by zero on all other coordinates of `X` (left dummies, fresh calls), `h ∈ X_R`. Then `m(h) = Φ(h) = 0`: `m` is the linear part of the declared readings of section 20 (Import I1 below), and on vectors supported on dummy switches it is `Φ`. By Lemma 2.3 and Definition 3.1, `β_l(A_l(h), Δ^{c_j}) = Σ_c h_c w_{l+1}(c) b_l(g(c))_j = b_l(d_l)_j`. Corollary 2.5 gives (R1), and Lemma 2.2 gives (R2). ∎

The hypothesis `y_l(d_l) = 0` is not used: the surjectivity realizes every response table with all linear readings zero. This is consistent with H-read, which says the `Y` rows and the response rows of the 376 pairs are independent.

## 4. Surjectivity of `Θ`

**Definition 4.1 (enlarged layer families).** For `t = 1,…,12` replace the data map `λ_t = Y_t` of section 20, Definition 1.8, by `λ'_t(D) = (Y_t(D), b_{t−1}(D)) ∈ E^200 × V_{t−1}^16`, with the same site weight `w_t`, and the target `T_{P_t} = E^200` by `T'_{P_t} = E^200 × V_{t−1}^16`. Keep every other family, weight and target. Write `Φ'` and `T'_R` for the resulting map and right target; then `Φ' = Θ` up to the order of coordinates, and `T'_R = T_R × Π_l V_l^16`.

`λ'_t` is `E`-linear in the difference and the site contribution of a switch of pair `g` at `c` is `w_t(c) λ'_t(D_g)`, so Lemma 3.3 of section 20 applies to the enlarged families unchanged: with a character `χ` of coefficients `α_f`, `A_f(g) = ⟨α_f, λ_f(D_g)⟩ ∈ E` is a scalar for every family, enlarged or not.

**Lemma 4.2 (enlarged label images, from H-read).** On a good tape, for every `t = 1,…,12`, `span_E{λ'_t(D_g) : g common} = E^200 × V_{t−1}^16`.

*Proof.* The `E`-span of the 376 vectors `λ'_t(D_g)` is the image of `(y_{t−1}, b_{t−1}) : E^376 → E^200 × V_{t−1}^16`. On a good tape `D_{t−1}(τ) ≠ 0`, so this map has rank `200 + 16 m_{t−1}` (section 21, Corollary 7.4 and Lemma 7.5), which is the dimension of the target. ∎

This is the enlarged form of section 20, Proposition 4.5, which is its `Y` part.

**Theorem 4.3 (enlarged right image).** On a good tape, `Im Θ = T_R × Π_l V_l^16`, for every eligible `Λ` in the three ranges.

*Proof.* `Im Θ ⊆ T'_R`: the enlarged targets are whole spaces, and the other families are as in section 20, Lemma 5.1a and Corollary 5.3. For equality, by section 20, Lemma 3.1, it suffices that a character `χ` of `V' = ⊕_f V'_f` vanishing on `Λ'_c(D_{g(c)})` for every right switch site `c` vanishes on `T'_R`. Run the proof of section 20, Corollary 5.3 (Steps 1 to 6 and 8 of Theorem 5.1, which use only right sites) with the enlarged families. Each step applies Lemma 3.3 on a named set with the classes of Lemma 3.4; the class of label `t ∈ 1..12` now has merged coefficient `μ^t_i A_t(g) + α_{S_{t,i}} h_t(D_g)` (or `A_t(g)` on sets without per-instance families) with `A_t(g) = ⟨α_t, λ'_t(D_g)⟩`. The facts each step uses are:

- Step 1 (grid, instances 0 and 4): G1, G2, W1, `Q_a(D_e) ≠ 0`. Conclusion `A_t(e) = 0` for `t ≤ 12`, now for the enlarged coefficient.
- Step 2 (projected sets): test P, Lemma 3.8, Proposition 4.1. Conclusion `α_{B_j} = 0`.
- Steps 3 and 4 (halves of `e'`, special kernel sets): test S, `det(Q_x, Q_y; e, e') ≠ 0`, the factors `z_k + a_k ≠ 0`. Conclusion `α_{H_{a,15}} = α_{H_{a,16}} = 0` and `A_t(e') = 0`.
- Step 5 (per-instance scalars): G3, the ALL sets of `e` at instances 4 to 15, the `{0,13}` sets of `e'`, `h_t(D_e) ≠ 0`, `Q_y(D_e) ≠ 0`, `det(h_0, Q_x; e, e') ≠ 0`. It uses `A_t(e) = A_t(e') = 0` from Steps 1 and 3, which hold for the enlarged coefficients. Conclusion `α_{S_{t,i}} = α_{SQ_{a,i}} = 0`.
- Step 6 (a), (b), (d): the right matched sets of `C_1`, the kernel sets of `C_2 ∪ C_3`, the bus copies and the growth sets of `C_4`, with test S. Conclusion `A_t(g) = 0` for every common pair and `t ≤ 12`, `A_0(g) = A'_14(g) = 0` for `g ∈ C_1 ∪ C_2 ∪ C_3`, `A_{13,r}(g) = 0`. Step 6 (c) uses Propositions 4.2 to 4.4 for labels 0, 13 and 14, which are not enlarged: `α_0 ⊥ T_0`, `α'_14 ⊥ H_14`, `α_{13,r} = 0`.
- Step 6 (e): with `A_t(g) = ⟨α_t, λ'_t(D_g)⟩ = 0` for all 376 common pairs, `⟨α_t, ·⟩` is `E`-linear and vanishes on an `E`-spanning set (Lemma 4.2), so `α_t = 0` on all of `E^200 × V_{t−1}^16`.
- Step 8 (low words): every other coefficient is now orthogonal to its target, so at each switch site of `R_0` the condition is `χ_low(B_c) = 0`, hence `α_{B_low} ⊥ Im B`.

No step uses the data `λ_t`, `t = 1,…,12`, except Step 6 (e), and no step needs the enlarged coefficients to vanish before Step 6 (e) other than through the merged scalars `A_t(g)`. The remaining coefficients `α_{F_21}`, `α_{H_{a,17}}`, `α_14` are constrained only by `α'_14 ⊥ H_14`, which are exactly the characters vanishing on `T_R` (Corollary 5.3). Hence `χ` vanishes on `T'_R`.

*Ranges.* On the high range Step 8 is empty and the kernel sets use their subset form; on the low range Step 2 and test P are absent and the kernel sets use their kernel form, with the low words in the nuisance part `N` of Lemma 3.3; the mixed range has both. The low-word target is the actual image `Im B`, never a full space, and `Θ` is only asked to hit the value `0` there. In every range the program, placement and hint law are the same (section 20, Remark 7.4). ∎

**Proof of Theorem R.** Theorem 4.3 and Proposition 3.2. Uniformity in the child: `Θ`, the targets, `col` and the good event are functions of `ω`, `Λ`, the placement and the pair differences; under Hypothesis A2 of section 21 none depends on the child (section 20, Corollary 7.2; section 21, Proposition 9.3). ∎

**Remark 4.4 (why no explicit correction is needed).** The notes (`single.md`, "Joint image and ranks"; `coverage.md`) build `h` from the realizers of `d` on the 2896-site right sets and then correct the slot, hybrid, table, bus and opening readings, counting a loss of up to `576` bits. Here the corrections are not constructed: the realizer and all its corrections are one solution of the system of Section 3, and Theorem 4.3 shows it is solvable. A correction cannot disturb a response it was meant to keep, because the responses are equations of the same system. Since every solution lies on the right, no correction can produce a left output outside the top part (Lemma 2.2). The `576`-bit allowance belongs to the endpoint and product estimates (H-end), not to H-real.

## 5. A constructive reading

The solution is an analysis object; neither the prover nor the simulator computes it. For a reviewer or a machine check, a solution at a fixed tape is obtained by Gaussian elimination over `GF(2)` on the public matrix of `Θ` (columns indexed by right sites, entries `w_f(c)` times public responses of public pairs), and a binary right inverse `κ'` of `Θ` exists with `Θ(κ'(v)) = v` for all `v ∈ T'_R` (Lemma 3.1 of section 20), depending only on `(ω, Λ)`. Then `h(d) = κ'(0, (b_l(d_l))_l)` is binary linear in `d`, which `LeftRectangle` does not need but which makes the choice canonical.

## 6. Tests, charges and counts

**6.1 Tests.** H-real uses only tests that section 20 already runs or adopts: W1; S on all 494 sets, here specifically the right sets of the table of Section 3 and the 61 left matched sets (for `col`); P when some position is high; G1, G2 and G3; and the eligibility predicates and `H` of section 20, Definition 2.1. The two left `{13,14}` sets of `e, e'` are not used. **No new test.** The rejection total is unchanged: section 20's tests fail with probability at most `0.00764` (G3 included), and the rejection beyond the index and word tests stays below `0.008` with section 30's tests (`other = 0.0078766`, section 30, Difference 6).

**6.2 Charges.** No new untested condition. H-real uses the good event of sections 20 and 21: `Pr[U] < 2^-170` (section 20, 4.3), `Pr[τ ∉ N] < 2^-182` and the readout minors `D_l` (section 21, Lemma 7.5, `12·376·24/q < 2^-174`), all already charged in distance before dividing by the pass rate.

**6.3 Counts.** `realization_counts.py` (h5): right switch sites `R_0` 850560 and `R_1` 916464, total 1767024, equal to `2^20` per quarter minus the 9600 fresh shared sites, the 4096 private sites (in `R_1`) and the spare 188416 and 118416 sites asserted by `Plan::joint`. The codomain of `Θ` has at most 984576 binary dimensions, so the necessary count holds with an excess of 782448. Every ordinary set has `192 s + 16` sites (2896, 2320, 400, 208), and the left matched sets supply the sixteen columns with `2320 = 192·12 + 16`. No spare position is used: the 118416 spare sites of `R_1` and the 312232 of `L_0` remain free.

## Exports

- **X1 (H-real).** Theorem R: on every good tape at every eligible `Λ`, `hj` of `tv_certificate_tests` holds with `P = X_L`, `left` the inclusion and `col` of Definition 2.4, with `h` supported on right dummy switches.
- **X2 (left outputs).** Lemma 2.2: for every `h ∈ X_R` and `x ∈ X_L`, `B(h, x) = Σ_l e_l(β_l(A_l(h), A_l(x)))`; earlier coordinates have zero polar across the halves. Usable by H-end and H-prod.
- **X3 (enlarged image).** Theorem 4.3: `Θ` is onto `T_R × Π_l V_l^16`, with a binary right inverse depending only on `(ω, Λ)`.

## Imports

- **I1 (section 20).** Theorem 5.1 and Corollary 5.3 with their hypotheses, including G3 (section 20, GAP 1, a test the prototype does not run); Lemma 3.3 and Lemma 3.4; the statement (section 20, Import I3 and GAP 2; section 21, Import I1) that the declared readings of Definition 1.9 are the complete linear disclosure, so that `m` restricted to dummy switches is `Φ`; Propositions 4.2 to 4.4, the last conditional on section 20, Import I4.
- **I2 (section 21).** Definition 2.2, Definition 3.2, Lemma 4.2, the maps `y_l, b_l` of 7.1 and the readout minors of Lemma 7.5 (with section 21, GAP 4, the certificate reproduction).
- **I3 (section 21, Hypothesis A).** Every call depends on at most one switch, and switched differences carry no child data.
- **I4 (placement).** `Plan::joint` as reproduced on h6 by section 20 (set sizes, instances, label masks, no site assigned twice).

## Open gaps

None new. H-real inherits the open items of its imports: section 20's GAP 1 (G3 must be added to the honest prover's tests, or the alternative placement used), GAP 2 (completeness of the reading list: a linear reading of the switches outside Definition 1.9 would have to be added as a family and killed by some step of Theorem 4.3, and if no step kills it, H-real can fail), GAP 4 (form of the bus map) and GAP 6 (no kernel bridge for the certificates); section 21's GAP 4 (reproduction of the twelve response ranks) and GAP 5 (Hypothesis A against the guest).

## Differences from the notes

- **Surjectivity instead of corrections.** The notes realize the responses on the right sets with fifteen independent coefficients and then correct slot, hybrid, table, bus and opening readings. Here one enlarged surjectivity (Theorem 4.3) gives all of it at once, with no correction budget for H-real.
- **The left condition is structural.** "Only top outputs against every left column" holds for every right vector (Lemma 2.2), checked on the stable prover. The notes argue it only for the constructed vector.
- **Which sets matter.** The left matched sets serve only as the sixteen columns; the right matched sets of 2896 are one of the three groups of common pairs in Step 6, not the sole carriers of the realization.
- **H-read is the enlarged Proposition 4.5.** The response certificate is used through the label images of the linear disclosure, so the `Y` part and the response part are killed by the same step.
- **Physical halves.** Left is `P_17 = 1` (quarters `L_0, L_1`), as in `low.md`. Section 21's "pack bit 18 equal to zero" is the older orientation.

## Edits needed in sections 20 and 21

Section 20:

1. After Corollary 5.3 add: "**Remark 5.4 (enlarged layer data).** The proof of Theorem 5.1 and Corollary 5.3 uses the data maps `λ_t`, `t = 1,…,12`, only in Step 6 (e), through Proposition 4.5. It holds verbatim for any `E`-linear layer data maps with the same weights whose `E`-span on the 376 common pairs is their whole target. Section 33 uses this with `λ'_t = (Y_t, b_{t−1})` and H-read."
2. Remark 5.2: replace "The 61 left matched sets and the grid sites of instances 5 to 7 are not needed for Theorem 5.1." by "The grid sites of instances 5 to 7 are not needed for Theorem 5.1. The 61 left matched sets are not needed for Theorem 5.1 but supply the sixteen columns of H-real (section 33, Definition 2.4); they must stay among the tested sets."
3. Proposition 7.3, last paragraph: replace "What the corrections do to the quadratic messages (the `192(58s−35)` count and the left outputs) is ALG-2's H-real and H-end; this section does not prove them." by "H-real is proved in section 33 from Remark 5.4, without explicit corrections; the `192(58s−35)` count is part of H-end."
4. Exports: add "**X7 (to section 33).** Remark 5.4."

Section 21:

1. Section 6, H-real: replace "*Open, GAP 1.*" by "*Proved in section 33 (Theorem R) on good tapes, with `P` the left switch vectors, `left` the inclusion and the columns of its Definition 2.4, given section 20's Theorem 5.1 (including test G3) and H-read.*" Add to the definition of `good` in Theorem Q: "and that the tape passes the tests of section 20 and avoids its set `U`".
2. Section 6, definition of `left`: replace "(pack bit 18 equal to zero)" by "(pack bit 18 equal to one: the quarters `L_0, L_1`, section 20's `P_17 = 1`)". Then, in the description of the blocks, `a_18 = h_18(0)` belongs to the right half and `b_18 = h_18(1)` to the left; the names "left endpoints `a_18`" and "right endpoints `b_18`" of blocks 16 and 17 must be swapped, or the analysis must complement the coordinate `r_18` as `low.md` does. This concerns H-end only.
3. Import I5: replace "H-real." by "H-real, proved in section 33 from section 20, Theorem 5.1 (Remark 5.4)."
4. Open gaps, item 1: replace the paragraph by "**GAP 1, H-real: closed in section 33**, conditional on section 20's Theorem 5.1 (with G3 and the completeness of its reading list) and on H-read. The left condition holds for every right vector (section 33, Lemma 2.2)."
5. Lean coverage: in the row for `Ranks.lean`, `LeftRectangle.lean`, add "H-real: section 33; the Lean instantiation needs Theorem 5.1 of section 20 stated for arbitrary layer data maps, then applied with `λ'_t`".
