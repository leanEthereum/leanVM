# ALG-2. Quadratic messages of the hash reduction

**Status.** Consolidation of `single.md`, `certificate.md`, `cut.md`, `shared.md`, `batch.md`, `endpoints.md`, `recover.md`, `fourier.md`, `graph-count.md`, `pack-rank.md` and the Lean modules under `formal/Proofs/lean_vm/LeanVM/Privacy/`, checked against `crates/verifier/src/keccak.rs`, `crates/verifier/src/transcript.rs`, `crates/stable_prover/keccak_gkr/src/{layer,product}.rs` and `doc/zk/recursion/protocol/src/response.rs`. Sections 2 to 5 and 7 are complete proofs. Section 6 is a complete reduction of the distance bound to four rank hypotheses, of which one (H-read) is proved here from the public certificate. Of the other three, H-real is proved in [section 33](33-realization.md), H-end in [section 34](34-endpoint-product-ranks.md), and H-prod in sections 34 and [36](36-graph-moment.md) (section 34, Section 7, and section 36, Theorem G), with codes that the tape decodes (see the open gaps at the end). Sections 33 and 36 are not yet reviewed independently; section 34 has had one review, whose corrections are applied. The numerical checks are in [scripts/quadratic_checks.py](scripts/quadratic_checks.py).

## 0. What this section proves

Fix the public statement, the placement of calls in the wrapper and an eligible ordered list `Λ` of 57 first query positions. Let `ω` be the independent uniform challenge tape together with the analysis side information (the public pairs and the pairs of fresh calls, Definition 1.3). Let `x` be the uniform vector of switch bits. Let `Lin(x)` be the whole linear disclosure of the view (Section 9) and let `Ret(x) ∈ E^921` be the retained quadratic coordinates of the twelve labels (Definition 3.2).

**Theorem Q.** Assume the imports listed at the end of this section. Let `good(ω)` be the event that `ω` passes the public tests of section 20 (W1, S, P when some position is high, G1 to G3), `short_ranks` of the prototype and its flag `c.ordinary` (`tape.rs`, which contains `position_check` and puts every draw of the tape outside `{0, 1}`, label 0's old pack point `τ_pack = chi[4..22]` included), avoids section 20's untested set (its 4.3, written `U` there), is nondegenerate (Definition 3.3), has the twelve readout minors and the last-rectangle minors of Section 7 nonzero, and avoids the untested exception `X_end` of section 34, 6.2 (an event of the tape and the analysis pairs). Assume the **pointwise** hypotheses H-real, H-end and H-prod(cover) of Section 6 at every good `ω`, and the **averaged** hypothesis H-prod(moment) of Section 6, a property of the law of `ω`. Then for every accepted child,

`E_ω [ 1_good(ω) · TV( (Lin(x), Ret(x)) , (Lin(x), U) ) ] ≤ 2^-181`,

where `x` is uniform and `U` is uniform on `E^921` independent of `x`. The bound does not depend on the child. On `good(ω)` the actual quadratic messages of all twelve labels are `Rec_ω(Lin(x), Ret(x))` for a public deterministic map `Rec_ω` (Proposition 3.4), so the simulator `Rec_ω(Lin_sim, U)` costs at most this distance plus the linear distance of ALG-1. The part of the failure of `good` that is not a public tape test is charged in distance: `Pr[τ ∉ N]` and the minors in Section 8 and X4, the probability of section 20's untested set (`< 2^-170`) there, and `Pr[X_end] < 2^-139.52` in section 34 (the term `rare` of Remark 8.1). Sections 33 and 34 prove H-real, H-end and H-prod(cover) on every good `ω` (H-prod(cover) with the descriptions of section 36 as codes, section 34, Proposition 7.1); H-prod(moment) is proved in section 36, Theorem 5.3, from section 34, Section 7. This `good` is section 34's `good_end`.

The proof is: exact reparametrization (Section 3), quadratic structure (Section 4), the character estimate (Section 5), the counting reduction (Section 6) and the certificate (Section 7). The quantity `2^-181` is a mean over tapes including the indicator of `good`, never a pointwise bound on a passing tape (Remark 8.2).

## 1. Setting and notation

**1.1 Fields.** `K = GF(2)[x]/(x^64+x^4+x^3+x+1)`, `E = K[y]/(y^3+y+1)`, `q = |E| = 2^192`. `Tr : E → F2` is the absolute trace. Every `F2`-linear functional on `E` is `z ↦ Tr(a z)` for a unique `a ∈ E` (nondegeneracy of the trace form). A **binary character** of a finite `F2`-space `Y` is a linear functional `t : Y → F2`. For `E`-spaces we always mean `F2`-linear functionals unless we say `E`-linear.

**1.2 The batch.** The reduction proves `2^22` permutation calls, `log_steps = 22`. A call is `(i, p)` with slot `i ∈ {0,1}^4` and pack `p ∈ {0,1}^18`, pack bits numbered `1` (lowest) to `18`. Each call has two segments `m ∈ {0,1}` of twelve rounds. There are twelve **labels** (layers) `l = 0,…,11`. Label `l` crosses round `12(m+1) − l` (1-based) of each segment (`verify_layer`, index `KECCAK_RC[depth·(segment+1) − step − 1]`). Write `b^l_m(j; i, p) ∈ F2`, `j < 1600`, for the chi input bits of that round, that is `L(a)` for the state `a` entering the round, `L` = pi∘rho∘theta. Positions are `j = z + 64·lane`, `along(j, k)` moves the lane `k` columns along its row (`keccak.rs`, `along`). Write `j⁺ᵏ = along(j,k)`.

**1.3 Switches.** The hint randomness relevant here is a vector `x ∈ X = F2^N` of switch bits. A dummy call reads one of two public inputs `u₀, u₁` according to one coordinate of `x`. A fresh call reads a uniform input `U`. For the analysis replace `U` by `U_{x_c}` with `U₀, U₁` independent uniform and `x_c` a fair bit; this has the same law, and `(U₀, U₁)` is side information of the analysis only. Private calls (the child verification) have inputs fixed by the child and no switch. The tape `τ` and the pairs form `ω`; `x` is uniform and independent of `ω` (import N1).

**1.4 Embedding.** `e_i ∈ F2[X]_{≤23}` is `RMFE_EMBED[i]`, `e_all = Σ_i e_i`, and `proj : F2[X]_{≤46} → F2^16` is `RMFE_PROJECT` (Annex C, Lemma `lem:rmfe`). Both extend `E`-linearly to coefficient vectors in `E^47`. Embedded arrays: `S^l_{m,p,j}(X) = Σ_i b^l_m(j;i,p) e_i(X)`.

**1.5 Multilinear notation.** `eq(r, b) = Π_k (r_k b_k + (1+r_k)(1+b_k))`. For a function `f` on a Boolean cube, `f̂` is its multilinear extension.

## 2. The messages of one label

All formulas below are read from `verify_layer` and `verify_keccak` in `crates/verifier/src/keccak.rs`, `sumcheck_round_poly` and `sumcheck` in `crates/verifier/src/transcript.rs`, and the honest prover `prove_layer`, `Sumcheck::round`, `prove_positions`, `position_round` in `crates/stable_prover/keccak_gkr/src/layer.rs` and `polynomial`, `chi` in `product.rs`. They agree with Annex C, sections `keccak:idea` and `keccak:layer`.

**Definition 2.1 (incoming claim).** Label `l` receives a claim `(c^l, μ^l ∈ E^16, r^l ∈ E^19, w^l ∈ E^1600)`, the 19 coordinates of `r^l` being the 18 pack bits then the segment bit. For `l = 0`: `μ^0_i = eq(τ_low, i)`, `r^0 = (τ_pack, r_seg)`, `w^0 = output_weights(c_w)` and `c^0 = c_st + eq(r_seg, 1)·X_out` (`verify_keccak`, `first`). For `l ≥ 0` the next claim is `μ^{l+1}_i = e_i(s^l)`, `r^{l+1} = ρ^l`, `w^{l+1} = L^T(w♭)` with `w♭_j = (eq_lane(lane) + β eq_lane(lane⁺⁴) + β² eq_lane(lane⁺³))·eq_z(z)`, and `c^{l+1} = t_0 + β t_1 + β² t_2` (`verify_layer`, step 5). The point, weights and `μ` are functions of the tape only.

**Definition 2.2 (messages).** At label `l` with this claim the prover sends, in order:

1. **Product polynomial.** `G^l ∈ E^47`, the coefficients of
   `G^l(X) = Σ_{p,m} eq(r^l,(p,m)) Σ_j w^l_j [ e_all(X)(S_{m,p,j}(X) + S_{m,p,j⁺²}(X)) + S_{m,p,j⁺¹}(X) S_{m,p,j⁺²}(X) ]`
   (`product.rs`, `chi = ones·(a+c) + b·c`). The verifier checks `⟨μ^l, proj(G^l)⟩ + ι^l·Σ_i μ^l_i = c^l` with the public iota term `ι^l`.
2. The verifier draws `t^l` and sets `s^l = layer_point(t^l) = (t²+t+x^61)·y^-1`, `μ'_i = e_i(s^l)`, `κ^l = e_all(s^l)`, `v_1 = G^l(s^l)`.
3. **Normalized rounds** `k = 1,…,19` (18 pack bits, then the segment). Put, for `u ∈ E^19`,
   `T^l_j(u) = Σ_{(p,m)} eq(u,(p,m)) Σ_i μ'_i b^l_m(j;i,p)` and `F^l(u) = Σ_j w^l_j [κ(T_j(u) + T_{j⁺²}(u)) + T_{j⁺¹}(u) T_{j⁺²}(u)]`.
   The honest cofactor is `h_k(X) = Σ_{β ∈ {0,1}^{19−k}} eq(r^l_{>k}, β) F^l(ρ_{<k}, X, β)`, of degree two. The wire carries `c₁, c₂` of `h_k = c₀ + c₁X + c₂X²`; the verifier sets `c₀ = v_k + r^l_k(c₁+c₂)`, draws `ρ_k` and sets `v_{k+1} = h_k(ρ_k)`. Here `v_k = (1+r^l_k)h_k(0) + r^l_k h_k(1)` for the honest prover, and `v_20 = F^l(ρ)`.
4. **Position rounds** `i = 1,…,11`. Let `T(j) = T^l_j(ρ)` for `j < 1600` and `0` on the padding `1600 ≤ j < 2048`; the three tables are `T^(k)(j) = T(j⁺ᵏ)` (zero on padding), and `W(j) = w^l_j` (zero on padding). Position bits are `z` (six, low) then the lane (five). The honest round polynomial is
   `P_i(X) = Σ_{β ∈ {0,1}^{11−i}} Ŵ(ξ_{<i}, X, β)·[κ(T̂^(0) + T̂^(2)) + T̂^(1) T̂^(2)](ξ_{<i}, X, β)`, of degree three.
   The wire carries `c₀, c₂, c₃`; the verifier sets `c₁ = v + c₂ + c₃`, draws `ξ_i` and continues with `P_i(ξ_i)`. The first incoming value is `v_20`.
5. **Terminal triple.** `t_k = T̂^(k)(ξ)`, `k = 0,1,2`; the verifier checks `Ŵ(ξ)(κ t_0 + (κ + t_1) t_2) = P_11(ξ_11)`, draws `β` and passes Definition 2.1.

Per label this is `47 + 2·19 + 3·11 + 3 = 121` scalars (`response.rs`, `LABEL`).

**Lemma 2.3.** For the honest prover the cofactors and round polynomials in Definition 2.2 are those sent by `Sumcheck::round` and `position_round`. *Proof.* `Sumcheck::round` sends the coefficients of the quadratic with values `zero, one, infinity` and updates `value = h(challenge)`; the normalized claim satisfies `(1+r)h(0) + r h(1) = value`, which with `v_1 = G(s)` and the Boolean values `T_j(p,m) = S_{m,p,j}(s)` is the stated recursion. `position_round` computes the coefficients of `Σ_{pairs} (w₀ + w₁X)·[κ(t₀) + (κ + t₁)t₂]` on the linear interpolants, which is the displayed `P_i`. The Lean modules `PackTrace.lean`, `PositionTrace.lean` and `LayerTrace.lean` prove the same recursions for `LeanVM.Prover.KeccakGkr.layerProve`. ∎

## 3. Retained coordinates and the reconstruction map

**Lemma 3.1 (embedding algebra).** Over `F2`: `proj(e_i e_k) = [i = k]·u_i` (unit vector `u_i`) for all `i, k`; the 120 products `e_i e_k`, `i < k`, span a space `W` of dimension 31; `W = ker proj` on `F2[X]_{≤46}`; and `W ⊕ span{e_i²}` is all of `F2[X]_{≤46}`. Consequently every `G ∈ E^47` decomposes uniquely as `G = Σ_i proj(G)_i e_i² + R` with `R ∈ W_E = W ⊗ E`. *Proof.* Finite computation on the constants of `keccak.rs`, done by `quadratic_checks.py` (run on h5): every product projects as stated, rank of the off-diagonal products is 31, with the squares 47, and `proj` has rank 16 on the 47 coefficients. Since `W ⊆ ker proj` and both have dimension 31, they are equal. The decomposition follows by applying `proj` to `G − Σ_i proj(G)_i e_i²`. ∎

**Definition 3.2 (retained coordinates).** Fix an `F2`-basis of `W`. At label `l`:

- `R^l = G^l − Σ_i π^l_i e_i² ∈ W_E ≅ E^31`, where `π^l = proj(G^l) ∈ E^16`.
- `a^l_1 = h_1(0)`.
- `(a^l_k, b^l_k) = (h_k(0), h_k(1))` for `k = 2,…,19` (pack bits 2 to 18 and the segment).
- For `i = 1,2,3`, the shifted coefficients `α^l_{i,1}, α^l_{i,2}, α^l_{i,3}` defined by `P_i(ξ_i + T) = P_i(ξ_i) + α_{i,1}T + α_{i,2}T² + α_{i,3}T³`. For `l = 0` omit `α^0_{i,1}`.

The **top part** is `V_l = (a^l_19, b^l_19, α^l_{1..3,·}) ∈ E^11` (`E^8` for `l = 0`). The **earlier part** is `Z_l = (R^l, a^l_1, (a^l_k, b^l_k)_{k=2..18}) ∈ E^66`. The retained vector is `Ret = (Z_0,…,Z_11, V_0,…,V_11) ∈ E^{792+129} = E^921`, of binary dimension `176832 ≤ cutBits = 192·12·77 = 177408`. Explicitly, in terms of the wire: `α_{i,1} = c₁ + ξ_i² c₃`, `α_{i,2} = c₂ + ξ_i c₃`, `α_{i,3} = c₃` (char 2), and `(a_k, b_k) = (c₀, c₀+c₁+c₂)` of `h_k`.

The **linear data of label `l`** used here are `π^l ∈ E^16` and `Y^l ∈ E^{25×8}`, `Y^l(lane, z') = T̂(ξ_1, ξ_2, ξ_3, z', lane)` for the 25 live lanes, where `z = z_low + 8z'`. ALG-1 supplies their law (Import I1).

**Definition 3.3 (nondegenerate tapes `N`).** For every label: `r^l_1 ≠ 0`; `ρ^l_k ∉ {0,1}` for `k = 1..19`. For label 0: `r^0_1 ≠ 1`. For label 0 and `i = 1,2,3`: `ξ^0_i ≠ 1/(1+d_{i−1})` where `d_j = x^{2^j} ∈ K` (`K(1<<(1<<j))`). These are `12·39 + 4 = 472` conditions (`ρ ∉ {0,1}` counting as two), each excluding at most two values of one independent uniform coordinate, so `Pr[τ ∉ N] ≤ 944/q < 2^-182`. (`endpoints.md` gives `12(2·19+1)/q`, counting one value per condition.)

The condition `r^0_1 ≠ 1` is section 36's: decoding a description of the even parity needs `1 + r^l_1 ≠ 0` (section 36, Lemmas 1.1 and 3.6). For `l ≥ 1`, `r^l_1 = ρ^{l−1}_1 ∉ {0,1}` already. It is not a new charge: `r^0_1` is the first old pack coordinate `τ_pack,1 = chi[4]` of the prototype's tape, a draw, and `Reader::draw` in `tape.rs` clears `c.ordinary` on any draw equal to 0 or 1, so the public test `c.ordinary`, part of `good`, rejects `r^0_1 ∈ {0,1}`. The same flag rejects every `ρ^l_k ∈ {0,1}`; charging `N` in distance is conservative. `N` does not constrain the other old pack coordinates of label 0, `τ_pack,k` for `k ≥ 2`; `c.ordinary` keeps them outside `{0,1}`, which section 34 needs (its 5.1 and Proposition 7.3).

**Lemma 3.4 (the first-label root).** At label 0 and `i ∈ {1,2,3}`, the weight table after `i−1` folds satisfies `Ŵ(ξ_{<i}, 1, β) = d_{i−1}·Ŵ(ξ_{<i}, 0, β)` for every `β`, padding included. Hence `P_i(X) = (1 + X(1+d_{i−1}))·P̃_i(X)` and `P_i(1/(1+d_{i−1})) = 0` for **every** content of the arrays. *Proof.* Every output window of `output_word_windows` starts and ends on a byte boundary in source and target, and bit `z` of a word has weight `x^{z+const}`, so in each pair of positions differing in bit `i−1` of `z` the odd weight is `x^{2^{i−1}}` times the even weight; this is preserved by the earlier folds, which act on lower bits. Lean: `output_weight_shift` (`PositionWeights.lean`) and `first_position_zeros` (`PositionRoots.lean`). Each summand of `P_i` carries the factor `Ŵ(ξ_{<i}, X, β) = (1+X(1+d))Ŵ(ξ_{<i},0,β)`. ∎

Note `d_{i−1} ≠ 1`, so the root `X₀ = 1/(1+d_{i−1})` exists, and in the translated variable it is `ρ_i = ξ_i + X₀`, nonzero on `N`.

**Proposition 3.5 (reconstruction).** For `τ ∈ N` there is a deterministic map `Rec_τ` taking, for each label, `(π^l, Y^l)` and the retained coordinates of Definition 3.2 to the 121 wire scalars of the label, such that on the honest values `Rec_τ` returns exactly the honest scalars. Concretely, per label:

1. `G = Σ_i π_i e_i² + R`, `v_1 = G(s)`.
2. From `Y` and the public weights folded by `ξ_1, ξ_2, ξ_3`, compute the three shifted tables after three folds (lane permutations of `Y`, zero on lanes 25 to 31), run rounds 4 to 11 forward with the actual challenges, obtain `c₀,c₂,c₃` of `P_4,…,P_11` and `t_0,t_1,t_2`, and the cut value `v^pos_4 = Σ_{β ∈ {0,1}^8} [Ŵ(κ(T̂^(0)+T̂^(2)) + T̂^(1)T̂^(2))](ξ_{≤3}, β)`.
3. For `i = 3,2,1`, given `v^pos_{i+1} = P_i(ξ_i)`: at label 0 set `α_{i,1} = (v^pos_{i+1} + α_{i,2}ρ_i² + α_{i,3}ρ_i³)/ρ_i`; set `P_i(X) = v^pos_{i+1} + Σ_e α_{i,e}(X+ξ_i)^e` and `v^pos_i = P_i(0) + P_i(1)`.
4. For `k = 19,…,2`, with `w_k = v_{k+1}` (`v_20 = v^pos_1`): `c₀ = a_k`, `c₂ = (w_k + (1+ρ_k)a_k + ρ_k b_k)/(ρ_k(1+ρ_k))`, `c₁ = a_k + b_k + c₂`, and `v_k = (1+r_k)a_k + r_k b_k`.
5. `b_1 = (v_1 + (1+r_1)a_1)/r_1`, then `h_1` from `(a_1, b_1, v_2)` as in step 4.
6. Emit the wire in the verifier's order.

*Proof.* Each step is an identity satisfied by the honest values. Step 1 is Lemma 3.1. Step 2: the arrays after three low folds are `Y` and its lane shifts, because `along` moves lanes only and commutes with folds of `z`; padding lanes are zero; `v^pos_4` is the honest incoming value of round 4 by the sumcheck identity (`PositionCut.lean`, `Live.lean`). Step 3: Taylor expansion at `ξ_i`, plus Lemma 3.4 at label 0 with `ρ_i ≠ 0`; the honest `P_i(0)+P_i(1)` is the honest incoming value. Step 4: a quadratic is determined by its values at the three distinct points `0, 1, ρ_k` (distinct on `N`), and the formulas are its interpolation; `v_k` is the normalized incoming value. Step 5 inverts `v_1 = (1+r_1)a_1 + r_1 b_1` with `r_1 ≠ 0`. By downward induction all intermediate values equal the honest ones. Lean: `Coordinates.read_pack`, `odd_weighted`, `pack_eval`, `first_wire`, `translate_eval`, `firstPower_root` (`Coordinates.lean`), `readLayer_emits` (`LayerScript.lean`), and `Coordinates.twelve` (`Twelve.lean`) for the exact twelve-label list of `layersProve col 18 (List.range' 0 12) c`, with `Emits.unique` for uniqueness. ∎

The Lean theorems cover the Lean prover `layersProve`. The equality with the Rust prover's bytes is a separate fact (Import I6).

**Corollary 3.6 (reduction to coordinates).** Let `Φ` be any deterministic map. If the real view is `Φ(ω, Lin(x), Rec_τ(Lin(x), Ret(x)), ζ)` and the simulated view is `Φ(ω, L', Rec_τ(L', U), ζ)` with `ζ` independent of `x`, then their distance is at most `TV((ω, Lin(x), Ret(x)), (ω, Lin(x), U)) + TV((ω, Lin(x)), (ω, L'))`. *Proof.* Triangle inequality through the hybrid `(ω, Lin(x), U)` and data processing. ∎

## 4. Quadratic structure in the switches

**Hypothesis A (affine calls; import from G).** (A1) For every call, its input depends on at most one coordinate of `x`. (A2) For every switch coordinate, the two inputs it selects form a public pair or a pair of fresh inputs, never combined with child data; hence the state differences `Δ(c)` do not depend on the child. Calls of the child have no switch.

**Lemma 4.1 (affine arrays).** Under A1, for fixed `ω`, every bit `b^l_m(j;c)` of every call `c` is an affine function of `x` over `F2`: `b(c)(x) = b₀(c) + x_{σ(c)}·Δ(c)` with `Δ(c) = b(u₁) − b(u₀)` the round state difference of the pair. Hence every entry of `T^l(u)` for fixed `u`, of `Y^l` and of `π^l` is an `F2`-affine map `X → E`. *Proof.* A function of one bit is affine in it. The arrays are `E`-linear combinations of bits with tape-dependent coefficients. `π^l_i` is a weighted sum of chi outputs of slot `i`, which are state bits of the next round. ∎

**Lemma 4.2 (quadratic coordinates and their polar form).** For fixed `ω`, each retained coordinate is a map `q : X → E` with `q(x) + q(x+h) = q(0) + q(h) + B(h, x)` for an `F2`-bilinear `B`. The polar `B` depends only on the tape, the public weights and the differences `Δ(c)`; it does not depend on the base states `b₀`, in particular not on the child. *Proof.* Each coordinate is an `E`-linear combination, with coefficients depending on `τ` only, of terms `A(x)A'(x)` and `A(x)` with `A, A'` affine (Lemma 4.1 and Definition 2.2; the shifted coefficients and endpoints are `E`-linear in the polynomial coefficients at fixed challenges). Write `A = A₀ + A₁`, `A₁` linear. Then `A A' = A₀A'₀ + (A₀A'₁ + A₁A'₀) + A₁A'₁`, and the polar of the last term is `A₁(h)A'₁(x) + A₁(x)A'₁(h)`, which involves only `A₁, A'₁`, i.e. the differences. The constant and linear terms do not change the polar. ∎

**Remark 4.3 (cross terms with the child).** A product of a private (child) entry `A₀` and a switched entry `A₁(x)` contributes `A₀A'₁(x)`, linear in `x` with a child-dependent coefficient. It goes into the linear term of `q`. Theorem 5.1 is insensitive to linear and constant terms, so these cross terms cost nothing. This is the precise reason the bound is uniform in the child: the polar form and the kernel of the disclosure (Lemma 9.1) depend on the differences only, and the child enters through `b₀` only.

**Lemma 4.4 (monotonicity).** Let `X' = X ⊕ X''`, `m'(x, 0) = m(x)` and `q'(x, 0) = q(x)` up to constants. Then for every character `t`, `polarRank(m', B', t) ≥ polarRank(m, B, t)`. *Proof.* `ker m ⊕ 0 ⊆ ker m'` and the rows of `h ∈ ker m ⊕ 0` restricted to columns `X ⊕ 0` are the original rows. ∎ Rank lower bounds may therefore be proved on any subset of switches, the others held at their base inputs.

**Lemma 4.5 (nonvanishing at the packing point).** `s = layer_point(t)` generates `E` over `F2` (Annex C, step 2), so its minimal polynomial has degree 192, and every nonzero polynomial over `F2` of degree below 192 is nonzero at `s`. In particular `e_i(s) ≠ 0`, `e_i(s)e_k(s) ≠ 0` and `κ = e_all(s) ≠ 0` (`e_all` is the nonzero constant `0xb1b9b1`) for every challenge `t`. ∎ No tape exclusion is needed for the slot scalars.

## 5. The character estimate

**Theorem 5.1 (asymmetric polar bound).** Let `X, C, Y` be finite `F2`-spaces, `m : X → C` linear, `q : X → Y` with `q(x) + q(x+h) = q(0) + q(h) + B(h,x)` for a bilinear `B`. For a character `t` of `Y` let `r(t)` be the rank of the linear map `ker m → X*`, `h ↦ (x ↦ t(B(h,x)))`; the second argument ranges over **all** of `X`. Then for `x` uniform on `X` and `U` uniform on `Y` independent of `x`,

`(2·TV((m(x), q(x)), (m(x), U)))² ≤ Σ_{t ≠ 0} 2^{-r(t)}`.

*Proof.* Let `χ_t(y) = (-1)^{t(y)}`. Condition on `m(x) = c`; then `x` is uniform on a coset `x₀ + ker m`. Write `p_c` for the conditional law of `q(x)` and `p̂_c(t) = E[χ_t(q(x)) | c]`. By Cauchy-Schwarz and Parseval on `Y`, `(2 TV(p_c, unif))² ≤ |Y| Σ_y (p_c(y) − 1/|Y|)² = Σ_{t≠0} p̂_c(t)²`. Averaging over `c` with Jensen, `(2 TV)² ≤ (E_c 2TV_c)² ≤ E_c (2TV_c)² ≤ Σ_{t≠0} E_c p̂_c(t)²`. Now `E_c p̂_c(t)² = E_x E_{h ∈ ker m} χ_t(q(x) + q(x+h)) = E_h χ_t(q(0) + q(h)) · E_x χ_t(B(h,x))`. The inner mean is `1` if `x ↦ t(B(h,x))` is zero and `0` otherwise. So `E_c p̂_c(t)² ≤ |{h ∈ ker m : row(h) = 0}| / |ker m| = 2^{-r(t)}`. ∎

Lean: `tv_fourier` (`Fourier.lean`) is exactly this statement, with `IsPolar q B` the hypothesis and `polarRank m B t` the rank; `tv_quadraticMap` is the special case `q = c + l + Q`. The hypotheses match one to one: `X` finite `F2`-module, `m` linear (need not be onto), `q` any map with the polar identity, `Y` finite. `Polar.lean`, `Bilinear.lean`, `Binary.lean` and `Quadratic.lean` are earlier forms of the same bound (binary outputs, explicit formulas) and are not used below.

**Corollary 5.2 (tape average).** If `Ω` carries a law `p`, `m, q, B` depend on `ω`, and `E_ω[1_good Σ_{t≠0} 2^{-r_ω(t)}] ≤ 2^-360`, then `E_ω[1_good TV_ω] ≤ 2^-181`. *Proof.* `TV_ω ≤ (1/2)(Σ 2^{-r})^{1/2}` pointwise and `E[√Z] ≤ √E[Z]`. Lean: `mean_tv_fourier` (`RankBudget.lean`). ∎

**Corollary 5.3 (side information).** If the real hint law is the mixture over the pairs in `ω` of the switch law, and the reference law is the same mixture of `(Lin(x), U)`, then the distance between the mixtures is at most the mean of the conditional distances. *Proof.* Convexity of total variation. ∎ The pairs appear in neither law's marginal on the view beyond what `Lin` already reveals, because the reference keeps the exact conditional law of `Lin` given the pairs and averages it.

## 6. The counting reduction

Apply Theorem 5.1 with `X` the switch space, `m = m_ω` the full linear disclosure of Section 9 (made linear by subtracting its value at `x = 0`), `Y_out = E^792 × Π_l V_l` and `q = Ret`. We must bound `E_ω[1_good Σ_{t≠0} 2^{-r(t)}]`. A character `t` of `Y_out` has **label coefficients** `t∘e_l ∈ V_l^*` (`e_l` the inclusion of the top part of label `l`), **endpoint coefficients** `a_k(t)` for blocks `k = 0..17` and **product coefficients**. By nondegeneracy of `Tr`, the restriction of `t` to one `E`-coordinate is `y ↦ Tr(a y)`, and `a ∈ E` is the coefficient. The blocks: for `k = 0..15`, block `k` is the 24 coefficients `(a, b)` at pack bit `k+2` in the twelve labels; block 16 is the twelve **left** endpoints `b_18 = h_18(1)`; block 17 the twelve **right** endpoints `a_18 = h_18(0)`. The product part is `(R^l, a^l_1)_l`, 32 field elements per label.

**Orientation.** The physical quarters are `R_0, R_1, L_0, L_1`, and round 18 folds pack bit 18, which is section 20's `P_17` (row bit 21). The cofactor's value at 0 is the right half and at 1 the left half. So the **left** half is pack bit 18 equal to **one** (quarters `L_0, L_1`, section 20's `P_17 = 1`), its endpoint is `b_18 = h_18(1)` (block 16), and the right endpoint is `a_18 = h_18(0)` (block 17). An earlier draft had "left = pack bit 18 equal to zero" and swapped the names of blocks 16 and 17; the definitions of `a_18, b_18` in Definition 3.2 are unchanged, only the labels left and right were wrong (section 34, 1.2; section 33, 1.1; section 50, Section 1). The Lean statements index the blocks by number only, so no constant changes: the instantiation of `EndpointMap` takes block 16 as the coefficients of `h_18(1)` and block 17 as those of `h_18(0)`.

**Hypotheses.** Let `left : P → X` index switch vectors supported on the left half (pack bit 18 equal to one: quarters `L_0, L_1`), and `col(l, i, z) ∈ P` for `l < 12`, `i < 16`, `z ∈ E`.

- **H-span.** `Y_out` is spanned by the earlier coordinates and the label inclusions. *Holds by construction* of `Y_out`.
- **H-read.** For each label `l` there are `E`-linear maps `y_l : E^376 → E^200` and `b_l : E^376 → V_l^16` with `rank_E (y_l, b_l) = 200 + 16 dim V_l`. *Proved on `good` in Section 7.*
- **H-real (joint realization; pointwise).** For every family `d_l ∈ ker y_l`, there is `h ∈ ker m` with `B(h, left(col(l,i,z))) = e_l(z·b_l(d_l)_i)` for all `l, i, z`, and `B(h, left(p)) ∈ Σ_l e_l(V_l)` for all `p`. *Proved in section 33 (Theorem R) on good tapes, with `P` the left switch vectors, `left` the inclusion and the columns of its Definition 2.4, given section 20's Theorem 5.1 (including test G3 and the completeness of its reading list) and H-read. The vector `h` can be taken on right dummy switches.*
- **H-end (endpoint tests; pointwise).** For every `t` with zero label coefficients and every block `k` whose higher blocks vanish, `endpointRank(k, |supp a_k(t)|) ≤ polarRank(t)` if `k = 17` and `≤ leftRank(t)` otherwise, with the table `endpointBounds` of `EndpointBounds.lean`. *Proved in section 34, Theorem E, on the good event there (the `good` above), with the table unchanged and the block map of section 34, 1.2. The untested part of the good event costs `2^-139.57`, charged in `rare`.*
- **H-prod(cover) (product cover; pointwise).** For the code sets `G` of H-prod(moment), every nonzero product-only mask `t` (zero label and endpoint coefficients) on a good `ω` has a code `x` with `emit_ω x = t` and `G.rank ω x ≤ leftRank(t) + 576` (`ProductCover`, `Earlier.lean`, whose map `emit` from codes to masks may depend on the tape). *Proved in section 34, Proposition 7.1, with the codes the label descriptions of section 36, Definition 3.3, `emit_ω` their decoding at the tape, and the rank of section 36, Definition 5.1: `Σ_p rank D_p(emit_ω x)` on good `ω` at a code valid at the tape, `2^40` otherwise. The codes are not the masks, because the price of a mask depends on the tape (section 36, Section 3.4).*
- **H-prod(moment) (code moments; averaged).** There are code sets `G : ProductClasses p D`: public codes at each price `j` with at most `2^productPrice j` codes, a rank function `rank(ω, x)`, and for every code the **mean over the law `p` of `ω`**, unconditional and including bad tapes, `mean_ω 2^{-rank(ω, x)} ≤ 2^{-(productPrice j + productSaving j)}` (`ProductClasses.moment`). In the intended instantiation `G` is `graphClasses` of `GraphMoment.lean`, whose hypotheses are `LabelPrices c` and `GraphEstimate(mean_ω 2^{-r(ω, x)}, g)` for every code of positive total price and every row `g` of `graphRows` in its band. This is a statement about the tape distribution, not about one `ω`, so it is not part of `good`. *Proved in sections 34 (Section 7) and 36 (Theorem G) on `good`, with codes that the tape decodes: `LabelPrices` is section 36, Theorem 3.4, and `GraphEstimate` its Theorem 5.3, from the factorization over packs and the sign means of section 34, Section 7, and the miss probabilities, hit table and integer rows of section 36.*

**Theorem 6.1.** Assume H-read, H-real, H-end and H-prod(cover) at every good `ω`, and H-prod(moment) for the law `p` of `ω`. Then `E_ω[1_good Σ_{t≠0} 2^{-r(t)}] < 2^-360`, hence `E_ω[1_good TV] ≤ 2^-181`.

*Proof.* This is `tv_certificate_tests` (`Earlier.lean`), whose hypotheses are, in order: `hE` (`|E| = 2^192`), `hl` (twelve labels), `hq` (Lemma 4.2, at every good `ω`), `hspan` (H-span with `base` the inclusion of `E^792`, at every good `ω`), `hr` (H-read with `read` the identity, at every good `ω`), `hj` (H-real, at every good `ω`), the code sets `G : ProductClasses p D` (H-prod(moment): its field `moment` is a mean over `p`, not a statement at one `ω`), `ht` (H-end, at every good `ω`) and `hc` (H-prod(cover): `ProductCover G w (emit w) …` at every good `w`, with `emit w` the decoding at the tape of `w`). The pointwise hypotheses are exactly those of the form `∀ w, good w → …`; the only averaged one is carried by `G`. The argument, for a reviewer, runs as follows.

1. *Responses.* H-read makes `(y_l, b_l)` onto, so every table `w ∈ V_l^16` is `b_l(d)` for some `d ∈ ker y_l` (`responses_of_readout`, `Ranks.lean`). With H-real this gives `LeftRectangle` (`rectangle_of_readout`, `LeftRectangle.lean`).
2. *Top rank.* If `t∘e_l ≠ 0`, pick `v` with `t(e_l(v)) ≠ 0`; the functions `z ↦ t(e_l(z c v))`, `c ∈ E`, are pairwise distinct and `F2`-linear in `c`, so they span 192 dimensions; with 16 columns this gives `3072` per active label (`rank_sixteen`).
3. *Classes.* Count masks of rank at most `u` by their active set `S` (`s = |S|`, necessarily `3072 s ≤ u`) and label coefficients (at most `2^{2112}` per label, `label_card_of_readout`). Within a class, subtract one member: differences have zero label coefficients, full rank at most `2u`, and left rank at most `2u − 3072 s`, because both masks contain the common `3072 s` left rows (`LeftRectangle.difference`). This is `LeftRectangle.count_le` and `EarlierFamily`.
4. *Endpoints.* Peel the blocks from `k = 17` down: within a fiber of fixed higher blocks, differences satisfy H-end, which bounds the support of the current block; the number of choices is `2^{endpointBits}` (`EndpointTests.count`, `EndpointCount.lean`).
5. *Products.* In a fiber with all endpoints fixed, differences to one representative are product masks; Markov on the code moments bounds their expected number (`ProductCover.count`, `ProductCount.lean`); below `v = 768` no representative is needed.
6. *Budget.* With `v = u − 1536 s` the per-class expected count is at most `(2^-470 + 1152·2^-410)·2^v` (`EarlierCountBound`, proved by `earlierCount_of_tests` from steps 4 and 5), summed over at most 91 classes, and `rank_sum_count` with tail at `cutBits + 450` gives `91(177408+451)(2^-470+1152·2^-410) + 2^-450 < 2^-360` (`cut_margin_le`). Recomputed exactly: the left side is below `2^-375`.
7. Corollary 5.2. ∎

All expectations include the indicator of `good` and are taken before any conditioning on public tests. The code ranks in H-prod are uncorrected ranks; their means in `ProductClasses.moment` are unconditional over `p`, which is why their failure needs no separate charge.

## 7. The response certificate and H-read

**7.1 The abstract maps.** Fix a label `l` and the 376 public pairs `(u₀^c, u₁^c)` of `list.rs` (`list::common()`), with state differences `Δ^c` at the round of label `l` in both segments. Remove from every call its pack scalar `eq(ρ^l_{≤18}, p)` and slot scalar `μ'_i`, which are nonzero on `N` and by Lemma 4.5. Define on `d ∈ E^376`:

- `y_l(d) = Σ_c d_c Y^l_0(Δ^c) ∈ E^200`, where `Y^l_0` is the scalar-free `Y` map: segment combination `(1+ρ_19)U + ρ_19 V` followed by three position folds;
- `b_l(d)_j = (B_1(Σ d_c Δ^c, Δ^{c_j}), …, B_{m_l}(Σ d_c Δ^c, Δ^{c_j})) ∈ V_l`, `j < 16`, where `c_0..c_15` are the first sixteen pairs and `B_1..B_{m_l}` are the scalar-free polar forms of the top coordinates of label `l`.

Every entry is a polynomial in the raw tape coordinates that label `l`'s top part reads: `ρ^l_19`, `ξ^l_1..ξ^l_3`, and through `w^l` the previous label's `ξ^{l−1}` and `β^{l−1}` (for `l = 0`, the seven word coordinates of `c_w`). It does not involve `t^l`, the pack challenges or the shape.

**7.2 What the checker computes.** `response.rs` builds a deterministic tape `τ₀` (`Tape::new`) for `Shape::new(2, 12)`, runs the stable prover on inputs placed in slots 0 and 1 of one pack, and for every pair `c`:

- for 80 continuations `s` (which redraw only the last eight position coins of each label and the six final slot coins, `Tape::continuation`), the difference of the three terminal scalars of label `l` between inputs `(u₁^c, 0)` and `(u₀^c, 0)`;
- for each `j < 16`, the four-proof mixed difference on `(u^c_·, u^{c_j}_·)` at continuation 0, decoded by the linear recurrences of `Tape::polar` into the segment endpoints and the retained shifted coefficients.

It requires `rank = 200 + 16 m_l` of the `376 × (240 + 16 m_l)` matrix of these observations (`m_0 = 8`, otherwise 11), and rank at least 58 for the last rectangle.

**Lemma 7.3 (factorization).** At `τ₀` the observation vector of pair `c` is `O_l·(y_l(u_c), b_l(u_c))`, `u_c` the unit vector, for a matrix `O_l` independent of `c`. *Proof.* (i) The terminal triple of label `l` is `E`-linear in the fully folded array, i.e. linear in `Y^l` with coefficients from the last eight coins; a continuation changes those coins but not `ρ^l_19, ξ^l_{1..3}` nor the arrays, so the 240 terminal differences are `O'_l Y^l(Δ^c)`. With slot 1 fixed at the zero input the difference is the switch difference times the common scalars. (ii) Each top coordinate is quadratic in the inputs (Lemma 4.2), so the mixed second difference of the four proofs is `B_k(Δ^c, Δ^{c_j})` times the common nonzero scalar product of slot and pack weights. `Tape::polar` decodes wire scalars by recurrences that are linear in the wire at fixed coins, and decoding commutes with taking differences. The polar block uses only continuation 0, so the weights `w^l` (which depend on the previous label's last coins) are those of `τ₀`. ∎

**Corollary 7.4.** If the observed rank is `200 + 16 m_l`, the abstract map `(y_l, b_l) : E^376 → E^200 × V_l^16` has rank `200 + 16 m_l` at `τ₀`, hence is onto. *Proof.* `rank(O_l M) ≤ rank M ≤ 200 + 16 m_l`. ∎ (For `l ≥ 1` this is full rank on the 376 pairs; for `l = 0` rank 328.) Lean: `onto_of_readout`, `response_rank`, `sixteen_responses` (`Responses.lean`).

**Lemma 7.5 (transfer to the actual tape).** Let `M_l(τ)` be the abstract matrix and `D_l` a nonzero minor of order `200 + 16 m_l` at `τ₀`. Each entry has total degree at most 24 in the raw tape coordinates, so `D_l` is a nonzero polynomial of degree at most `376·24`, and `Pr_τ[D_l(τ) = 0] ≤ 376·24/q`. *Proof of the degree bound.* `w^0` has degree 7 (`eq` over seven word coordinates); `w^{l+1}` has degree at most `6 + 5 + 2 = 13` in `ξ^l, β^l`; two further folds give 15. A scalar-free array entry has degree 0 (segment endpoints), at most `1 + 2 = 3` after the segment combination and two folds (rounds up to 3), at most 4 in `Y`. A polar entry of an endpoint has degree at most 13; a coefficient of `P_i` at most `15 + 3 + 3`, and the shift by `ξ_i` adds at most 3: at most 24. Nonvanishing at one point `τ₀ ∈ E^n` proves the polynomial nonzero; Schwartz-Zippel over independent uniform coordinates gives the bound. ∎ The notes use the cruder bound 1024 per entry, total degree `(12·376 + 12·58 + 3·78)·1024 < 2^23` including the last-rectangle and the three ALG-1 minors; both bounds are far below what is charged. The two-to-one map `t ↦ s` plays no role since the scalar-free entries do not involve `s`.

The same argument gives the last-rectangle minor of order 58 (the mixed difference of `G(s)` between the first and second lists equals, up to nonzero scalars, the old-segment polar `Σ_m eq(r^l_19, m) B^m_0` that appears in the right top endpoint; `certificate.md`, last paragraph of "Why the joint test is sufficient"). That minor feeds H-end at block 17, not H-read.

**Conclusion.** On `good` (which includes `D_l(τ) ≠ 0` for all twelve labels), H-read holds with `read` the identity, `y_l, b_l` as in 7.1. The charge is at most `12·376·24/q < 2^-174`, and with the notes' allowance for all minors and up to `2^20` scalar conditions of degree below `2^12`, `(2^25 + 2^32)/q < 2^-159` (`single.py`, `extra_rank`).

**Status of the certificate.** The run is Rust evidence on h3 (`certificate.md`), with no kernel bridge. Lemmas 7.3 to 7.5 are proved; the single fact "the 12 observed matrices at `τ₀` have the stated ranks" is a computation that must be reproduced or certified (GAP 4).

## 8. Numbers

All recomputed with exact rationals (`quadratic_checks.py`, and `single.py --narrow` rerun on h5 in a private directory).

| quantity | notes | recomputed |
| --- | --- | --- |
| retained field elements | `12·66 + 129` | 921 (`176832` bits, under `cutBits = 177408`) |
| off-diagonal embedding rank | 31 | 31, with squares 47, `ker proj` 31 |
| energy `E[1_good Σ 2^{-r}]` | `< 2^-360` | `< 2^-375` given H-real, H-end, H-prod |
| quadratic distance with indicator | `2^-181` (Lean) | `2^-181` |
| nondegenerate tapes | `12(2·19+1)/q` | `(12·39+4)·2/q < 2^-182` |
| readout and scalar exceptions | `< 2^-159` | `(2^25+2^32)/q < 2^-159` |
| one-trial algebra error | `< 2^-137` | `(algebra + extra)·5/4 ≈ 2^-138.1`, with `algebra ≈ 2^-138.43` |

**Remark 8.1 (what the `2^-137` contains).** In `budget.py` (flags of `low.py`) the one-trial algebra term is `2^-140` (opening comparison) `+ 2^-150` (arithmetic) `+ tree (≈2^-167) + 2^-169 + rare`, where `2^-169` is the call-switch distance of the older grouped comparison (`fresh_tv`, 4096 groups), and `rare ≈ 2^-139.02` collects untested exceptions, mainly the Markov and small-group charges of the pack-rank estimates (`small ≈ 2^-139.98`, `markov ≈ 2^-141.91`). With the single disclosure of Theorem 6.1 the call-switch term is `2^-181`, so the script is conservative for this term. The `2^-137` margin is dominated by terms outside this section (opening) and by the failure charges of the estimates behind H-end and H-prod. The `rare` term now has a derivation for the common placement: section 34, 6.2 (its inventory `X_end`) computes `2^-139.52` for H-end (`2^-139.57` alone) and H-prod (old pack weights `2^-144.35`, edge field test `2^-151.42`), which fits `rare ≈ 2^-139.02`. Section 36 closes H-prod with no further untested charge: its one tape condition `r^0_1 ≠ 1` is in `N` (Definition 3.3) and is also rejected by the public flag `c.ordinary`.

**Remark 8.2 (averaged versus pointwise).** The figure "`2^-158` on passing tapes" comes from `compressed-batch.md` (an older abstract batch, `2^12` disclosure groups, Markov with exception `2^-20`, giving `2^-159`). The current statement is an average including the indicator of `good`. A pointwise bound follows by Markov: outside tape probability `2^-k`, the energy is at most `2^{k−360}` and the distance at most `2^{(k−362)/2}`; for example `k = 20` gives `2^-171` outside `2^-20`. The downstream kernels need only the average: `fastCore` bounds `tv (K i) (L i)` of laws that include the tape, and `LowQueries.Retention` bounds `Σ_c mass(c)·tv(K c, L c)`.

## 9. Order of conditioning and uniformity in the child

**Lemma 9.1 (the disclosure).** Let `m_ω(x)` be the declared linear readings of section 20, Definition 1.9 (written `Ψ` there; not the map `Ψ` of Proposition 9.2), with each fresh call's column added: the label readings `π^l, Y^l`, the scalar `c_st`, the per-instance, hybrid, table and bus readings, the opening readings and the first opened symbols of `q_keccak` at the positions of `Λ`. After section 30's `H_3` no other datum of the view depends on `x` except through these and `Ret` (section 50, Section 3, given the condition `a_h ≠ z_h` for all eighteen pack coordinates in section 20's untested set). Its linear part and kernel depend only on `ω` and the differences, not on the child. *Proof.* As in Lemma 4.2, the child enters only through base states. ∎ A larger `m_ω` (for example all linear data of ALG-3) would still be valid but would make H-real harder; section 33 uses exactly this one. The disclosure depends on `Λ` through the opened symbols, so H-real and H-end are needed for each eligible `Λ` on its good tapes; the hash challenges are independent of `Λ` on the independent tape, but the kernel is not.

**Proposition 9.2 (order).** Write the real view as `(ω, Lin(x), Ret(x), Later)`. Suppose (Import I3) that the comparison of ALG-3 for `Later` holds conditionally on `(ω, Lin(x), Ret(x))`, with a simulator `Later_sim = Ψ(ω, Lin, Ret, ζ)` using coins `ζ` independent of `x`. Then the hybrids `H₀ = real`, `H₁ = (ω, Lin, Ret, Ψ(ω, Lin, Ret, ζ))`, `H₂ = (ω, Lin, U, Ψ(ω, Lin, U, ζ))`, `H₃ = (ω, L', U, Ψ(ω, L', U, ζ))` satisfy `TV(H₁, H₂) ≤ TV((ω, Lin, Ret), (ω, Lin, U))` by data processing. No step conditions on a later quantity that still carries the switch randomness of `Ret`: step `H₁ → H₂` sees only `(ω, Lin(x), Ret(x))` and independent coins. ∎ The order is: the quadratic coordinates first, given the actual linear readings (`H₁ → H₂`, cost Theorem Q), then the linear readings (`H₂ → H₃`, exact on passing tapes outside section 20's untested set, section 20, Corollary 7.1). The reverse order is not valid, since the linear readings are not uniform given the actual `Ret`. In section 30's Definition 13.1 these two steps are `H_4` and `H_5`, and `H₁` here is section 30's `H_3`. If some later component is a nonlinear function of `x` not determined by `(Lin, Ret, ζ)`, such as a product in the bus that shares switch bits with the hash calls, it must instead be added to `q` in Theorem 5.1, which changes `Y_out` and the counts. This is an interface condition for ALG-3 (Import I3).

**Proposition 9.3 (uniformity in the child).** Every quantity in Theorems 5.1 and 6.1 (polar forms, kernels, ranks, the good event, the reconstruction exceptions) is a function of `ω`, `Λ`, the public placement and the differences. Under A2 none depends on the child, so the bound of Theorem Q holds for every accepted child with the same `good`. The child contributes the translate `b₀` of the arrays, which shifts `Lin` (handled by ALG-1) and adds constant and linear terms to `Ret` (Remark 4.3). ∎

**Selection.** The private retry test must be a function of `ω` and public data only (Import I2). If it read the actual fresh inputs `U_{x_c}` it would bias `x` given `ω`, and Theorem 5.1 would not apply.

## Lean coverage

| module | paper statement | hypotheses left to instantiate |
| --- | --- | --- |
| `Fourier.lean` (`tv_fourier`, `tv_quadraticMap`) | Theorem 5.1 | `IsPolar` (Lemma 4.2) |
| `Quadratic.lean`, `Polar.lean`, `Bilinear.lean`, `Binary.lean` | earlier forms of Theorem 5.1 | not used |
| `RankBudget.lean` (`mean_tv_fourier`, `cut_rank_sum`, `cut_margin_le`) | Corollary 5.2, step 6 of Theorem 6.1 | none (arithmetic) |
| `Ranks.lean`, `LeftRectangle.lean` | steps 1 to 3 of Theorem 6.1 | H-read, H-real. H-real: section 33; the Lean instantiation needs Theorem 5.1 of section 20 stated for arbitrary layer data maps (its Remark 5.4), then applied with `λ'_t = (Y_t, b_(t−1))` |
| `Responses.lean` | Corollary 7.4 | the factorization of Lemma 7.3 and the observed rank |
| `MaskCount.lean`, `Certificate.lean` (`tv_certificate_376`) | step 3 and assembly of Theorem 6.1 | `EarlierCountBound` |
| `EndpointBounds.lean`, `EndpointCount.lean` | step 4 | H-end (`EndpointTests`): the block map of section 34, 1.2 (block 16 the coefficients of `h_18(1)`, block 17 those of `h_18(0)`); H-end proved there; no constant changes |
| `ProductCount.lean`, `GraphMoment.lean`, `GraphTable.lean`, `GraphPrices.lean` | step 5 | H-prod(cover) (`ProductCover`, pointwise; section 34, Proposition 7.1) and H-prod(moment) (`ProductClasses` from `graphClasses`: `GraphEstimate` on means over the tape law and `LabelPrices`; section 36, Theorems 3.4 and 5.3, with `D l` the descriptions of its Definition 3.3, `emit` the tape's decoding and the rank of its Definition 5.1); no constant changes |
| `Earlier.lean` (`tv_certificate_tests`) | Theorem 6.1 | `hj`, `ht`, `hc`, `hr`, `hq`, `hspan` (each at every good `ω`) and the averaged code sets `G`, as listed in Section 6 |
| `Coordinates.lean`, `Recover.lean`, `Twelve.lean` (with `LayerScript`, `PackTrace`, `PositionTrace`, `PositionWeights`, `PositionRoots`, `PositionCut`, `Live`) | Proposition 3.5, Lemma 3.4 | nondegeneracy (Definition 3.3); the law of the coordinates is not addressed there |
| `Probes.lean`, `Pencil.lean`, `Narrow.lean`, `Compression.lean` | low-rank probing and grouped disclosures of older variants | not used by the 376-pair argument |

No Lean module connects `Ret` of Definition 3.2, as computed from `layersProve`, to the abstract `q`, `m`, `B` of `tv_certificate_tests`; that instantiation (Lemmas 4.1 and 4.2 for the executable prover) is part of the Lean work, together with the instantiation of `good` by the tests of sections 20, 21 and 34.

## Exports

- **X1 (reparametrization).** Definition 3.2, Definition 3.3 and Proposition 3.5: for `τ ∈ N` the 121 scalars of each of the twelve labels are `Rec_τ(π, Y, Ret)`, exactly for the honest prover (Lean `Coordinates.twelve`).
- **X2 (quadratic comparison).** Theorem Q: `E_ω[1_good·TV((Lin, Ret), (Lin, U))] ≤ 2^-181`, `U` uniform on `E^921`, for every accepted child and every eligible `Λ`, under the imports, the pointwise H-real, H-end, H-prod(cover) on `good` and the averaged H-prod(moment). `good` includes the tests of section 20, the flag `c.ordinary`, section 20's untested set `U` and the exception `X_end` of section 34; it is section 34's `good_end`.
- **X3 (sampler).** The reference law for the quadratic part: `Ret` independent uniform on `E^921` (129 top entries, 31 residual entries, one first endpoint and 34 endpoints per label), reconstructed by `Rec_τ`.
- **X4 (charges).** `Pr[τ ∉ N] < 2^-182`; readout minors and scalar exceptions `< 2^-159` (charged in distance before dividing by any pass rate).
- **X5 (interface).** Lemmas 4.2, 4.4, 9.1 and Proposition 9.2 for use by ALG-1 and ALG-3.

## Imports

- **I1 (ALG-1, `20-hash-linear.md`).** For each eligible `Λ` and good `ω`, the exact affine law of `Lin(x)` including all `π^l ∈ E^16` and `Y^l ∈ E^200`, the scalar before the layers and the opening data, with a public sampler `L'` and its distance; and the statement that `m_ω` is the complete linear disclosure of the view (section 50, Section 3, with `m_ω` the declared readings of section 20 and the fresh-call columns, Lemma 9.1).
- **I2 (N, native layer).** `x` uniform and independent of `ω`; the tape coordinates read here are independent uniform elements of `E`; the selection event is a function of `ω` and public data.
- **I3 (ALG-3).** Every later component is `Ψ(ω, Lin, Ret, ζ)` in the sense of Proposition 9.2, or is added to the quadratic map.
- **I4 (G, guest layer).** Hypothesis A (A1, A2); the placement: which positions hold the 376 pairs and their copies (2320 left, 2896 right, 208 bus sets), the fresh calls used by the pack and product estimates, and the private interval in packs 1792 to 2047 of `R₁`.
- **I5 (joint with ALG-1).** H-real, proved in section 33 from section 20, Theorem 5.1 (its Remark 5.4) and H-read.
- **I7 (section 34).** H-end (Theorem E), H-prod(cover) (Proposition 7.1), the sign means and the edge field test behind H-prod(moment) (Section 7) and the inventory of `X_end` (6.2).
- **I8 (section 36).** H-prod(moment) (Theorem G): the descriptions as codes (Definition 3.3), `LabelPrices` (Theorem 3.4), the rank (Definition 5.1) and `GraphEstimate` (Theorem 5.3).
- **I9 (prototype).** The flag `c.ordinary` of `tape.rs` is false whenever a draw of the tape is 0 or 1, and `check` of `profiles/joint.rs` rejects a tape without it.
- **I6.** The Rust stable prover emits the same scalars as `layersProve` (`bench/tests/identical_proofs.rs` relates the two Rust trees; the Lean to Rust link is the existing differential testing, not a proof).

## Open gaps

Ranked by importance. Judgments: "routine" means likely true with known techniques, "real work" means a new proof is needed, "doubtful" means I see a concrete risk.

1. **GAP 1, H-real: closed in section 33**, conditional on section 20's Theorem 5.1 (with test G3 and the completeness of its reading list, which section 50, Section 3 settles given the condition `a_h ≠ z_h` for all eighteen pack coordinates) and on H-read. The left condition holds for every right vector (section 33, Lemma 2.2). Not yet reviewed.
2. **GAP 2, H-end: closed in section 34** (Theorem E), for the common placement with the table of `EndpointBounds.lean` unchanged and the block map of section 34, 1.2. Its untested part `X_end` (H-end alone `2^-139.57`) is derived there and charged in `rare`. Reviewed once; the corrections are applied in section 34.
3. **GAP 3, H-prod: closed in sections 34 and 36.** H-prod(cover), the factorization over packs, the sign means and the edge field test are proved in section 34, Section 7; the extremal miss probabilities of colorings (a shifting lemma), `LabelPrices` with the `hits` table and the derivation of `graphRows` from `shared.py` in section 36 (Theorems 2.4, 2.6, 3.4, 3.7, 4.3), which also assembles H-prod(moment) (Theorem 5.3). The codes are descriptions decoded by the tape, and `N` gains `r^0_1 ≠ 1` (Definition 3.3). Section 36 is not yet reviewed independently.
4. **GAP 4, certificate reproduction (routine, heavy).** The twelve rank facts at `τ₀` are a Rust computation without a kernel bridge. Closing it needs a rerun with the minors' index sets recorded, and ideally a check of the abstract matrices of 7.1 (not the prover) at `τ₀` in Lean; a `376 × 376` determinant over `E` is likely too heavy for the kernel, so an exported inverse checked by multiplication is the realistic route.
5. **GAP 5, Hypothesis A: resolved** (section 50, Section 4(a)): every switch row reads its own window cells and a background agreeing on both members, fresh rows read fresh cells, order pairs target only fresh rows, private rows read only child cells.
6. **GAP 6, ALG-3 interface: resolved conditional on section 30** (section 50, Sections 3 and 4(b)): every bus, count and memory quantity sharing switch bits with the hash calls is removed in section 30's `H_1` to `H_3` with all call cells revealed, given section 30's [C] statements and Lemma 8.5 there in its joint form.
7. **GAP 7, the good-event probability: closed** by section 34, 6.2 (`2^-139.52`, inside `rare ≈ 2^-139.02`, for H-end and H-prod). Section 36 adds no untested charge: `r^0_1 ≠ 1` is in `N` and is rejected by `c.ordinary`.

## Differences from the notes

- **Exact message formulas.** The notes describe the coordinates in words. Section 2 states the cofactors `h_k`, the position polynomials `P_i` and the verifier recurrences from the code, and Proposition 3.5 gives the reconstruction in closed form.
- **No exclusion for slot scalars.** Lemma 4.5 shows that `e_i(s)`, their products and `κ` never vanish, because `s` generates `E`; the notes charge these as tape exceptions.
- **Sharper degrees.** Lemma 7.5 bounds each abstract entry by degree 24, against 1024 in `certificate.md`. Both suffice; the charge here keeps the notes' cruder total.
- **What "rank `200+16m`" means.** `certificate.md` speaks of "full row rank on 376 columns". The checker tests the rank of a `376 × (240+16m)` observation matrix; for label 0 the target is 328, not 376. The conclusion needed is surjectivity of `(y_l, b_l)` (Corollary 7.4), which holds in both cases.
- **The polar block is at one tape.** Lemma 7.3 makes explicit that the response block must use a single continuation because the weights of label `l` depend on the previous label's last coins, which the continuations change; the code does this.
- **Averaged bound.** The figure `2^-158` per passing tape belongs to the superseded batch. The current result is the averaged `2^-181` (Remark 8.2), and `budget.py` still charges the older `2^-169`, which is conservative.
- **Child uniformity made explicit.** Remark 4.3 and Hypothesis A2 state the condition under which hidden cross terms are harmless; the notes assume it implicitly.
- **Dependence on `Λ`.** Lemma 9.1 notes that the disclosure kernel depends on the query list, so the rank hypotheses are needed per eligible list.
- **Orientation.** The left half is pack bit 18 equal to one (quarters `L_0, L_1`, `low.md`); the left endpoint at the last pack bit is `b_18 = h_18(1)` (block 16) and the right one `a_18 = h_18(0)` (block 17). An earlier draft of this section had both the other way.
- **A tape condition and the public flag.** `N` contains `r^0_1 ≠ 1`, which decoding an even description needs and the notes use implicitly. The good event names the prototype's flag `c.ordinary`, which the notes leave inside `check`; it keeps label 0's old pack coordinates outside `{0, 1}`.
- **Pointwise and averaged hypotheses.** `good` contains only events of one `ω` and the hypotheses that hold at one `ω`; H-prod's code moments are means over the law of `ω` and are stated outside `good`, as in `tv_certificate_tests`.
