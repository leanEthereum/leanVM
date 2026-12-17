# 31. Unused memory: the passive comparison and unopened leaves

**Status: consolidated draft, not yet independently reviewed.** This section closes GAP 1 (Proposition 11.3 of [section 30](30-tables-openings.md), the passive comparison) and GAP 2 (Proposition 15.2, guessing an unopened first-tree leaf), and settles the zero event that the [interface check](50-interfaces.md) raised for the native layer. Tags as in section 30: **[P]** complete here, **[C]** complete modulo a cited public certificate. Every constant is recomputed by [`scripts/unused_memory.py`](scripts/unused_memory.py) (`python3 -I unused_memory.py`, run on h3, 53 checks pass): part A by exact enumeration, part B by drawing random challenges in the real fields `K`, `E` and recomputing the lane sumcheck coefficients by brute force over the 64 lanes.

**Results.** Proposition 31.11 proves the passive comparison at distance below `2^-163.4`, inside the charge `2^-140`, for every eligible list of the fast, low and mixed rules, with one linear determination only, `α(M)` (the notes' second determination `α(Y_ζ)` does not occur in the single placement, Remark 31.12). Proposition 31.13 proves the guessing bound `2^-268.9` per unopened position outside an event `Ω_0` of probability at most `84/q < 2^-185.6` that concerns block 0 alone, so the native guessing step costs below `2^-182.7` in total. A global zero event over all passive leaves would cost `2^-165.06`, above the low route's `2^-170`; the proof below does not use it.

## 1. Setting

**Definition 31.1 (fields, characters, split coordinates).** `K`, `E`, `q = 2^192`, `k = 2^64`, `Tr`, `ψ` as in section 30, Definition 2.1. `σ` is the generator `x ↦ x^k` of `Gal(E/K)`, and for `x ∈ E` we write `x^ρ = σ^ρ(x)`, `ρ = 0, 1, 2`. Every additive character of `E` is `x ↦ ψ(θ x)` for a unique `θ ∈ E`, and of `K` similarly. *Split coordinates*: `E ⊗_K \bar K ≅ \bar K^3`, `x ↦ (x^0, x^1, x^2)`. A `K`-subspace of `E^n` and its extension to `\bar K^{3n}` have the same dimension, and a `K`-linear map is invertible iff its extension is. Multiplication by `e ∈ E` acts on split coordinates as `diag(e^0, e^1, e^2)`.

**Definition 31.2 (passive words and leaves).** Memory has eight sectors `v = 0, …, 7` of `L = 2^24` cells; limb `l ∈ {0,1,2}` of cell `vL + i` is `C_{v,l}(i) ∈ K`, committed on lane `8(l+2) + v` at index `i` (section 30, Definition 2.6). The *passive region* is `{(v, i) : 3 ≤ v ≤ 7} ∪ {(v, i) : v ∈ {1, 2}, i < 2^20}`; its words are independent uniform elements of `K^3`, never accessed, independent of the child, the other hints and the tape (section 40, imported as I1). The *prefix* is `i < 2^20`, where all seven sectors `1, …, 7` are passive; elsewhere only `3, …, 7` are. An unaccessed cell has the same push and pull leaf (`bus.rs:186-206`: push count `1`, pull count the committed final count, which is `1` for an untouched cell), `X_v(i) = β + w_0 SEP_MEM + w_1 g_index + w_2 + Σ_l α_l C_{v,l}(i)`, where `α = (w_3, w_4, w_5)` are the fingerprint coefficients (written `a` in section 30; here `a` is avoided because `c_v` below are sector weights). If `α` is a `K`-basis of `E` (test `M1`), `X_v(i)` is uniform on `E` given the tape. Index `i` has *block* `m = ⌊i/8⌋`, *child* `i mod 4` and *row bit* bit 2 of `i`. A *run* is an aligned set of 128 consecutive blocks (1024 indices); run 0 holds block 0.

**Definition 31.3 (challenges and weights).** `t_0, …, t_5` are the WHIR level-0 lane challenges; `c_v = e(t[0..3], v)` (sector weights) and `b = (e(t[3..6], h))_{h=2,3,4}` (limb weights). `ζ` is the bus GKR point; `ζ[2..24]` are the challenges of the first 22 rounds of the leaf step, so the first fold of the leaf step is at `τ = ζ_2` and the second at `τ' = ζ_3`; `s = τ/(1+τ)`, `s' = τ'/(1+τ')`, `S = diag(s^ρ)`, `S' = diag(s'^ρ)`. `z` is the first OOD point, `r_ζ = ζ[24..27]`, `r_z = z[24..27]`, `π` the public-input challenge. `ρ_b` is the stacked batching challenge.

**Definition 31.4 (the data).** Fix all data outside the passive words (child, all other hints, tape): this is `N`. In the honest transcript the passive words enter:

- *linearly*, through `D = (G, the 57·18 opened symbols of sectors 1 to 6 of the three limbs, M = (m_0, m_1, m_2), v_ood, the eleven lane scalars)`, where `G(i) = Σ_lane e(t, lane) S_lane(i)` is the folded word and the eleven scalars are `P_j = q_j(0)` (`j = 0, …, 5`) and `Q_j = claim_j = q_{j-1}(t_{j-1})` (`j = 1, …, 5`) of the six lane rounds (section 30, Lemma 12.1); `D` is an affine function of the passive leaves with public linear part given `N` and the tape;
- *through the bus*: for each GKR step with child size `s < L/4`, the free values of section 30, Lemma 7.2 (two top coefficients `Q^{(s)}_j` of each round cofactor and the endpoints), the arrays `F_s` of each sector, and the products of size `≥ L/4`.

Sector 7's opened symbols are omitted because they are determined by `G` and the other lane symbols (section 30, Proposition 12.3). Every other datum of the transcript is a function of `N`, `D` and the bus data (section 30, Proposition 4.2).

## 2. One position: the test space and the folded word

**Definition 31.5.** At one index `i` a test of the seven fingerprints `X_1(i), …, X_7(i)` is a vector `θ ∈ T := E^7` (character `ψ(Σ_v θ_v X_v(i))`); `T` has `K`-dimension 21. A `K`-linear functional `Σ_{v,l} λ_{v,l} C_{v,l}(i)` (`λ ∈ K^{21}`) is the test `θ` with `Tr_{E/K}(θ_v α_l) = λ_{v,l}`, uniquely since `α` is a basis. With `𝔄 = (α_l^ρ)_{l,ρ}`, split coordinates give `θ_v^{split} = 𝔄^{-1} λ_v`. For `κ ∈ E^3` and a sector vector `Γ ∈ E^7` the functional `Tr_{E/K}(Γ_v Σ_l κ_l C_{v,l}(i))` has split test vector `Σ_ρ Γ^ρ ⊗ 𝔄^{-1}κ^ρ` (sector index `⊗` component index). Put `c^ρ = (c_v^ρ)_{v=1..7}`, `e_ρ = 𝔄^{-1} b^ρ`, and

- `H = {Γ(g) : g ∈ E}`, where `Γ(g)` is the test of `ψ(g G(i))` restricted to passive leaves, `Γ(g)^{split} = Σ_ρ g^ρ c^ρ ⊗ e_ρ`;
- `𝒴 = {y(κ) : κ ∈ E^3}`, the tests of `Tr(Σ_l κ_l Σ_v c_v C_{v,l}(i))`, `y(κ)^{split} = Σ_ρ c^ρ ⊗ 𝔄^{-1}κ^ρ`. So `H = {y(g b)} ⊂ 𝒴`, `S𝒴 = 𝒴`, `S'𝒴 = 𝒴`.

**Lemma 31.6 [C] (one position).** On a tape passing `M1` to `M5` (section 31.10):

1. `Γ` is injective, `H ∩ SH = 0`, and `g ↦ ` (two-index choice) `(g_0, g_1) ↦ SΓ(g_0) + Γ(g_1)` is a `K`-isomorphism `E^2 → H ⊕ SH`.
2. Every nonzero element of `H ⊕ SH` has at most one zero sector; the projection of `H` to sector 7 is bijective.
3. Every nonzero element of `𝒴` has at most two zero sectors.
4. `y(κ) ∈ H` iff `κ ∈ E b`. For `ρ` fixed and `κ ∈ E^3`: `𝔄^{-1}κ^ρ ∈ \bar K δ_ρ` iff `κ ∈ E α`, and `𝔄^{-1}κ^ρ ∈ \bar K e_ρ` iff `κ ∈ E b`.
5. For `w ∈ K` the space `{V ∈ T : (w+S)V ∈ H ⊕ SH, V_7 = 0}` has `K`-dimension 3; without the condition `V_7 = 0` it has dimension 6.

*Proof.* (1) `Γ(g) = 0` forces `g^ρ e_ρ = 0`, and `e_ρ ≠ 0`. By `M3` every entry of every `e_ρ` is nonzero, so `e_ρ` is not an eigenvector of the diagonal `S` (its eigenvalues are distinct since `s` has degree three over `K`, `M3`), so `e_ρ, Se_ρ` are independent and `H ⊕ SH = Σ_ρ c^ρ ⊗ span(e_ρ, Se_ρ)` has dimension 6 because the `c^ρ` are independent (`M5`). (2) `M4` says the projection of `H ⊕ SH` to any two sectors is injective, so a nonzero element cannot vanish on two sectors. `Γ(g)_7 = 0` forces `g^ρ c_7^ρ = 0` with `c_7 = t_0 t_1 t_2 ≠ 0`. (3) An element `Σ_ρ c^ρ ⊗ x_ρ` vanishing on sectors `v_1, v_2, v_3` gives, in each component, `Σ_ρ c_{v_j}^ρ x_ρ = 0` for three rows of the `7 × 3` matrix `(c_v^ρ)`, which are independent by `M5`, so all `x_ρ = 0`. (4) `y(κ) = Γ(g)` iff `𝔄^{-1}κ^ρ = g^ρ e_ρ = 𝔄^{-1}(g b)^ρ` for all `ρ` (the `c^ρ` are independent). `𝔄 δ_ρ = α^ρ`, so `𝔄^{-1}κ^ρ = λ δ_ρ` iff `κ^ρ = λ α^ρ`; applying `σ^{-ρ}` and comparing a coordinate where `α` is nonzero gives `κ ∈ E α`; the same with `b`. (5) `w + S` is invertible (`w ∈ K`, `s^ρ ∉ K`). `(w+S)^{-1}(H ⊕ SH)` has dimension 6 and contains `H` (since `(w+S)H = wH + SH`), and `H` maps bijectively to sector 7 by (2), so the restriction to `V_7 = 0` has dimension 3. Part B of the script checks (1), (2), (3), (5) on two random tapes; `M1` to `M5` are the public tests that certify them on the actual tape. ∎

## 3. The pair lemma

**Lemma 31.7 [P] (pair structure).** Let `x_{0,c}, x_{1,c}` (`c = 0..3`) be independent uniform on `E^*`, `τ ∉ {0,1}`, `f(r) = (1+τ) + τ r`, `Y_c = (1+τ)x_{0,c} + τ x_{1,c}`, `p_j = Π_c x_{j,c}`, and condition on all `Y_c ≠ 0`. With `r_c = x_{1,c}/x_{0,c}`: `(Y, r)` is uniform on `(E^*)^4 × (E^* ∖ {r_f})^4` with `r_f = (1+τ)/τ`; `x_{0,c} = Y_c/f(r_c)`, `x_{1,c} = r_c Y_c/f(r_c)`; and `(p_0, p_1, Y) ↔ (Y, Σ, Δ)` with `Σ = Π r_c = p_1/p_0`, `Δ = Π f(r_c) = Π Y_c/p_0`. Given `(p_0, p_1, Y)`, `r` has the law of `r` conditioned on `(Σ, Δ)`, independent of `Y`. Moreover `(p_0, p_1, Y)` is within `(1/2)(q-1)q^2/(q-2)^4 < 1/q` of uniform on `(E^*)^6`.

*Proof.* `(x_0, x_1) ↦ (Y, r)` is a bijection from `{(x_0,x_1) ∈ (E^*)^2 : Y ≠ 0}` onto `E^* × (E^* ∖ {r_f})`, with the stated inverse. The products are as stated, so `(Σ, Δ)` is a function of `r` alone, independent of `Y`. For the last claim, Lemma 3.1 of section 30 on `(E^*)^2` with multiplicative characters `(χ, η) ≠ 1`: `E χ(Σ)η(Δ) = (Σ_{r ∉ {0, r_f}} χ(r) η(f(r)) / (q-2))^4`, and the inner sum is `η(τ) Σ_r χ(r) η(r + r_f)` of modulus at most `√q` (section 30, Lemma 3.5(1)). Then `(Y, Σ, Δ) ↦ (p_0, p_1, Y)` is a bijection of `(E^*)^6`. ∎

**Lemma 31.8 [P] (local table).** In Lemma 31.7 add the quartic `h(X) = Π_c((1+X) x_{0,c} + X x_{1,c})` and a test `ψ(Σ_c (θ_{0,c} x_{0,c} + θ_{1,c} x_{1,c}) + κ_3 h^{[3]} + κ_4 h^{[4]})` (`h^{[k]}` the coefficient of `X^k`). Call `c` *active* if `θ_{1,c} ≠ s θ_{0,c}`, `a` the number of active `c`. Then `E_{p,Y} |E[test | p_0, p_1, Y]|^2` is at most `(8/q)^{min(a,2)}` if `(κ_3, κ_4) = 0`, and at most `32/q` if `a ≤ 1`, `2 q^{-3/2}` if `a ≥ 2`, when `(κ_3,κ_4) ≠ 0`.

*Proof.* The mean square equals `E ψ(T(r,Y) - T(r',Y))` where `r, r'` are two independent draws with the same `(Σ, Δ)` and `Y` is independent uniform `(E^*)^4` (Lemma 31.7), which is at most `E_{r,r'} |E_Y ψ(Σ_c B_c Y_c + A Π_c Y_c)|`, with `B_c = (θ_{0,c} + θ_{1,c} r_c)/f(r_c) - (θ_{0,c} + θ_{1,c} r'_c)/f(r'_c)` and `A = (κ_3 Δh^{[3]} + κ_4 Δh^{[4]})/Δ` where `Δh^{[k]} = e_k(1+r) - e_k(1+r')` (since `h(X) = (ΠY_c/Δ) Π_c(1 + X(1+r_c))`). The Möbius map `r ↦ (θ_0 + θ_1 r)/f(r)` is constant iff `θ_0 τ = θ_1(1+τ)`, that is iff `c` is inactive, and injective otherwise; so `B_c = 0` for inactive `c` and, for active `c`, iff `r_c = r'_c`. With `n` nonzero `B_c`: if `A = 0` the inner mean is `(-1/(q-1))^n`; if `A ≠ 0` and `n < 4`, averaging first over a `Y_c` with `B_c = 0` gives modulus at most `(q-1)^{-1-n}`; if `A ≠ 0`, `n = 4`, expanding `ψ(A P) = (q-1)^{-1} Σ_χ \bar χ(P) G(χ, A)` and using `|G| ≤ √q` gives at most `(q-1)(√q/(q-1))^5 < 1.01 q^{-3/2}`. Collisions: given `(Σ, Δ)` and one coordinate `r_1 = u`, and one more coordinate, the last two have known sum and product, so `Pr[r_1 = u, Σ, Δ] ≤ 2(q-2)/(q-2)^4` and `Pr[r_1 = u, r_2 = u', Σ, Δ] ≤ 2/(q-2)^4`; summing the maxima over the `(q-1)^2` conditions, `Pr[r_c = r'_c] ≤ 2.01/q` and `Pr[r_c = r'_c, r_{c'} = r'_{c'}] ≤ 2.01/q^2`. For `(κ_3, κ_4) ≠ 0`: `P_r(X) = Π_c(1 + X(1+r_c))` takes the values `1, Σ, Δ` at `0, 1, τ`, so `P_r - P_{r'} = X(X+1)(X+τ)(λ X + μ)`, on which `κ_3 [X^3] + κ_4 [X^4]` is the nonzero form `κ_4 λ + κ_3(μ + λ(1+τ))`; each value of it is taken by `q` polynomials of this family, each from at most 24 vectors `r`, so `Pr[A = 0] ≤ 24.1/q`. Adding the cases: zero quartic, `a = 1`: `2.01/q + 1/(q-1) ≤ 8/q`; `a ≥ 2`: `2.01/q^2 + 2(2.01/q)/(q-1) + (q-1)^{-2} ≤ 64/q^2`. Nonzero quartic, `a ≤ 1`: `24.1/q + 1/(q-1) ≤ 32/q`; `a ≥ 2`: `2.01/q^2 + 24.1/q^2 + 1.01 q^{-3/2} + O(q^{-2}) ≤ 2 q^{-3/2}`. ∎

*Use.* At fold 1 of the leaf step the pair of sector `v` at block `m` is `x_{0,c} = X_v(8m+c)`, `x_{1,c} = X_v(8m+4+c)`, the products are the two size-4 parents, `Y_v(m,c)` the folded entry, `h` the pair's cofactor of round 1, which enters the round with the nonzero weight `(1+λ_comb) e(\text{point}, ·)` (`T_nz`). A leaf test `θ` makes child `c` of sector `v` active iff `δ_c(θ)_v ≠ 0`, where `δ_c(θ) = θ(8m+4+c) + Sθ(8m+c) ∈ T` is the *difference* at child `c`. A test of the form `θ(8m+4+c) = Sθ(8m+c)` everywhere equals `ψ(Σ θ(8m+c)(1+τ)^{-1} Y(m,c))`, a test of the folded rows.

## 4. Block sums

Write `Z_1 = (N, all size-4 parents of passive pairs, all first-fold entries Y)` and `W_1 = (D, Q_1)` with `Q_1` the two free coefficients of round 1 of the leaf step (a sum over pairs with nonzero weights plus a constant). Given `Z_1`, pairs are independent (Lemma 31.7), so for a character `(ν, μ)` of `W_1` the conditional mean factorizes over pairs, and its mean square over `Z_1` is the product of the pairs' mean squares. Write `ν = (ν_rest, g)` with `g ∈ E^{2^24}` the part on `G`. For a block `b` let `S_b(ν_rest, μ) = Σ_{g_b ∈ E^8} E_{Z_1} |E[ν μ restricted to block b | Z_1]|^2`.

**Lemma 31.9 [P] (domination).** For every block and every twist, `S_b ≤ N_b := Σ_{g_b} E|E[ψ(g_b · G_b) | Z_1]|^2 = q^8 E Σ_γ Pr[G_b = γ | Z_1]^2`.

*Proof.* For a unit-modulus function `φ`, `Σ_g |E[ψ(g·G) φ | Z]|^2 = q^8 Σ_γ |E[φ 1_{G=γ} | Z]|^2 ≤ q^8 Σ_γ Pr[G = γ | Z]^2` (Parseval on `E^8`). ∎

**Lemma 31.10 [P] (block bounds).** Let the *residual* of child `c` be `[δ_c(ν_rest)] ∈ T/(H ⊕ SH)`. A choice `g_b` gives no active sector at child `c` iff `δ_c(ν_rest) + SΓ(g_0) + Γ(g_1) = 0`, which has one solution if the residual is zero and none otherwise (Lemma 31.6(1)). With the counts of Lemma 31.6 (per child: the zero choice; at most `q` choices with exactly one inactive sector per sector; at most `q^2` with none; and, for a nonzero residual, at most `C(7,2) = 21` choices with two or more inactive sectors, each with at least one active sector), Lemma 31.8 and `Σ_v min(a_v, 2) ≥ |A_1| + |A_2|` for the two largest active sets, the script enumerates all type assignments and gives:

| Quantity | Bound |
| --- | --- |
| `N_b - 1`, block in the prefix (7 sectors) | `2^23.91 q^-5` |
| `N_b - 1`, block outside the prefix (5 sectors) | `2^30.00 q^-2` |
| `f`: `S_b` for a prefix block with some nonzero residual, `μ = 0` | `2^9.39/q` |
| `f_0`: `S_b` when children 0, 1 have nonzero residuals every adjustment of which has at least 2 active sectors, children 2, 3 zero residual | `2^20.78 q^-4` |
| `S_b` for a prefix block, `μ ≠ 0`, any twist | `2^7.00 q^-2.5` |

*Proof.* Each line is a finite sum over the four children's types with the counts and activities stated, of `count · Π_v B(a_v)`, `B` from Lemma 31.8; the script's enumeration is exhaustive and uses exact activity sets where they are known and the two-largest bound otherwise. For 5-sector blocks Lemma 31.6(1),(2) hold for the projection to sectors `3, …, 7` (the projection to any two sectors is injective). ∎

## 5. What the linear data look like on the leaves

**Lemma 31.11 [C] (pattern table).** As a test on the passive leaves, a character of `D` is a sum of the following *patterns*, each with an explicit coefficient (all checked against `whir.rs`, `lib.rs`, `bus.rs`, `ring_switch.rs`; the memory parts recomputed by brute force in part B of the script):

1. *G*: at index `i`, `Γ(g(i))`.
2. *Query `t`*: `φ_i(x_t) V_t` with `V_t ∈ T`, `V_{t,7} = 0`, arbitrary on sectors 1 to 6 (`K`-dimension 18).
3. *`ζ`-type*: `Σ_ρ e(ζ^ρ[0..24], i) Σ_{j=0}^{3} sw_j^ρ ⊗ 𝔄^{-1}κ_j^ρ` with switch vectors `sw_j = (e((t[0..j], r_ζ[j..3]), v))_{v=1..7}` (`sw_3 = (c_v)`), limb functionals `κ_j ∈ E^3`. Contributions: `M` (`sw_0`, any `κ`), the five scalars `P_0, P_1, P_2, Q_1, Q_2` (`sw_0` to `sw_3`, `κ ∝ u_ζ = (ρ_b^k, ρ_b^{k+1}, ρ_b^{k+2})`), the six other scalars (`sw_3` only, including the memory and bytecode final-counter claims, which share the profile `e(ζ[0..24], ·)`).
4. *`z`-type*: the same with `z`, `r_z`; contributions `v_ood` (`sw'_0`, `κ ∝ u_z = (e(z[27..30], h))_h`), the five scalars, the six others (`sw'_3`).
5. *`π`-type*: supported on indices 0 and 1, `ω(0) = 1+π`, `ω(1) = π`. From the five scalars: `(γ_{P1}+γ_{Q1})` times the test of `p_{π,1}` (sector 1 only) plus `(γ_{P2}+γ_{Q2})` times that of `p_{π,2}` (sectors 1 to 3); from the six others: `𝒴`-type tests `Σ_ρ ω(i)^ρ c^ρ ⊗ 𝔄^{-1}κ''^ρ`.
6. *Ring*: only in `P_5` and `Q_5`, with coefficient `γ_{P5} + γ_{Q5}`; a `𝒴`-type test on limbs 0 and 1 whose index profile is the ring weight `Σ_k c_k e(r^{2^k}, ·)`, not a product of a low and a high part.
7. *`χ`*: only in `Q_5`, coefficient `γ_{Q5}`; a `𝒴`-type test on limb 2 whose profile on a run is `e(χ[0..10], i mod 1024)` times a run factor.

No other datum of the transcript depends on passive words linearly.

*Proof.* `G` and the symbols are by definition. The lane round `j` sums `W_j S_j` over the remaining lane bits, where both are folded through bits `< j`; the coefficient of stack lane `ℓ` in `Q_j` is `e(t[0..j], ℓ mod 2^j) 𝒲_j(ℓ >> j)` with `𝒲_j` the folded weight, and in `P_j` the same restricted to bit `j` of `ℓ` zero. In rounds 0 to 2 only weights supported on memory lanes meet memory lanes (`ζ`, `z`, `π`), which gives 3 to 5 with `e((t[0..j], r[j..3]), v)` from `𝒲_j` for `Q_j`, and for `P_j` a vector in the span of `sw_j, sw_{j+1}` (`e(..0..) = (t_j sw_j + r_j sw_{j+1})/(t_j + r_j)`, `T_nz`). From round 3 on, all sectors are folded, so every passive part has sector vector `c`. The only products of a memory lane with a non-memory weight at `X ∈ {0, 1, t_j}` are in `q_5(0)` (hash lanes `h ∈ {0,1}`, ring and `z` weights, against limbs 0, 1) and `q_5(1)` (table lanes, `χ` weights and the bytecode-counter `ζ` weight, against limb 2); cross terms between the two halves of bit 5 vanish at `0` and `1`, and `q_5(t_5)` is excluded (it is `Σ_i W(t,i) G(i)`). The limb directions of the ring and `χ` cross terms are `(b_0, b_1, 0)` and `(0, 0, b_2)` up to scale. Part B recomputes items 3 to 5 for the eleven scalars' memory weights by brute force and checks the factorizations (sector vector times `u_f` for the five, `c_v` times a limb functional for the four numbers `Q_3, P_3, Q_4, P_4`). ∎

## 6. Passing, spread and runs

**Definition 31.12.** At fold 1 a pattern *passes* if its difference at child 0 lies in `H ⊕ SH` at every block where it is visible. For a query: `(w_t + S)V_t ∈ H ⊕ SH` with `w_t = Ŵ_2(x_t) ∈ K`, since `φ_{8m+4+c}(x) = φ_{8m+c}(x) Ŵ_2(x)` and `φ_{8m+c} = φ_{8m} φ_c` (section 30, Lemma 2.4). For `ζ^ρ`: `(s^ρ + S)V ∈ H ⊕ SH`, since `ζ_2` is the fold challenge. For `z^ρ`: `(w_z^ρ + S)V`, `w_z = z_2/(1+z_2)`. For ring and `χ`: the coefficient is zero. `ν_rest` is in **P** if all its query, `ζ`, `z`, ring and `χ` patterns pass.

**Lemma 31.13 [C] (spread).** Let `ν_rest ∉ P` and let `X` be a failing pattern. Then every run `R ≠ 0` on which `X` is visible contains a block where some child has a nonzero residual. Visibility: `ζ`, `z`, ring, `χ` on all runs of the prefix (run factors nonzero by `T_nz` and the tail test of `M10`); a query `x_t` on runs `R` with `1024 R < 2^{ℓ_t+1}`.

*Proof.* Split `T/(H ⊕ SH) = ⊕_ρ (c^ρ ⊗ \bar K^3)/(c^ρ ⊗ span(e_ρ, Se_ρ)) ⊕ 𝒴'` with `𝒴'` a complement of `𝒴`. Ring and `χ` patterns lie in `𝒴` in column `ρ` only. If no block of `R` has a residual, then for each `ρ` the projection to the `ρ` piece of the child-0 residuals is `Σ_X row_X(m) π_ρ(u_X) = 0` for every block `m` of `R`, where `row_X` is the run-local high profile (`φ_{8m'}(x_t)`, `e(ζ^{ρ'}[3..10], m')`, `e(z^{ρ'}[3..10], m')`, `e(χ^ρ[3..10], m')`) or, for the ring, the projected child-0 difference computed block by block. The endpoint test `M10` (prototype `endpoint.rs::check`, one component, the others by conjugation) certifies on every run `1, …, 1023` that these 65 rows are independent, so every `π_ρ(u_X) = 0`; on `𝒴'` only the 63 query and equality rows occur, independent by `M9` (`filter.rs::high_profiles`, three bits removed). So every child-0 residual vanishes, every pattern passes (a pattern's children differ by the nonzero low factor), contradiction. ∎

*Coincident images.* If a further query pattern (the extra position `y` of section 12) has the same image `Ŵ_3` as `x_t`, the two share a run row. If the ring and `χ` coefficients are zero, use children 0 and 1 (separable patterns only, so `M9` suffices for each child): the shared residuals are `(w_t+S)V_t + (w_y+S)θ` and `x_t(w_t+S)V_t + y(w_y+S)θ` (`φ_1(x) = x`), so if both vanish then, since `x_t ≠ y` in `K`, both summands lie in `H ⊕ SH` and both patterns pass. If a ring or `χ` coefficient is nonzero the list fails by that pattern on every run. The truncation part of `M9` and `M10` gives independence of one adjoined query row with an image outside the 57.

**Lemma 31.14 [P] (counts under the tail limits).** On every eligible list (fast, mixed or low rule: all `x_t ≥ 2^17`, distinct quotients by 16, at most 14 below `2^18`, at most 40 below `2^19`), each `ν_rest ∉ P` falls in the first applicable line:

| Line | Condition | Number of `ν_rest` at most | Failing runs at least |
| --- | --- | --- | --- |
| 1 | an endpoint, `ζ`, `z` or a query `≥ 2^19` fails | `q^357` | 1023 |
| 2 | else a query in `[2^18, 2^19)` fails | `q^(57 + 5·40 + 15)` | 511 |
| 3 | else a query in `[2^17, 2^18)` fails | `q^(57 + 5·14 + 15)` | 255 |

*Proof.* `D` has `K`-dimension `57·18 + 3·(3 + 1 + 11) = 1071`, so at most `q^357` characters `ν_rest`. A passing query has `q` choices (Lemma 31.6(5)), a free one `q^6`; the 15 extension scalars give `q^15`. In line 2 every query `≥ 2^19` passes and at most 40 are below `2^19`; in line 3 every query `≥ 2^18` passes and at most 14 are below. A query in `[2^ℓ, 2^{ℓ+1})` is visible on runs `R < 2^{ℓ+1}/1024` (Lemma 2.4 of section 30 with the aligned factorization `φ_{1024R + j} = φ_{1024R} φ_j`), so runs `1, …, 2^{ℓ+1}/1024 - 1`. Lemma 31.13 gives the last column. ∎

## 7. The first block

**Lemma 31.15 [C] (the first block).** Let `ν_rest ∈ P`. Then:

1. The five scalars' coefficients are `γ = λ γ*` for one fixed `γ*` and `λ ∈ E`, and the `π` part of `γ*` is nonzero on sectors 2 and 3 and zero on sectors 4 to 7.
2. The only nonzero residuals of `ν_rest` are at block 0, children 0 and 1, and come from the `π` patterns: `r_c = [S(λ p*(c) + y(c))]`, `p*` the `π` part of `γ*`, `y(c) ∈ 𝒴`.
3. The set `R` of residual pairs `(r_0, r_1)` over `P` has at most `q^2` elements.
4. If `(r_0, r_1) ≠ 0` then both are nonzero and every adjustment `δ_c + h`, `h ∈ H ⊕ SH`, `c ∈ {0,1}`, has at least two nonzero sectors.

*Proof.* (1) By Lemma 31.11(3) the `ζ^ρ` pattern is `Σ_j sw_j^ρ ⊗ y_j` with `y_j = 𝔄^{-1}κ_j^ρ`. Passing requires `Σ_j sw_j^ρ ⊗ (s^ρ+S)y_j ∈ H ⊕ SH ⊂ c ⊗ \bar K^3`. By the rank-six test `M6` (`sw_0^ρ, sw_1^ρ, sw_2^ρ` independent modulo the span of the `c^{ρ'}`), `(s^ρ + S)y_j = 0` for `j ≤ 2`, so `y_j ∈ \bar K δ_ρ`, so `κ_j ∈ E α` (Lemma 31.6(4)). For `j = 1, 2` only the five scalars contribute, `κ_j = β_j u_ζ`, and `u_ζ ∉ Eα` (`M2`), so `β_1 = β_2 = 0`. For `z`, `w_z^ρ + S` is invertible (`T_nz`: `z_2 ∉ {ζ_2^ρ}`), so the same argument gives `y'_j = 0`, `κ'_j = 0` for `j ≤ 2`, in particular `β'_1 = β'_2 = 0` and `κ'_0 = 0`. The four conditions `β_1^ζ = β_2^ζ = β_1^z = β_2^z = 0` are `E`-linear in `γ ∈ E^5`; `M7` (prototype `filter.rs::passive`, the two `B`/`A` determinants) makes their kernel one-dimensional and the kernel's `π` part nonzero on sectors 2, 3. Part B recomputes this by brute force from the lane weights and finds the same on two random tapes. (2) Passing patterns have zero residual at every block; the ring and `χ` coefficients vanish; the only remaining pattern is `π`, supported on indices 0 and 1, both in row 0 of block 0 (children 0 and 1), where the difference is `S θ(c)`. (3) `r_c` depends on `ν_rest` through `λ ∈ E` and the class of `S y(c)` modulo `H ⊕ SH` in `𝒴/(H ⊕ SH)`, of `K`-dimension 3, and `y(1)` is `y(0)` with column `ρ` scaled by `(π/(1+π))^ρ`, which does not change the column's class being zero. (4) Write `δ_c + h = λ S p*(c) + (S y(c) + h)`, the second term in `𝒴`, the first supported on sectors 1 to 3. If `Sy(c) + h ≠ 0`, it has at most two zero sectors (Lemma 31.6(3)), so at least two nonzero among sectors 4 to 7, where the first term vanishes. If `Sy(c) + h = 0`, the vector is `λ S p*(c)`, nonzero on sectors 2 and 3 if `λ ≠ 0`. If `λ ≠ 0`, `r_c ≠ 0` for both `c` (otherwise `λ S p*(c) ∈ 𝒴` would vanish on four sectors, hence be zero); if `λ = 0`, both residuals are the classes of `S y(c)`, zero for one `c` iff for both. ∎

## 8. Fold 1

**Proposition 31.16 [C] (fold 1).** Let `Δ_1 = Λ(ker F_1)`, `F_1` the first fold. Given `Z_1`, `D` lies in the coset `ΛRY + Δ_1` (`R` a linear right inverse of `F_1`). On a tape passing the tests and on the event that no passive leaf and no first-fold entry is zero, the joint law of `(Z_1, D, Q_1)` is within `2^-167.05` of the law in which, given `Z_1`, `D` is uniform on `ΛRY + Δ_1` and `Q_1` uniform on `E^2`, independently.

*Proof.* By section 30, Lemma 3.1 (coset form) and Lemma 3.2, the distance is at most `(1/2) Φ_1^{1/2}` with `Φ_1 = Σ_{(λ,μ) ≠ 1} E|E[λ(D - ΛRY) μ(Q_1) | Z_1]|^2`, the sum over characters of `Δ_1 × E^2`. Each character `λ` of `Δ_1` has exactly `|ann(Δ_1)|` extensions `ν` to the codomain of `D`, all with the same modulus `|E[ν(D) μ(Q_1) | Z_1]|`, and `ν ∈ ann(Δ_1)` iff `Λ^T ν` is a test of the folded rows, that is iff there is a choice of `g` with no active sector anywhere; for `ν_rest` this choice is unique (Lemma 31.10), so `|ann(Δ_1)| = |A|` with `A = {ν_rest : zero residual at every block}`, and such `ν` have modulus 1. Hence `Φ_1 = |A|^{-1} Σ_{ν_rest, μ} Π_b S_b - 1`. Split:

- `μ ≠ 0`: every prefix block gives at most `2^7 q^-2.5`, the others at most `N_b` (Lemma 31.9); with `2^17` prefix blocks and at most `q^{359}` characters, below `2^-61927936`.
- `μ = 0`, `ν_rest ∉ P`: by Lemmas 31.13 and 31.14, at least 1023, 511 or 255 blocks have `S_b ≤ f = 2^9.39/q`, the rest at most `N_b`; with `|A| ≥ 1` the three lines contribute below `2^-118264`, `2^-41089`, `2^-19301`.
- `μ = 0`, `ν_rest ∈ P`: `A ⊂ P` is the kernel of `ν_rest ↦ (r_0, r_1)`, so `|A|^{-1} Σ_{P} = Σ_{r ∈ R}` over classes. Class `0` contributes at most `Π_b N_b`; each other class at most `f_0 Π_{b ≠ 0} N_b` (Lemma 31.15(4) gives the hypotheses of `f_0`).

So `Φ_1 ≤ (Π_b N_b - 1) + 2 q^2 f_0 + (\text{tails}) ≤ 2^51.91 q^-2`, distance `≤ 2^-167.05`. ∎

## 9. Fold 2 and the survivors

After Proposition 31.16 replace `(p_4, Y)` by independent uniform values (Lemma 31.7, `1/q` per pair) and condition on nonzero second-fold entries. The data depending on `Y` are `ν(D)` for `ν ∈ ann(Δ_1)`, that is `ν_rest ∈ A` with its unique `g`, and `Q_2`. For such `ν`, the combined test at rows with bit 2 zero is `θ(i) = Σ_X prof_X(i) y_X` with `y_X = V_X + η_{0,X}`, where `(w_X + S)V_X = Sη_{0,X} + η_{1,X}`, `η ∈ H` (uniqueness in Lemma 31.6(1) applied block by block), and the second fold (bit 3, slope `s'`) has an active sector at child `c` iff `θ(i+8) ≠ S'θ(i)`.

**Lemma 31.17 [C] (survivors).** `ν_rest ∈ A` has no active sector at fold 2 iff its only nonzero pattern is an `M`-test with `κ_0 ∈ E α`, that is a test of `α(M) = Σ_l α_l m_l`. Such a test is a test of the final arrays `F_1` and has no active sector at any later fold.

*Proof.* The second fold needs, per separable pattern, `(w'_X + S')y_X = 0` (independence of the run rows with four bits removed, `M9`, on runs of 2048 indices; ring and `χ` coefficients are zero in `A`). Queries: `w' = Ŵ_3(x_t) ∈ K`, so `y = 0`, `V_t = η_0 ∈ H` with `V_{t,7} = 0`, so `V_t = 0` (Lemma 31.6(2)). `z`: `w'_z + S'` invertible (`T_nz`: `z_3 ∉ {ζ_3^ρ}`), so `y = 0`, `V ∈ H`, which forces `y'_j = 0` for `j ≤ 2` and `y'_3 ∈ \bar K e_ρ`, so `κ'_3 ∈ E b` and `κ'_0 = 0`, hence the `v_ood` coefficient is zero. `π`: at fold 2, index `8 + c` carries no `π` pattern, so `θ(c) = π\text{-part} + η = 0`, so the `π` part lies in `H`; on sectors 4 to 7 this forces the `𝒴` part to be in `H` (Lemma 31.6(3)), so `κ''_3 ∈ E b`, and then `λ p*` vanishes, so `λ = 0`, so the five scalars vanish. The four numbers `Q_3, P_3, Q_4, P_4` then have `κ'_3, κ''_3 ∈ E b`; the limb test `M8` (prototype `endpoint.rs::limb_test`; part B by brute force) says the map from their coefficients to `(κ'_3, κ''_3)` modulo `E b × E b` is injective, so they vanish. What remains is `M` with `κ_0 = m ∈ E α` (from the `ζ` condition of Lemma 31.15(1) with `β_0 = 0`). Conversely `ψ(γ α(M))` has the test `γ e(r_ζ, v) e(ζ[0..24], i)` on leaf `(v, i)`, which satisfies the fold relation at every fold of the leaf step since `ζ[2..24]` are its challenges. ∎

**Proposition 31.18 [C] (fold 2).** The fold-2 comparison (characters of `ann(Δ_1)/ann(Δ_2)` and `Q_2`) costs at most `(1/2)(2^30 q^-9)^{1/2}`.

*Proof.* As in Proposition 31.16 without a sum over `G`. Classes failing by a query or by `z`: at most `|A| ≤ q^72`, each with an active sector-pair in each of at least 127 runs (queries, `[0, 2^18)`) or 511 runs (`z`), factor `8/q` each. Classes failing only by `π`: at most `q` (the class of `y` modulo `H` inside `S^{-1}H + H`, `K`-dimension 3), each with at least five active sectors at both children 0 and 1 (a nonzero vector of `𝒴`), factor `(8/q)^{10}`. A nonzero `Q_2` test gives `32/q` on every one of more than `2^20` pairs. Total `2^30 q^-9`. ∎

## 10. The remaining bus folds

**Lemma 31.19 [P] (bus folds).** Consider a round `j` of a GKR step at child size `s < L/4` in which the entering rows of every passive sector side are independent uniform rows of four elements of `E^*`, independent of everything not yet compared, and in which no retained datum depends on them except through the final arrays. Replacing (the products of the entering rows, the folded rows, the two free coefficients, the round's endpoints) by independent uniform values costs at most `(n+2)/q + (1/2) q (32/q)^{n'/2}`, `n` the number of passive pairs and `n' ≥ 5` the number of pairs in sectors 3 to 7.

*Proof.* Lemma 31.7 on every pair; Lemma 31.8 with a zero linear test for the free coefficients (Lemma 3.1 of section 30, `q^2` characters); each endpoint is a sum, with nonzero weights, of independent uniform products from at least one passive pair, hence within `1/q` of uniform. Sectors 1 and 2 beyond their prefix and every non-passive sector are fixed during the comparison. ∎

Apply it bottom-up, size by size, in sectors 3 to 7, and in the leaf step in sectors 1 and 2: rounds 3 to 18 of the leaf step fold the prefix of sectors 1, 2 within itself; from round 19 on their prefix row is one row against fixed rows and is treated as fixed while sectors 3 to 7 mask the free values, and at the end it enters `F_1` of sectors 1, 2 with the nonzero weight `e(ζ[20..24], 0)`, which makes those `F_1` uniform. At each size the parents are disjoint products of independent uniform entries, hence independent uniform. The final `F_s` and the parents of size `L/4` are replaced by uniform elements of `E` and `E^*` (`1/q` each). Fewer than `2^26` pairs occur in all; with zero exclusions at every fold the total is below `2^30/q`.

## 11. The passive comparison

**Proposition 31.20 [C] (section 30, Proposition 11.3).** Fix an eligible list `x` of the fast, mixed or low rule (all `x_t ≥ 2^17`, distinct quotients by 16, at most 14 below `2^18`, at most 40 below `2^19`) and a tape passing `T_nz` and `T_mem` (including the tests of section 31.10). Then for every value of `N` (child, active and table sectors, arithmetic, counts, call data, tape), the joint law of `(D, \text{passive bus data})` is within `2^-163.4` of the law `𝓛_1`:

- the passive bus data are independent uniform (`E` for every `F_s` and free value, `E^*` for products of size `≥ L/4` of sectors 3 to 7), for sectors 3 to 7 at every size `s < L/4` and for sectors 1, 2 in the leaf step (their `F_1` and their share of the free values), and the size-4 products of the prefixes of sectors 1, 2 are independent uniform in `E^*`;
- `D` is uniform on the set of values with the given `α(M)`, where `α(M) = Σ_v e(r_ζ, v) Σ_c e(ζ[0..2], c) F_1^{(v)}(c) + \text{public}` is the verifier's bus identity over all eight sectors. Equivalently: `G`, the 18 passive opened symbols per query, two coordinates of `M` complementary to `α`, `v_ood` and the eleven lane scalars are independent uniform, and `α(M)` is the stated function of the `F_1` of all sectors.

*Proof.* Zero leaves and zero folded entries at every fold have total probability below `2^28.1/q` (each leaf and each folded entry is uniform on `E` given the tape and the previous rows); on their complement, Proposition 31.16, the pair replacement (`< 2^24/q`), Proposition 31.18, Lemma 31.17 (the survivors after fold 2 are the `α(M)` tests, which are functions of the final rows) and Lemma 31.19 give the law `𝓛_1`. The script adds the terms: below `2^-163.4`. The bound holds for every `N` because `N` is fixed throughout and the passive words are independent of it. ∎

**Bookkeeping [P].** In `𝓛_1` the only dependence of the passive part on `N` is the value of `α(M)`, whose non-passive part is the `F_1` of sector 0 and of the non-prefix parts of sectors 1, 2, through the identity checked by the verifier with public constants; this is the dependence section 30 assigns to section 10 (Proposition 10.3 makes sector 0's `F_1` uniform). Since `ann(Δ_2)` contains no character with `Λ^T ν = 0` other than the trivial one, no other linear relation between `D` and `N` exists.

**Remark 31.21 (differences from the notes).** (1) `passive.md` lists two determinations, `α(M)` and `α(Y_ζ)`, and keeps "one free coordinate of `Y_ζ`". In the single placement the six later lane scalars are free (limb test), so no combination produces `α(Y_ζ)`; the only determination is `α(M)`. (2) The second-fold algebra needs only `w' + S'` invertible: the notes' condition that the diagonal ratios of `(w'-S')/(w-S)` are not all equal is not used, because the `G` adjustments at rows `i` and `i+8` are linked by uniqueness. (3) The run counts `1023, 511, 255` are those of `low.md`, derived here from the tail limits; the numbers of characters per line are the same. (4) Every block constant is recomputed by enumeration and is much smaller than the notes' `2^70` allowances.

## 12. Unopened leaves

**Definition 31.22 (degenerate blocks).** A prefix block is *degenerate* if one of its 56 passive leaves (sectors 1 to 7, indices `8m..8m+7`) or one of its 28 first-fold entries is zero. `Ω_0` is the event that block 0 is degenerate. Given any tape passing `M1` (so that `α` is a basis), each such leaf is uniform on `E` and each first-fold entry `(1+τ)x_0 + τ x_1` is uniform on `E` given `x_0` (`τ ≠ 0`), over the passive words alone. Hence `Pr[Ω_0] ≤ 84/q < 2^-185.6` for every passing tape: the tests are functions of the tape and the passive words are independent of the tape, so conditioning on a passing tape does not change this probability.

**Proposition 31.23 [C] (section 30, Proposition 15.2).** Fix an eligible list, a tape passing the tests, a child and all hints outside the passive words. Let `V` be any function of: `N`; the complete algebraic transcript (including `G`, all 61 lane symbols at the 57 queries, `M`, `v_ood`, the lane scalars, all bus data); all passive leaves outside the prefix; and, in the passive sectors, all size-4 parents and first-fold entries. Then for every unqueried position `y < 2^28` and every function `g`,

`Pr[S_y = g(V), not Ω_0] ≤ 2^-268.9`,

where `S_y ∈ K^21` are the 21 passive lane symbols at `y` (three limbs of sectors 1 to 7, the full lanes).

*Proof.* Condition on `Z_0 = (N, leaves outside the prefix, the set 𝔇 of degenerate prefix blocks and all their leaves)`. Given `Z_0`, the leaves of non-degenerate prefix blocks are independent, uniform on the non-degenerate set, and the pair structure of Lemma 31.7 holds for every pair (non-degeneracy of a block is the intersection of the non-degeneracy of its pairs). On `|𝔇| ≤ 64` and not `Ω_0`, put `Z = (Z_0, parents and first-fold entries of non-degenerate blocks)`, `U = (D - ΛRY, Q_1)` restricted to non-degenerate blocks. `V` is a function of `(Z, U)`. With `W = (α(S_{y,v}))_{v=1..7}` (an invertible `K`-linear image of `S_y`), the reduction of section 30 (character expansion of `1[W = w]`, Parseval on `U`, Cauchy-Schwarz twice) gives `Pr[W = g(V) | Z_0] ≤ (E_θ a_θ)^{1/2}` with `a_θ = |A|^{-1} Σ_{ν, μ} E_Z |E[θ(W) ν(D) μ(Q_1) | Z]|^2`, the normalization as in Proposition 31.16. The character `θ(W)` is a query pattern at `y` with coefficient `θ ∈ T` on all seven sectors (`w_y = Ŵ_2(y)`). Cases:

1. `θ` passes (`(w_y + S)θ ∈ H ⊕ SH`): at most `q^2` of the `q^7` values (Lemma 31.6(5)); `a_θ ≤ a_0 = 1 + Φ_1` by Lemma 31.9 applied to the whole sum. Contribution `≤ q^-5 (1 + Φ_1)`.
2. `μ ≠ 0`, or `ν_rest ∉ P`: as in Proposition 31.16, with at most 64 runs lost to degenerate blocks (a run with a degenerate block is not used) and with Lemma 31.13 including the adjoined pattern at `y` (distinct image: truncation tests; coincident image: two children). Lines with `1023 - 64`, `511 - 64`, `255 - 64` runs remain below `2^-7614`.
3. `μ = 0`, `ν_rest ∈ P`, `θ` fails, `y ≥ 2^17`: the pattern at `y` is visible on every run of `[0, 2^18)` and fails on at least `255 - 64` of them; with `|A|^{-1}|P| = |R| ≤ q^2` the contribution is below `q^2 f^191`, negligible.
4. `μ = 0`, `ν_rest ∈ P`, `θ` fails, `y < 2^17`: blocks `b ≠ 0` contribute at most `N_b` each (Lemma 31.9). In block 0 the difference at child 0 of the pattern at `y` is `(w_y + S)θ` (for `y < 4`, `w_y = 0`; for `y = 0` the basis reveals only index 0, and the difference is still `Sθ`), so for every fixed choice `g_0` of child 0 and every fixed `ν_rest`, the child-0 difference is uniform on `T = E^7` as `θ` is uniform, each sector zero with probability `1/q` independently, and `E_θ (8/q)^{|A_0|} ≤ (9/q)^7`. Children 1 to 3 have at most 21 choices each with fewer than six active sectors, for every `θ`. Choices where some child among 1 to 3 has six or more active sectors cost at most `C_ord = 2^36.67 q^-5` for every `θ` (enumeration). So `E_θ S_0 ≤ 21^3 q^2 (9/q)^7 + C_ord ≤ 2^37.16 q^-5`, and `|A|^{-1} Σ_{ν_rest ∈ P} ≤ |R| ≤ q^2`.

Summing, `E_θ a_θ ≤ 2^38.16 q^-3`, so the conditional probability is at most `2^-268.92` on `|𝔇| ≤ 64`; the event `|𝔇| ≥ 65` has probability below `(2^17 · 84/q)^65/65! < 2^-11262`; Jensen over `Z_0` completes the proof. ∎

**Corollary 31.24 [C] (native guessing total).** Charge `Ω_0` once. With at most `2^58` observer and honest guesses and `2^28` candidate positions (section 30, Remark 3 after Proposition 15.2), the native guessing step costs at most `84/q + 2^86 (2^-268.9 + 2^-11262) < 2^-182.7`, inside the low route's `2^-170` for the native replacement and inside the fast route's allowance. The probability `84/q` is over the passive words only and holds for every tape passing the tests. A global zero event over all passive leaves and first-fold entries would cost `1.5 · 82 · 2^20/q = 2^-165.06`; it is not needed.

**Corollary 31.25 [P] (the first sixteen entries of `G`).** (1) Given `N` (in particular given the tape and the child), `G(0), …, G(15)` are exactly uniform on `E^16` in the honest run: `G(i) = Σ_{v=1}^{7} c_v b·C_v(i) + \text{(fixed)}`, the entries use disjoint passive words, and `C ↦ c_7 b·C` is onto `E` (`b` a basis, `c_7 ≠ 0`). (2) Jointly with the whole algebraic transcript, `G` is within `2^-163.4` of independent uniform (Proposition 31.20).

## 13. Public tests used

All are nonvanishing or rank conditions on challenges and positions; none involves hints. Those not in section 30's `T_nz`/`T_mem` list are marked new.

- `T_nz`: `τ, τ', π, t_j ∉ {0,1}`; `1 + λ_comb ≠ 0` and all equality weights of the GKR points nonzero; `t_j ∉ {r_{ζ,j}, 1 + r_{ζ,j}, r_{z,j}, 1 + r_{z,j}}`; run factors of `ζ`, `z` nonzero; **new**: `z_2 ∉ {ζ_2, ζ_2^k, ζ_2^{k^2}}` and `z_3 ∉ {ζ_3, ζ_3^k, ζ_3^{k^2}}` (six linear conditions, `6/q`).
- `M1`: `α`, `b`, `u_ζ` are `K`-bases. `M2`: `α, u_ζ` independent over `E`. `M3`: `s` of degree three and every entry of `(e_0, e_1, e_2)` nonzero. `M4`: `H ⊕ SH` projects isomorphically to every two sectors. `M5`: every three rows of `(c_v^ρ)` independent. `M6`: rank six of `sw_0, sw_1, sw_2, c^0, c^1, c^2` for `ζ` and for `z`. `M7`: the five-scalar determinants. `M8`: the limb test. All implemented in prototype `filter.rs::passive` and `endpoint.rs::limb_test`, and verified on two random tapes by part B of the script (so each is a nonzero polynomial).
- `M9`: rank 63 of the high profiles with three and four bits removed, with the truncation test for an extra image (`filter.rs::high_profiles`). `M10`: the endpoint test on every run `1, …, 1023`, with the tail selectors nonzero (`endpoint.rs::check`).

Not used: `H + SH + S'H` direct, the diagonal ratio test, the separate `α(Y_ζ)` coordinates.

## Exports

- **X1 (to section 30, Proposition 11.3).** Proposition 31.20: distance `< 2^-163.4` (charge `2^-140` kept as allowance), target law `𝓛_1`, one determination `α(M)`, valid for every `N` and every eligible list of the fast, mixed and low rules.
- **X2 (to section 30, Proposition 15.2, and section 10).** Proposition 31.23: `Pr[S_y = g(V), not Ω_0] ≤ 2^-268.9` for every unqueried `y` and every function `g` of `V` as defined there, which must contain at most: `N`, the full algebraic transcript including `G`, the opened symbols, the passive leaves outside the prefix, and the passive size-4 parents and first-fold entries. It may contain `G`; it must not contain prefix passive leaves themselves.
- **X3 (to section 10, native replacement).** Corollary 31.24: `Pr[Ω_0] ≤ 84/q < 2^-185.6` over the passive words for every passing tape; native guessing total `< 2^-182.7`.
- **X4 (to section 10, I-R).** Corollary 31.25: `G(0..15)` exactly uniform given `N`; `G` within `2^-163.4` of uniform jointly with the transcript.
- **X5 (to section 10, Propositions 10.2 and 10.6).** The size-4 products of the prefixes of sectors 1, 2 are independent uniform in `E^*` after `H_1`, and the `F_1` of sectors 1, 2 are uniform.

## Imports

- **I1 (section 40).** Passive region of Definition 31.2 never accessed, its words independent uniform and independent of child, other hints and tape; final counts of untouched cells equal 1.
- **I2 (section 30).** Lemmas 2.4, 3.1, 3.2, 3.5(1),(2); Lemma 7.2; Proposition 4.2.
- **I3 (certificates).** Prototype `endpoint.rs::check` (`M10`) and `filter.rs::high_profiles` (`M9`) as witnesses that these tests are nonzero polynomials; not rerun here.

## Open gaps

1. **Certificates `M9`, `M10` not rerun (routine, likely true).** The spread lemma rests on the run-level independence of 63 and 65 rows, with the ring row recomputed per run. The prototype implements both tests on real tapes; this section neither reran them nor reimplemented the ring weight. A Python reimplementation of the 65-row test on one random tape would close it.
2. **Cross terms of the last lane round (routine).** Lemma 31.11(6),(7) (ring only in `P_5`, `Q_5`; `χ` only in `Q_5`; no other non-memory weight meets passive lanes) is derived from the code and not recomputed by the script, whose brute force covers the memory weights only.
3. **Interface with section 10 (to check by the coordinator).** Section 10 must condition on `Ω_0` (not on a global zero event) and give the observer no more than `V` of Proposition 31.23.

No step of GAP 1 or GAP 2 of section 30 remains open beyond these certificate items.

## Edits needed in section 30

1. Proposition 11.3: tag **[C]**, proof "see section 31, Proposition 31.20"; replace "subject only to the stated linear determinations" by "subject only to the determination of `a(M)` by the `F_1` of all sectors"; delete the "What is proved in the notes" paragraph and **GAP 1**.
2. Definition 11.1: delete "two free coordinates of the memory claim vector ... (fixed by the sector `F_1`)" only if section 30 still mentions `a(Y_ζ)` anywhere; state that the passive bus data of sectors 1, 2 are their leaf-step data (`F_1`, share of free values) and that their prefix size-4 products become uniform (X5).
3. Section 6, `T_nz`: add `z_2 ∉ {ζ_2^ρ}` and `z_3 ∉ {ζ_3^ρ}`; `T_mem`: replace the list by `M1` to `M10` of section 31.13 and drop "the direct sum conditions on `H, c, e, S, S'`" beyond `M3` to `M5` and the diagonal ratio tests.
4. Proposition 15.2: replace `Ω'` by `Ω_0` of Definition 31.22 (block 0 only, probability `≤ 84/q`), the bound `2^-240` by `2^-268.9`, the definition of `V` by that of Proposition 31.23, tag **[C]**, delete **GAP 2**; Remark (3): native guessing total `< 2^-182.7` including `Ω_0`.
5. Proposition 14.1: row `H_0 → H_1` charge `2^-140` with the computed value `2^-163.4` noted.
6. Proposition 7.4 table, "memory sectors 1, 2": "leaf step: section 31; sizes `≥ 4`: Propositions 10.2, 10.6".
7. Open gaps: remove items 1 and 2, add section 31's open gaps 1 and 2.
8. Exports E3: cite section 31, X2 to X4.
