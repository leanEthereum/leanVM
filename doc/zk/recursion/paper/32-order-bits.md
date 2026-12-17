# 32. Order bits: the ten-block comparison, the product-only groups and the top of the dereference sector

**Status: consolidated draft, not yet independently reviewed.** This section closes GAP 3 of [section 30](30-tables-openings.md): it states and proves Lemma 8.5 there (the ten-block comparison of the order bits) and re-proves, in the same framework, Lemma 8.4 (product-only groups), the span hypothesis that Lemma 8.5 needs (the test `T_cnt`) and Proposition 10.7 (the top of the dereference sector with its pointer collision bound). Statements are tagged as in section 30: **[P]** complete here, **[C]** complete modulo a named import, **[S]** sketch with a numbered GAP. Numbers are recomputed by [`scripts/order_bits.py`](scripts/order_bits.py) with exact rational arithmetic (`python3 -I order_bits.py` on h3, all checks pass); `tree-energy.py` was rerun there too (section 10 says what it checks).

## 1. Result

1. **Lemma 8.5 is proved** (Theorem 32.17, tag [C], the imports being the placement facts of section 40 and Weil's bound). For one first selected column, at every tape passing the tests of Definition 32.2 and the span event of Lemma 32.18, the law of the ten block product pairs, the 56 weighted sums at the seven heights `4,…,16384` and the affine count data, averaged over the designated call cells, is within `2^-190.68` of independent uniform pairs, independent uniform sums and the exact law of the affine data. Section 30 charges `2^-170`; the bound holds per passing tape, not only on average over tapes.
2. **No repair of the placement, the verifier or the proof bytes is needed.** The proof is a product over the ten blocks of per-block energies (Lemma 32.15) and a recursion over the seven heights (Theorem 32.16) in which the sum over all characters of the lower heights and of the affine data is never counted, only bounded by an energy.
3. **One simplification.** The larger-interval estimate (Lemma 32.12) needs neither the six-element span argument nor the orbit test on the two multiplier constants of `tree-energy.md`: because a multiplier cell has two uniform limbs, three multipliers already make the additive test nonconstant (Lemma 32.10). The bound improves from `2^-n + (2n+5)/k` to `2^-n + (n+5)/k`; the table of savings holds with either.
4. **Two small corrections of constants.** Lemma 8.4's bound at `n = d + 768` is below `2^-192.99999` with the constant `8/√k` of the current placement and below `2^-192.9999` with `17/√k`, not "at most `2^-193`" (the budget uses `2^-192`, which holds with either). The pointer collision bound must also absorb zero designated pointer leaves, `δ ≤ 3073/q` instead of `1025/q`; the eight-sum charge stays below `2^-185`.
5. **The span hypothesis** of Lemma 8.5 concerns only the queries at which quarter `L₁` of the column is visible, and all ten blocks are visible at exactly the same queries (Lemma 32.18(a)). There `H` gives the lane part, and a written-out version of `cut.md`'s argument gives the three extension coordinates with failure `2^-41.53` per column.

## 2. Setting, tests and energies

**Definition 32.1 (designated cells, pairs, multipliers).** Fix a KECCAK access column whose every real access holds two complete base limbs (the first selected columns, section 30 Proposition 8.6 and `combined.md`). A *designated cell* is a fresh memory cell of this column with limbs `(z, y) ∈ K²` (low, high), accessed only by its own hash row and, for a pair cell, by the two reads of Definition 8.1. By import I-cells (section 40) the limbs of every designated cell are uniform on `K²`, the limbs of distinct designated cells are independent, and they are independent of every datum on which the comparisons below condition. The pull leaf of a designated cell with count `g^j` is

`f + a_0 z + a_1 y + t_j`,  `t_j = α_C g^j`,

where `a_0, a_1 ∈ E` are the fingerprint weights of the two limbs, `α_C` the weight of the count slot, and `f` collects `β` and the other tuple entries (address, constant limbs), a function of the tape and the placement (`bus.rs:132`). Write `Λ = K a_0 + K a_1` (the *limb plane*) and `Λ^⊥ = {w ∈ E : Tr_(E/K)(w h) = 0 for all h ∈ Λ}`. A *multiplier* is a designated cell accessed only by its hash row with initial count one: pull leaf `m`, push leaf `m + d_0` with `d_0 = t_0 + t_1 = α_C (1+g)`. A *pair* (Definition 8.1) has a first cell `X` with limbs `(z, y)` and a second cell `Y`, independent; `X̂, Ŷ` are their leaves without the count term, and with the order bit `o` the pull and push product pairs of the pair are, by Lemma 8.3,

`v_o = (P_o, D_o)`,  `P_0 = (X̂+t_0)(Ŷ+t_1)`, `P_1 = (X̂+t_1)(Ŷ+t_0)`, `D_0 = (X̂+t_1)(Ŷ+t_2)`, `D_1 = (X̂+t_2)(Ŷ+t_1)`.

`G = (E*)²` with coordinatewise multiplication; a product pair of a set of leaves is an element of `G`. The order bits are fair, independent of each other, of all cells and of the tape. `g = X ∈ K` (`field.rs:128`) has order `2^64 - 1`, so `t_0, t_1, t_2` are distinct when `α_C ≠ 0`, and `d_0 ≠ 0`.

**Definition 32.2 (tests).** All are predicates of the tape, the list and the placement, never of cells or bits.

- `N` (nonzero): `α_C ≠ 0`; `a_0, a_1` are `K`-independent (contained in `T_mem`'s basis test); every coordinate of the GKR points of the steps with children of size `4,…,16384` lies outside `{0,1}`; `χ_1, χ_2, χ_3, ζ_2, ζ_3, ζ_4` lie outside `{0,1}` (all in `T_nz`).
- `O1` (plane misses zero): for every designated cell and every count `t_j` it can carry (`j ∈ {0,1,2}` on a pair cell, `j ∈ {0,1}` on a multiplier), `f + t_j ∉ Λ`.
- `O2` (orbits): for every pair, every `y ∈ K`, every `j ≠ j'` in `{0,1,2}` and `e ∈ {1,2}`: `u_j(y) ≠ u_(j')(y)^(k^e)`, where `u_j(y) = (f_X + a_1 y + t_j)/a_0`.

**Lemma 32.3 [P] (consequences and failure).** (a) Under `O1` no designated leaf is zero, for any limb values; in particular the zero convention of Lemma 3.10 never changes a designated leaf. Under `O1` and `O2`, for every `y` the three elements `u_0(y), u_1(y), u_2(y)` have degree three over `K` and lie in three distinct Frobenius orbits. (b) On the independent tape, `O1` fails at one (cell, count) with probability at most `1/k`, and `O2` fails at one pair with probability at most `6/k`. (c) Over all designated cells of the construction (fewer than `2^20` pairs, `8·19336` multipliers in the ten-block groups) the failure probability of `O1 ∪ O2` is below `2^-40.38` (`order_bits.py`).

*Proof.* (a) A leaf is `f + t_j + h` with `h ∈ Λ`, zero iff `f + t_j ∈ Λ`. `u_j(y) ∈ K` iff `f_X + t_j ∈ K a_0 + K a_1 y ⊆ Λ`, excluded by `O1`; an element of `E \ K` has degree three since `[E:K] = 3` is prime; `O2` excludes conjugacy. (b) `β` is uniform on `E` and independent of every other challenge and of the placement, and `f = β + c`. `O1`: `f + t_j` is uniform on `E`, in `Λ` with probability `|Λ|/q = k²/q = 1/k`. `O2`: fix `y`; `w = (f_X + a_1 y)/a_0` is uniform on `E` (given `a_0 ≠ 0`), and the condition is `w + τ_j = (w + τ_(j'))^(k^e)` with `τ_j = t_j/a_0`, that is `w^(k^e) - w = τ_j - τ_(j')^(k^e)`. The map `w ↦ w^(k^e) - w` is `K`-linear with kernel the fixed field of the `e`-th power of the Frobenius of `E/K`, which is `K` for `e = 1, 2`, so the equation has `0` or `k` solutions: probability at most `k/q = 1/k²`. The union over `y ∈ K` gives `1/k`, and the condition for `(j, j', e)` is the condition for `(j', j, 3-e)`, so there are six conditions. (c) Per pair `O1` costs `6/k` (two cells, three counts) and `O2` `6/k`; per multiplier `2/k`. ∎

**Definition 32.4 (energy).** For a random variable `U` on a finite abelian group `Γ`, `𝓔(U) = Σ_(λ ∈ Γ^) |𝔼 λ(U)|² = |Γ| Σ_u Pr[U = u]²`, the second form by Plancherel. `𝓔(U) ≥ 1`, with equality iff `U` is uniform, and `𝓔(U) - 1` is the sum used in Lemma 3.1. Energies conditional on cells are written `𝓔(U | cells)`; all energies of product pairs below are on `G`.

**Lemma 32.5 [P] (energy rule).** Let `U` be a random variable on `Γ` and `h` a random variable on the same space with `|h| ≤ 1`.

1. `Σ_λ |𝔼[h λ(U)]|² ≤ 𝓔(U)`, with equality for `h = 1`.
2. If `U_1, U_2` are independent on `Γ` (written multiplicatively), `𝓔(U_1 U_2) ≤ min(𝓔(U_1), 𝓔(U_2))`.
3. If `(h_1, U_1)` and `(h_2, U_2)` are independent with `|h_i| ≤ 1`, then `Σ_λ |𝔼[h_1 λ(U_1)]| |𝔼[h_2 λ(U_2)]| ≤ (𝓔(U_1) 𝓔(U_2))^(1/2)`.

*Proof.* (1) `𝔼[h λ(U)] = Σ_u 𝔼[h 1_(U=u)] λ(u)`, so by Plancherel the left side is `|Γ| Σ_u |𝔼[h 1_(U=u)]|² ≤ |Γ| Σ_u Pr[U=u]²`. (2) `𝔼 λ(U_1 U_2) = 𝔼 λ(U_1) 𝔼 λ(U_2)` and `|𝔼 λ(U_i)| ≤ 1`. (3) Cauchy-Schwarz, then (1) for each factor. ∎

## 3. Products of pairs: one pair, a product-only group

**Lemma 32.6 [C] (one pair; imports Lemma 3.5(4), Weil).** Let a pair pass `O1` and `O2`, let `χ` be a nontrivial character of `G` and `ε ∈ {±1}`. Conditionally on `Y` and on the high limb `y` of `X`, `𝔼_z |(χ(v_0) + ε χ(v_1))/2|² ≤ ρ`, `ρ = (1 + 8/√k)/2`. Consequently, for `n` pairs with independent cells and the product pair `V = F · Π_i v^(i)_(o_i)` (`F ∈ G` fixed), every sign `ε(o) = (-1)^(c·o)` and every `χ ≠ 1`, `𝔼_cells |𝔼_o ε(o) χ(V)|² ≤ ρ^n`, and `𝔼_cells 𝓔(V | cells) ≤ 1 + ((q-1)² - 1) ρ^n`.

*Proof.* `|(χ(v_0) + ε χ(v_1))/2|² = (1 + ε Re χ(v_1/v_0))/2` since `|χ| = 1`. Write `χ = (χ_1, χ_2)`. Then `χ(v_1/v_0) = c_Y · χ_1((X̂+t_1)/(X̂+t_0)) χ_2((X̂+t_2)/(X̂+t_1))` with `c_Y = χ_1((Ŷ+t_0)/(Ŷ+t_1)) χ_2((Ŷ+t_1)/(Ŷ+t_2))` of modulus one (the `Ŷ + t_j` are nonzero by `O1`). With `X̂ + t_j = a_0 (z + u_j)`, `u_j = u_j(y)`, the powers of `a_0` cancel and the `z`-dependent factor is `ω(T + z)`, where for a polynomial `Fp ∈ K[T]` coprime to `Q = m_0 m_1 m_2` (`m_j` the minimal polynomial of `u_j` over `K`) we put `ω(Fp) = conj(χ_1)(Fp(u_0)) · (χ_1 conj(χ_2))(Fp(u_1)) · χ_2(Fp(u_2))`. By Lemma 32.3(a) each `m_j` has degree three and they are distinct, hence coprime, and `Fp ↦ (Fp(u_j))_j` is the Chinese remainder isomorphism `(K[T]/Q)* ≅ (E*)³`; so `ω` is a Dirichlet character modulo the squarefree `Q` of degree 9, and `T + z` is a unit for every `z ∈ K` because `u_j ∉ K`. `ω` is principal only if `conj(χ_1)` and `χ_2` are trivial, that is `χ = 1`. Lemma 3.5(4) gives `|Σ_(z ∈ K) ω(T+z)| ≤ 8√k`, so `𝔼_z (1 + ε Re χ(v_1/v_0))/2 ≤ ρ`. For `n` pairs, `𝔼_o ε(o) χ(V) = χ(F) Π_i (χ(v^(i)_0) + ε_i χ(v^(i)_1))/2` because the bits are independent; take squared moduli and the expectation over the independent pair cells, one low limb at a time. The energy is `1` plus the sum over the `(q-1)² - 1` nontrivial `χ`. ∎

*Remark (equal words).* If the two cells of a pair hold the same word (`Ŷ = X̂ + u` with public `u`), `z` enters six factors, `Q` has degree 18 under the six-element test of `paired-reads.md`, and `8/√k` becomes `17/√k`. Every numeric check of `order_bits.py` is run with both constants and passes with both, with the figure each statement gives for each constant (Lemma 32.7 states a weaker figure for `17/√k`). The current placement uses independent inputs at every marked position, hence different words.

**Lemma 32.7 [C] (product-only group; this is section 30 Lemma 8.4).** Let `n` pairs pass `O1`, `O2`, with independent cells, let `V` be their product pair times a fixed `F ∈ G`, and let `A(o) = a + A_lin o` be an affine binary map of the bits whose linear part `A_lin` is fixed before the cells and bits are drawn (a function of the tape, the list and the placement) and whose image `Δ = im A_lin` has binary dimension at most `d`. Then

`𝔼_cells TV( (A(o), V) | cells ; U_(a+Δ) × U_G ) ≤ (1/2) (2^d ((q-1)² - 1) ρ^n)^(1/2)`.

With `n = d + 768` the bound increases with `d` (`2^d ρ^(d+768) = (1 + 8/√k)^d ρ^768`), and for every `d ≤ 4224` it is below `2^-192.99999` with the constant `8/√k` (different words, the current placement; `2^-192.9999933` at `d = 4224`) and below `2^-192.9999` with `17/√k` (equal words; `2^-192.9999863` at `d = 4032` and `2^-192.9999857` at `d = 4224`, so not below `2^-192.99999`). `order_bits.py` checks both figures. "At most `2^-193`" in section 30 was not literally true; the `2^-192` used in the budget holds with either constant.

*Proof.* The energy of `(A_lin o, V)` on `Δ × G` given the cells is `Σ_(μ ∈ Δ^, χ ∈ G^) |𝔼_o μ(A_lin o) χ(V)|²`. The term `(1,1)` is `1`. For `μ ≠ 1, χ = 1` the term is `0`: `μ` is nontrivial on `Δ = im A_lin`, so `μ ∘ A_lin` is a nontrivial character of the uniform bits. For `χ ≠ 1` and any `μ` (a sign `(-1)^(c·o)`) the expected term is at most `ρ^n` by Lemma 32.6. Lemma 3.1 (coset form, conditional on the cells) and Jensen over the cells give the bound. ∎

*Why correlated linear side information is allowed.* The comparison law keeps the exact law of `A(o)`, which may be any affine function of the very bits that drive the products. The price is the sum over all `2^d` characters of `Δ`, paid by `n - d` spare bits: `ρ^n 2^d (q-1)² ≈ 2^(384 + d - n)`. What must be excluded is any other nonlinear function of the same bits among the conditioned data (for example the pointer and target products of the reads, import I-H2) and any dependence of `A_lin` on the cells.

## 4. One interval at its own height

Fix a block, an aligned interval `I` of size `s` in it, its order bits `o_I` and its product pair `p(I) = (p^pull, p^push) ∈ G`. For `(a, b) ∈ E² \ {0}` (the *additive test*, `r` the number of nonzero entries), a character `χ` of `G` and a modulus-one function `ℓ` (the *lower twist*) put

`c_I(χ) = 𝔼_(o_I) [ ℓ · ψ(a p^pull + b p^push) · χ(p(I)) ]`.

For `s = 4` the lower twist is a sign `(-1)^(c·o_I)` times a constant. For `s ≥ 16` it is a product over the four quarters of `I` of functions of the bits and cells of that quarter. Lemma 32.15 shows these are exactly the twists that occur.

**Lemma 32.8 [P] (four leaves).** Let `I` have size 4, hold one pair (with independent cells, different words) and two multipliers `U, V`, all passing `O1`. Then for every `χ`, every additive test and every lower twist, `𝔼_cells |c_I(χ)|² ≤ (1 + 1/k + 1/k²)/2 ≤ (1 + 2/k)/2`.

*Proof.* `p^pull(o) = P_o U V`, `p^push(o) = D_o (U+d_0)(V+d_0)`. As in Lemma 32.6, `|c_I(χ)|² = (1 + ε Re(Φ))/2` with `Φ = χ(p(1)/p(0)) ψ(a(p^pull(1) - p^pull(0)) + b(p^push(1) - p^push(0)))`. In `χ(p(1)/p(0))` the multipliers cancel. By Lemma 8.3, `P_0 + P_1 = Δ := d_0 (X̂ + Ŷ)` and `D_0 + D_1 = (t_1 + t_2)(X̂ + Ŷ) = g Δ`, so the additive part is `ψ(Δ (a U V + g b (U+d_0)(V+d_0)))` and `|𝔼 Φ| ≤ 𝔼_(X,Y) |𝔼_(U,V) ψ(Δ((a + gb) U V + g b d_0 (U + V)) + const)|`. `U` and `V` are independent, uniform on translates of `Λ`, independent of `X, Y`.

*Case `a + gb ≠ 0`.* Put `c = (a + gb) Δ`. `ψ = ψ_K ∘ Tr_(E/K)` with `ψ_K(x) = (-1)^(Tr_(K/GF(2)) x)`. For fixed `U`, the exponent is `K`-affine in `V ∈ V_0 + Λ` with linear part `h ↦ Tr_(E/K)((c U + g b d_0) h)`, and the mean over `V` is `0` unless this functional vanishes on `Λ`. The bilinear form `B(u, h) = Tr_(E/K)(c u h)` on `Λ × Λ` is nonzero when `c ≠ 0`: the products `Λ·Λ` span `E` over `K` (scaled by `a_0^(-2)` they contain `1, θ, θ²` with `θ = a_1/a_0 ∉ K`, a basis by Lemma 11.2(c)), and `Tr_(E/K)(c ·)` is a nonzero functional. So the left kernel of `B` in `Λ` has dimension at most one, and the set of `U` in its translate for which the functional vanishes is empty or a coset of that kernel: probability at most `k/k² = 1/k`. If `c = 0`, i.e. `X̂ + Ŷ = 0`, bound by one; `X̂ + Ŷ` is uniform on a translate of `Λ` (the first cell is independent of the second), so this has probability at most `1/k²`. Hence `|𝔼 Φ| ≤ 1/k + 1/k²`.

*Case `a = gb`, both nonzero.* The exponent is `Tr(g b d_0 Δ (U + V)) + const`. Its mean over `U` is zero unless `g b d_0 Δ ∈ Λ^⊥`, a `K`-line. `Δ = d_0 (X̂ + Ŷ)` ranges uniformly over a translate of the plane `d_0 Λ`, so `g b d_0 Δ` ranges over a translate of a plane, and it meets the line `Λ^⊥` in at most `k` points: probability at most `1/k`.

So `𝔼 |c_I(χ)|² ≤ (1 + 1/k + 1/k²)/2`. ∎

**Lemma 32.9 [P] (distinct products).** Let `n` pairs pass `O1`, with first-cell low limbs `z = (z_i)` uniform and independent and all other limbs fixed. Put `π(o) = Π_i (X̂_i + t_(o_i))(Ŷ_i + t_(1-o_i))` and `π'(o) = Π_i (X̂_i + t_(1+o_i))(Ŷ_i + t_(2-o_i))`. For `o ≠ o'`, `Pr_z[π(o) = π(o')] ≤ n/k` and `Pr_z[π'(o) = π'(o')] ≤ n/k`.

*Proof.* As a polynomial in `z` with coefficients in `E`, `π(o) = C(o) Π_i (a_0 z_i + X̂_i(0) + t_(o_i))` with `C(o) = Π_i (Ŷ_i + t_(1-o_i)) ≠ 0` (`O1`). Pick `j` with `o_j ≠ o'_j`. Over the field `E(z_i : i ≠ j)` both `π(o)` and `π(o')` have degree one in `z_j`, with roots differing by `(t_0 + t_1)/a_0 ≠ 0`, so `π(o) - π(o')` is a nonzero polynomial of total degree at most `n`. Writing it in a `K`-basis of `E`, one of its three `K`-coordinates is a nonzero polynomial over `K` of degree at most `n` and degree at most one in each variable, so it is nonzero as a function and the Schwartz-Zippel bound over `K^n` gives `n/k`. The push side is the same with `t_1 ≠ t_2`. ∎

**Lemma 32.10 [P] (a product of multipliers).** Let `m_1,…,m_N`, `N ≥ 3`, be independent, `m_i` uniform on a translate `c_i + Λ`, with `c_i + Λ` and `c_i + d_0 + Λ` missing zero (`O1`), and `(A, B) ∈ E² \ {0}`. Then `|𝔼 ψ(A Π_i m_i + B Π_i (m_i + d_0))| ≤ (N-1)/k`.

*Proof.* Write `m_i = c_i + a_0 z_i + a_1 y_i` with `(z_i, y_i)` uniform on `K²`, and `φ(z, y) = Tr_(E/K)(A Π m_i + B Π (m_i + d_0)) ∈ K[z, y]`. It has degree at most one in each variable and total degree at most `N`.

*`φ` is not constant.* Suppose it is constant on `Π_i (c_i + Λ)`. Expanding in `m_1`, `φ = Tr_(E/K)(m_1 W_1) + Tr_(E/K)(B d_0 Π_(i≥2)(m_i + d_0))` with `W_1 = A Π_(i≥2) m_i + B Π_(i≥2) (m_i + d_0)`; constancy in `m_1 ∈ c_1 + Λ` forces `W_1 ∈ Λ^⊥` for all `m_2,…,m_N`. Expanding `W_1 = m_2 W_2 + B d_0 Π_(i≥3)(m_i + d_0)` with `W_2 = A Π_(i≥3) m_i + B Π_(i≥3)(m_i + d_0)`, and subtracting two values of `m_2`, `W_2 Λ ⊆ Λ^⊥`; since `dim_K Λ^⊥ = 1` and `W_2 Λ` has dimension two when `W_2 ≠ 0`, `W_2 = 0` for all `m_3,…,m_N`. Expanding `W_2 = m_3 W_3 + B d_0 Π_(i≥4)(m_i + d_0)` the same way gives `W_3 = 0` and `B d_0 Π_(i≥4)(m_i + d_0) = 0` for all values. Choosing every `m_i + d_0 ≠ 0` (possible, `O1`) gives `B = 0`, and then `W_3 = A Π_(i≥4) m_i = 0` with every `m_i ≠ 0` gives `A = 0`. Contradiction.

*Averaging.* `φ` is nonconstant as a function, hence (degree at most one in each variable) as a polynomial; take a variable `v` occurring in a nonconstant monomial and write `φ = v γ + η` with `γ ≢ 0` of degree at most `N - 1` in the other variables. `𝔼_v ψ_K(v γ + η) = 0` when `γ ≠ 0` and `v` is uniform on `K` independent of the others, so `|𝔼 ψ| ≤ Pr[γ = 0] ≤ (N-1)/k` by Schwartz-Zippel. ∎

*Remark.* Holding `N - 3` multipliers fixed (nonzero, by `O1`) and averaging only three gives `2/k`. The placement provides six multipliers; the text uses `N = 6`, `5/k`, the constant of `tree-energy.md`.

**Lemma 32.11 [P] (larger interval).** Let `s ≥ 16` and let `I` hold `n` pairs in its first quarter and `N = 6` multipliers outside its first quarter, every other leaf of `I` being fixed and nonzero (conditioned data, zero convention), all designated cells passing `O1`. Then for every `χ`, every additive test and every lower twist (a product over quarters, with the quarters other than the first free of bits), `𝔼_cells |c_I(χ)|² ≤ 2^-n + (n+5)/k`.

*Proof.* Write `p^pull(o) = F π(o) M`, `p^push(o) = F' π'(o) M'` with `F, F'` the fixed leaves of `I`, `M = Π m_i`, `M' = Π (m_i + d_0)`, `π, π'` as in Lemma 32.9. The lower twist is `ℓ_1(o, first-quarter cells) · ℓ_2(other cells)`. Then `|c_I(χ)|² = 2^(-2n) Σ_(o,o') ℓ_1(o) conj(ℓ_1(o')) χ(π(o)/π(o'), π'(o)/π'(o')) ψ(A M + B M')` with `A = a F (π(o) - π(o'))`, `B = b F' (π'(o) - π'(o'))`, since `ℓ_2`, `M` and `M'` cancel from the modulus-one factors. For `o = o'` bound the term by one. For `o ≠ o'`, average first over the multipliers, which are independent of the first quarter: the inner mean has modulus at most `5/k` if `(A, B) ≠ 0` (Lemma 32.10) and at most one otherwise; `(A, B) = 0` forces `π(o) = π(o')` (if `a ≠ 0`) or `π'(o) = π'(o')` (if `b ≠ 0`), probability at most `n/k` (Lemma 32.9). So each such term has expected modulus at most `(n+5)/k`. ∎

**Lemma 32.12 [P] (two marked quarters).** Let `s ≥ 4096` and let `I` hold pairs only in its first two quarters `Q_1, Q_2`, with product pairs `V_1, V_2`, every other leaf fixed and nonzero, all designated cells passing `O1`. For every `χ`, every additive test with `r` nonzero entries and every lower twist (product over quarters), pointwise in the cells,

`|c_I(χ)|² ≤ (q/(q-1)²)^r 𝓔(V_1 | cells) 𝓔(V_2 | cells)`.

*Proof.* On `G` expand `ψ(a x + b y) = Σ_θ ψ̂(θ) θ(x, y)` with `ψ̂(θ_1, θ_2) = γ_a(θ_1) γ_b(θ_2)`, `γ_a(θ) = (q-1)^(-1) Σ_(x ∈ E*) ψ(a x) conj(θ)(x)`. For `a ≠ 0`, `|γ_a(θ)|` is `√q/(q-1)` for `θ ≠ 1` and `1/(q-1)` for `θ = 1` (Lemma 3.5(2)); for `a = 0`, `γ_0(θ) = 1_(θ = 1)`. So `|ψ̂(θ)| ≤ (√q/(q-1))^r` for all `θ`. With `p(I) = F V_1 V_2` and the twist `ℓ_1 ℓ_2 ℓ_rest`, `c_I(χ) = Σ_θ ψ̂(θ) (θχ)(F) ℓ_rest f_1(θχ) f_2(θχ)`, `f_i(η) = 𝔼[ℓ_i η(V_i)]`. Hence `|c_I(χ)| ≤ (√q/(q-1))^r Σ_η |f_1(η)| |f_2(η)|`, and Lemma 32.5(3) bounds the sum by `(𝓔(V_1) 𝓔(V_2))^(1/2)`. ∎

## 5. The ten-block comparison

### 5.1 The data

**Definition 32.13 (the ten blocks, `combined.md`, `cut.md`, `tree-energy.md`).** Fix a first selected column and its quarter `L₁` of `M/4 = 2^20` calls, cut into sixteen blocks of `B = 2^16`. Physical block numbers are in `L₁`.

| Block | Role | Order pairs | Multipliers |
| --- | --- | --- | --- |
| 1 | initial | rows `16j`, `j < 4096`; rows `16j+2, 16j+4, 16j+8`, `j < 320`: `n_0 = 5056` | none |
| 0, 2, 3, 4, 5 | height `s = 4, 16, 64, 256, 1024` | the first `4m` aligned intervals of size `s`, `n` pairs at the start of each; 768 reserve pairs in the last 2048 rows | `2` per interval at `s = 4` (its other two rows), `6` per interval otherwise (from the start of its second quarter) |
| 6 | height 4096 | intervals 0 to 11: 512 pairs at the start of each of their first two quarters; 768 reserve pairs at the start of interval 12 | none |
| 7, 8, 12 | height 16384 | each of the four intervals: 512 pairs at the start of each of its first two quarters | none |

with `(s, n, m) = (4, 1, 800), (16, 2, 400), (64, 8, 100), (256, 32, 25), (1024, 56, 14)`. All these cells are designated, every unmarked leaf of the ten blocks is conditioned on, and an interval's *child position* is its index modulo four. The fits (`4ms + 2048 ≤ B`, the `n` pairs inside the first quarter, the multipliers after it, `13·4096 ≤ B`) are checked by `order_bits.py`.

The *retained data* `R(o)` of the comparison, given everything else, are:

- the ten block product pairs `V_b ∈ G` (pull and push products of the block in this column);
- for each height `s ∈ {4, 16, …, 16384}`, child position `c` and side `σ ∈ {pull, push}`, the weighted sum `F_(s,c,σ) = Σ_i e(x_low, i) p_s(4i+c)` of section 30 Definition 7.1 over the sector, which is a constant plus the sum of the ten blocks' contributions (56 elements of `E`);
- `A(o)`: the count contributions of the ten blocks' bits to the lane symbols at the queries `V_col` where `L₁` is visible, to the column's terminal value at `χ`, and to the two residue sums `S_0, S_2` of `L₁` at `ζ` (section 30 Proposition 8.6). It is affine in the bits with linear part a function of the tape and the list.

The comparison law is: `A` with its exact law (uniform on `a + Δ`, `Δ` the image of its linear part), independent uniform `V_b ∈ G`, independent uniform `F ∈ E^56`.

### 5.2 Factorization over blocks

Index the blocks by `b ∈ 𝔅`, `|𝔅| = 10`, with bits `o^(b)` and cells `ξ^(b)`, independent across blocks (I-cells). Write `A(o) = a + Σ_b A_b o^(b)`, `Δ = Σ_b im A_b`, `F = F^0 + Σ_b F^(b)` with `F^(b)` a function of `(o^(b), ξ^(b))`, and `F_s ∈ E^8` its part at height `s`. A character of the target group `Γ = Δ × G^𝔅 × E^56` is `(μ, χ, κ)` with `μ ∈ Δ^`, `χ = (χ_b)`, `κ = (κ_s)_s`, `κ_s ∈ E^8`, acting on `F` by `ψ(⟨κ, F⟩)`. For a block put

`c_b(μ, χ_b, κ) = 𝔼[ μ(A_b o^(b)) χ_b(V_b) ψ(⟨κ, F^(b)⟩) | ξ^(b) ]`,  `Θ_b(μ, κ) = Σ_(χ_b) |c_b(μ, χ_b, κ)|²`,  `J_b = Θ_b(1, 0) = 𝓔(V_b | ξ^(b))`.

For a set `S ⊆ 𝔅` and `j ∈ {0,…,7}` let `R_S^(j) = (Σ_(b∈S) A_b o^(b), (V_b)_(b∈S), (Σ_(b∈S) F^(b)_(s_i))_(i ≤ j))` on `Γ_S^(j) = Δ × G^S × E^(8j)`, with `s_1 = 4 < … < s_7 = 16384`.

**Lemma 32.14 [P] (factorization).** Given the cells:

1. `𝓔(R_S^(j)) = Σ_(μ, κ_(≤j)) Π_(b ∈ S) Θ_b(μ, (κ_(≤j), 0))`, and the energy of `R - (a, 1, F^0)` on `Γ` is `T := 𝓔(R_𝔅^(7))`.
2. For every `κ_(>j)`: `Σ_(μ, κ_(≤j)) Π_(b ∈ S) Θ_b(μ, (κ_(≤j), κ_(>j))) ≤ 𝓔(R_S^(j))`.
3. `Θ_b(μ, κ) ≤ J_b` for all `μ, κ`.

*Proof.* Since `μ` is a character of `Δ ⊇ im A_b`, `μ(Σ_b A_b o^(b)) = Π_b μ(A_b o^(b))`, and `⟨κ, Σ_b F^(b)⟩` and `Π_b χ_b(V_b)` split over blocks; the bits of different blocks are independent given the cells. So for the modulus-one weight `h = ψ(⟨κ_(>j), Σ_(b∈S) F^(b)_(>j)⟩)`, `𝔼[h · (μ, χ_S, κ_(≤j))(R_S^(j))] = Π_(b∈S) c_b(μ, χ_b, (κ_(≤j), κ_(>j)))`. Summing the squared modulus over `χ_S` gives `Π_b Θ_b`. With `h = 1` this is (1), and Lemma 32.5(1) gives (2). For (3), `Θ_b(μ, κ) = Σ_(χ_b) |𝔼[h' χ_b(V_b) | ξ^(b)]|²` with the modulus-one weight `h' = μ(A_b o^(b)) ψ(⟨κ, F^(b)⟩)`, so Lemma 32.5(1) bounds it by `𝓔(V_b | ξ^(b)) = J_b`. The constants `a, F^0` only contribute a phase of modulus one. ∎

### 5.3 The recursion over heights

**Theorem 32.15 [P] (energy recursion).** Let `{b_0} = S_0 ⊂ S_1 ⊂ … ⊂ S_7 = 𝔅` and `New_j = S_j \ S_(j-1)`. For `j ≥ 1` and `κ_j ∈ E^8 \ {0}` put

`β_j(κ_j) = max_(μ, κ_(<j)) Π_(b ∈ New_j) 𝔼 Θ_b(μ, (κ_(<j), κ_j, 0))`,  `Φ_j = Π_(b ∈ New_j) 𝔼 J_b + Σ_(κ_j ≠ 0) β_j(κ_j)`,

the expectations over the cells of the new blocks. Then `𝔼 T ≤ 𝔼 𝓔(R_(S_0)^(0)) · Π_(j=1)^7 Φ_j`, and

`𝔼_cells TV( R | cells ; U_(a+Δ) × U_G^𝔅 × U_E^56 ) ≤ (1/2) (𝔼 T - 1)^(1/2)`.

*Proof.* Put `𝓔_j = 𝓔(R_(S_j)^(j))`, a function of the cells of `S_j`. By Lemma 32.14(1), splitting by `κ_j`,

`𝓔_j = Σ_(κ_j) Σ_(μ, κ_(<j)) [Π_(b ∈ S_(j-1)) Θ_b(μ, (κ_(<j), κ_j, 0))] · [Π_(b ∈ New_j) Θ_b(μ, (κ_(<j), κ_j, 0))]`.

The first bracket depends only on the cells of `S_(j-1)`, the second only on those of `New_j`, which are independent; take the expectation over the new cells inside. For `κ_j = 0` bound the second bracket's expectation by `Π 𝔼 J_b` (Lemma 32.14(3)); the remaining sum is exactly `𝓔_(j-1)`. For `κ_j ≠ 0` bound it by `β_j(κ_j)`, uniformly in `(μ, κ_(<j))`; the remaining sum is at most `𝓔_(j-1)` by Lemma 32.14(2) with `κ_(≥ j) = (κ_j, 0)` on `S_(j-1)`. So `𝔼_new 𝓔_j ≤ Φ_j 𝓔_(j-1)`, and induction gives the product since `T = 𝓔_7`. The distance is Lemma 3.1 (coset form) conditional on the cells, `TV² ≤ (T - 1)/4`, and Jensen. ∎

The order of the heights and the choice of `S_j` are a device of the proof: the statement compares all seven heights at once. The point is the order of the two operations in each step: the expectation over the new cells is taken for each fixed lower character before the sum over lower characters, which is then bounded by the old energy rather than counted. Counting it would cost `2^d q^48`.

### 5.4 The per-height bounds

Take `b_0` the initial block, `New_j = {b(s_j)}` for `j ≤ 6` (the block of height `s_j`) and `New_7` the three blocks of height 16384. Write `base = 1 + (q-1)² ρ^768`, `small = 1 + (q-1)² ρ^512` and `G_q = q/(q-1)²`. For `κ_s ∈ E^8` let `C(κ_s)` be the set of child positions `c` with `(κ_(s,c,pull), κ_(s,c,push)) ≠ 0` and `r_c` the number of nonzero entries there.

**Proposition 32.16 [C] (the inputs of Theorem 32.15; imports I-cells, Lemma 3.5(4)).** On tapes passing `N`, `O1`, `O2`:

1. `𝔼 J_b ≤ base` for every block of `New_j` (each has at least 768 pairs; Lemma 32.6).
2. If `im A_(b_0) = Δ` (the span condition, Lemma 32.18), `𝔼 𝓔(R_(S_0)^(0)) ≤ 1 + 2^d ((q-1)² - 1) ρ^5056` with `d = dim Δ ≤ 4224`.
3. For `s_j ≤ 1024`: `β_j(κ_s) ≤ base · Π_(c ∈ C(κ_s)) γ_s^(m_s)`, with `γ_4 = (1 + 2/k)/2` and `γ_s = 2^(-n_s) + (n_s + 5)/k` for `s ≥ 16`.
4. For `s = 4096`: `β_6(κ) ≤ base · small^24 · G_q^(3 Σ_c r_c)`.
5. For `s = 16384`: `β_7(κ) ≤ small^21 · G_q^(3 (r - min_c r_c))`, `r = Σ_c r_c`.

*Proof.* (1) Lemma 32.6 for `J_b = 𝓔(V_b | cells)`, the unmarked leaves being fixed nonzero factors.

(2) `𝓔(R_(S_0)^(0)) = Σ_(μ, χ) |𝔼_o μ(A_(b_0) o) χ(V_(b_0))|²`. By the span condition `μ ∘ A_(b_0)` is a nontrivial character of the bits for `μ ≠ 1`, so the terms with `χ = 1, μ ≠ 1` vanish, and the terms with `χ ≠ 1` have expectation at most `ρ^5056` (Lemma 32.6 with the sign `μ ∘ A_(b_0)`).

(3) In the block `b = b(s)` and with `κ = (κ_(<j), κ_s, 0)`, every factor of `c_b` splits over the size-`s` intervals `I` of the block: the sign `μ ∘ A_b` splits over pairs; a lower height `s' < s` contributes `Σ_J e(J) ⟨κ_(s'), p_(s')(J)⟩` over intervals `J` of size `s'`, each inside one size-`s` interval and, for `s ≥ 16`, inside one quarter of it; height `s` contributes `e(I) ⟨κ_(s,c(I)), p_s(I)⟩` for each `I`; `χ(V_b) = Π_I χ(p(I))`; no height above `s` occurs. So `c_b(μ, χ, κ) = Π_I c_I(χ)` with `c_I` as in section 4, the additive test of `I` being `e(I) κ_(s, c(I))` (nonzero when `c(I) ∈ C(κ_s)`, since `e(I) ≠ 0` by `N`) and its lower twist of the form required there. The cells of different intervals are independent, so `𝔼 Θ_b = Σ_χ Π_I 𝔼 |c_I(χ)|²`. Bound by one the factors of unmarked intervals and of marked intervals at inactive positions; bound the active marked ones by Lemma 32.8 (`s = 4`) or 32.11 (`s ≥ 16`), uniformly in `χ`; for the reserve, `Π_(I ⊆ res) c_I(χ) = 𝔼[h_res χ(V_res)]` with `|h_res| = 1`, so `Σ_χ 𝔼 Π_(I ⊆ res) |c_I(χ)|² ≤ 𝔼 𝓔(V_res) ≤ base` by Lemma 32.5(1) and Lemma 32.6. Hence `𝔼 Θ_b ≤ base · Π_(c ∈ C) γ_s^(m_s)` for every `(μ, κ_(<j))`.

(4) The same splitting with the 16 intervals of size 4096; for the three active intervals at each `c ∈ C`, Lemma 32.12 gives the pointwise bound `G_q^(r_c) 𝓔(V_(Q_1)) 𝓔(V_(Q_2))`, whose expectation is at most `G_q^(r_c) small²` (independent quarters of 512 pairs); the reserve (interval 12) is summed over `χ` as in (3).

(5) A block of height 16384 consists of four intervals `I_0,…,I_3`, one per child position. Let `c_0` minimize `r_c`. Pointwise, `Θ_b = Σ_χ Π_c |c_(I_c)(χ)|² ≤ Π_(c ≠ c_0) G_q^(r_c) 𝓔(V_(c,1)) 𝓔(V_(c,2)) · Σ_χ |c_(I_(c_0))(χ)|²`, and `Σ_χ |c_(I_(c_0))(χ)|² ≤ 𝓔(V_(I_(c_0))) ≤ 𝓔(V_(c_0,1))` by Lemma 32.5(1) and (2). The expectation is at most `G_q^(r - r_(c_0)) small^7`; multiply over the three independent blocks. ∎

**Theorem 32.17 [C] (section 30 Lemma 8.5; imports I-cells, I-place, Lemma 3.5(4)).** Fix a first selected column, the tape, the list and the placement, and condition on every cell and bit outside the designated cells and order bits of the ten blocks. On the tests `N`, `O1`, `O2` and the span event of Lemma 32.18,

`𝔼_cells TV( R | cells ; U_(a+Δ) × U_G^10 × U_E^56 ) ≤ (1/2)(𝔼 T - 1)^(1/2) < 2^-190.68`,

and the energy excess `𝔼 T - 1` is below `2^-379.36`. The same holds with `17/√k` and with `(2n+5)/k` in place of `(n+5)/k`.

*Proof.* Theorem 32.15 with Proposition 32.16. Summing (3) over `κ_s ≠ 0` gives `Σ_(∅ ≠ C ⊆ {0,1,2,3}) (q²-1)^|C| γ_s^(m_s |C|) = (1 + (q²-1) γ_s^(m_s))^4 - 1`, since each active position has `q² - 1` coefficient pairs. Summing (4) over the `C(8,r)(q-1)^r` vectors of support size `r` gives `Σ_r C(8,r)(q-1)^r G_q^(3r)`. For (5) `order_bits.py` sums over all 255 supports; `min_c r_c ≤ ⌊r/4⌋` gives `3(r - min_c r_c) ≥ r + 2`, so each term is at most `C(8,r)(q-1)^r G_q^(r+2) ≈ C(8,r) q^-2`. The product is evaluated exactly by `order_bits.py`. ∎

**Table 32.1 (savings per active child position, recomputed).** `-log₂ γ_s^(m_s)`:

| `s` | `n` | `m` | multipliers | bound used | saving, `(n+5)/k` | saving, `(2n+5)/k` | `tree-energy.md` |
| ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: |
| 4 | 1 | 800 | 2 | `((1+2/k)/2)^800` | 800.000 | 800.000 | 790 |
| 16 | 2 | 400 | 6 | `(2^-2 + ·/k)^400` | 800.000 | 800.000 | 790 |
| 64 | 8 | 100 | 6 | `(2^-8 + ·/k)^100` | 800.000 | 800.000 | 790 |
| 256 | 32 | 25 | 6 | `(2^-32 + ·/k)^25` | 800.000 | 800.000 | 790 |
| 1024 | 56 | 14 | 6 | `(2^-56 + ·/k)^14` | 779.683 | 776.398 | 770 |

The height 1024 contributes about `4 q² 2^-776 = 2^-390` to the excess and the lower heights much less; the heights 4096 and 16384 contribute about `8 q^-2 = 2^-381` each (supports of size one); the nine product energies `base` and the base block contribute about `9·2^-384`. Together `2^-379.36`.

### 5.5 Use in the hybrid

**Corollary 32.17a [C] (step 1 of section 30 Proposition 8.7).** Assume I-H2. In the hybrid after `H_2`, conditionally on everything outside the ten blocks of the column, every datum of the algebraic transcript is a function of `R(o)` and of randomness independent of these bits. Replacing `R` by the comparison law, jointly with the call cells as side information, changes the joint law by at most `2^-190.68` integrated over the designated cells, whose marginal is not changed; the eight columns are processed one at a time, each conditioning on the bits of the columns not yet processed, for `8·2^-190.68 < 8·2^-170`. After the eight steps the 56 sums of every KECCAK sector (each sector contains exactly one first selected column), each first column's terminal value, its `L₁` residue sums and the lane symbols of its lane at `V_col` are fresh uniform, independent of every other bit, so they absorb as translates all later contributions to the same coordinates.

*Proof.* Conditional on everything else, the retained data are `R(o)` translated by constants, and the comparison law translated by constants is the comparison law (uniform on `E`, on `G` and on the full coordinate space `W_col` of Lemma 32.18 when `Δ = W_col`). Prop 13.2(b) of section 30 integrates the bound. ∎

## 6. The span condition

**Lemma 32.18 [P given `H`] (the first block spans the count data).** Let `V_col = {t : x_t ≥ 2^21}` for columns `0, 4, 12, 20, 24, 28` and `V_col = {t : x_t ≥ 2^22}` for columns `9, 17`, and `W_col = K^(V_col) × E³` (lane symbols at `V_col`, terminal, `S_0`, `S_2`).

1. Every entry of `L₁` of the column is visible at `x_t` iff `t ∈ V_col`; so the ten blocks' bits map into `W_col` and `Δ ⊆ W_col`.
2. Let `S_col` be the tape event of the proof below. If the list satisfies `H` (fast route) or `V_col = ∅` (every query below the threshold, for instance the low route), then on `S_col` the initial block's map `A_(b_0)` is onto `W_col`; in particular `im A_(b_0) = Δ = W_col`.
3. On the independent tape at any fixed list, `Pr[S_col fails] < 2^-41.53`, and below `2^-38.53` for the eight columns (`order_bits.py`).

*Proof.* (1) `L₁` occupies lane offsets `[base_L, base_L + 2^20)` with `base_L = 3·2^20` (a column starting its lane) or `2^22 + 3·2^20` (columns 9, 17, second quarter of lanes 52, 54). By Lemma 2.4 the entry at offset `c` is visible iff `c < 2^(ℓ_t+1)`. Since `2^21 ≤ base_L` and `base_L + 2^20 = 2^22` in the first case (`2^22 < base_L`, `base_L + 2^20 = 2^23` in the second), every entry of `L₁` is visible iff `ℓ_t ≥ 21` (resp. `22`).

(2) Normalize the coordinates. A swap at a pair with first row `ρ` of `L₁` (block offset `2^16` for the initial block) adds to the symbol at `x_t` the amount `(1+g)(φ_c(x_t) + φ_(c+1)(x_t)) = (1+g)(1+x_t) φ_(c_0)(x_t) φ_r(x_t)` with `c = c_0 + r`, `c_0 = base_L + 2^16`, `r < 2^16` the row offset in the block (Lemma 2.4: disjoint bits; `φ_(c+1) = φ_c Ŵ_0` and `Ŵ_0(x) = x`). Divide row `t` by the nonzero `K`-scalar `(1+g)(1+x_t)φ_(c_0)(x_t)`, a `GF(2)`-linear bijection of `K`. To the terminal it adds `(1+g) e(χ[1..22], R/2)` with `R` the table row (the low coordinate is summed out); for the four families `r = 16j, 16j+2, 16j+4, 16j+8`, `R/2 = R_0 + 8j + δ` with `δ = 0, 1, 2, 4`; divide the terminal coordinate by the common factor `(1+g)(1+χ_1)(1+χ_2)(1+χ_3) e(χ[16..22], ·)`. Then the terminal contributions are `τ_j = e(χ[4..16], j)` (family `16j`) and `θ_1 τ_j, θ_2 τ_j, θ_3 τ_j` (families `+2, +4, +8`), with the *odds* `θ_i = χ_i/(1+χ_i)`. Likewise the residue sums (weights `e(ζ[2..20], R'/4)` in the quarter): families `16j, 16j+4, 16j+8` have residue 0 and contribute to `S_0` the amounts `σ_j, θ'_2 σ_j, θ'_3 σ_j` with `σ_j = e(ζ[4..16], j)`, `θ'_i = ζ_i/(1+ζ_i)`; family `16j+2` has residue 2 and contributes `σ_j` to `S_2`. The lane rows: family `16j` gives the columns `(φ_(16j)(x_t))_(t ∈ V_col)`, the families `+2, +4, +8` give these columns multiplied by the diagonal `D_i = diag(Ŵ_i(x_t))`, `i = 1, 2, 3`, invertible since `x_t ≥ 2^17`. The odds are independent of `χ[4..16]`, `ζ[4..16]` and of each other, and uniform on `E \ {0,1}` under `N`.

*Lane.* The columns `(φ_(16j)(x_t))_t`, `j < 4096`, are the columns of `H`; on `H` their binary span is `K^57`, so its projection onto `K^(V_col)` is onto. For each pair `j` of the families `+2, +4, +8` (diagonals `D_1, D_2, D_3`) fix, from the list alone, a binary combination `y_(i,j)` of family-`16j` pairs whose lane vector is `D_i` times that of pair `j` of family `16j`.

*Stage 1.* Choose 140 independent vectors `y^1,…,y^140` in the kernel of the lane map on family `16j` (dimension at least `4096 - 3648 = 448`), from the list alone. Their terminal values `Σ_j y^i_j τ_j` are binary independent unless some nonempty combination vanishes, that is unless `Σ_(j ∈ Y) e(χ[4..16], j) = 0` for the support `Y ≠ ∅` of some nonzero vector; this is a nonzero multilinear polynomial of degree at most 12, so the failure probability is at most `12·2^140/q`. Then the characters `v = (v_τ, v_0)` of `E²` (through the trace pairing) vanishing on the `(τ, S_0)` image of these kernel vectors form a set `Surv` of at most `2^(384-140) = 2^244` elements, a function of `χ[4..16], ζ[4..16]` and the list.

*Stage 2.* A nonzero functional `(u, v_τ, v_0)` on `K^(V_col) × E²` vanishing on all family-`16j`, `+4` and `+8` columns has `(v_τ, v_0) ∈ Surv \ {0}` (if `(v_τ, v_0) = 0` then `u` kills a spanning set), and for each pair `j` of family `+4`, since `u(D_2 lane_j) = u(lane(y_(2,j))) = -Tr(v·E(y_(2,j)))`,

`Tr(v_τ θ_2 τ_j + v_0 θ'_2 σ_j) = Tr(v · E(y_(2,j)))`,

where `E(y)` is the `(τ, S_0)` value of `y`, free of all odds. On the first 144 pairs `J` of family `+4`: if `v_τ ≠ 0`, condition on `θ'_2`; the map `θ_2 ↦ (Tr(θ_2 v_τ τ_j))_(j ∈ J)` is onto `GF(2)^144` when `{τ_j}_(j∈J)` is binary independent (a low list test, failure at most `12·2^144/q`), so the 144 conditions hold with probability at most `2^48/(q-2)`. If `v_τ = 0` use `θ'_2` and the independence of `{σ_j}_(j ∈ J)`. Family `+8` gives an independent factor through `θ_3` or `θ'_3`. The union over `Surv` costs `2^244 (2^48/(q-2))² = 2^340/(q-2)²`. On success the image of these three families is all of `K^(V_col) × E² × {0}`.

*Stage 3.* A functional vanishing on that image and on family `+2` has `u = 0, v_τ = v_0 = 0` and `Tr(v_2 σ_j) = 0` for the family-`+2` pairs. Take 144 even and 144 odd `j`; with `σ_j = (1+ζ_4) e(ζ[5..16], j/2)` for even `j` and `ζ_4 e(ζ[5..16], (j-1)/2)` for odd `j`, normalized by `1+ζ_4`: if the even list is independent (low list test), at most `2^48` values `v_2` survive it, and for each nonzero one the odd list imposes 144 independent conditions on `θ'_4` (low list test), probability at most `2^48/(q-2)`; union `2^96/(q-2)`.

Six low list tests cost at most `6·12·2^144/q`. The total is `12·2^140/q + 6·12·2^144/q + 2^340/(q-2)² + 2^96/(q-2) < 2^-41.53`. ∎

This is `cut.md`'s argument ("140 tests", offsets 4, 8, 2) written out; with `V_col = ∅` the lane part is void and the same stages apply (`low.md`). The test does not involve cells or bits, and no rank bound conditions on the order bits.

## 7. The other groups and the spare bits

**Proposition 32.19 [C] (product-only groups and their affine data; imports section 30 Proposition 8.6, I-place).** After the eight ten-block comparisons (Corollary 32.17a), every remaining group of order pairs (section 30 Proposition 8.7 step 3) satisfies Lemma 32.7 with the following data and margins, conditionally on all bits outside it.

| Group | Pairs `n` | Retained affine data | `d` | `n - d` |
| --- | ---: | --- | ---: | ---: |
| enlarged groups of columns `0,4,12,20,24,28` in `R₀`, `R₁` | 4800 | lane symbols at queries where `L₁` is invisible (at most 57), two residue sums of the group's quarter | `≤ 57·64 + 2·192 = 4032` | 768 |
| column 8, block 0 of `L₁` | 4992 | lane symbols at `[2^21, 2^22)` and below, terminal, two residue sums | `≤ 57·64 + 3·192 = 4224` | 768 |
| 1152-pair groups (`L₀, R₀, R₁` of first and second columns; column 17's extra groups in `L₀`) | 1152 | two residue sums (terminal and lane absorbed) | `384` | 768 |
| 1344-pair groups (second and remaining columns) | 1344 | terminal and two residue sums (lane absorbed) | `576` | 768 |

Each group's block product pair and affine data are then within `2^-192.99999` of uniform and their exact law (Lemma 32.7 with `8/√k`: the cells of a pair hold different words). The block's lower sums are already absorbed: the sector's 56 sums are fresh uniform after step 1. The lane symbols are absorbed exactly where the lane's first selected column is visible: lanes 50, 51, 53, 55, 56, 57 start with a first selected column, visible from `2^21` (its `L₀` too), while every other column of these lanes sits at offsets at least `2^22`; in lanes 52 and 54 the first selected columns 9 and 17 are visible from `2^22`, so the only columns visible below are 8 and 16 in `[0, 2^22)`: column 16 carries public slot counts, and column 8's group retains its lane data (second row of the table). The first columns' own `R₀`, `R₁` quarters are visible below `2^21` (from `2^19` and `2^20`), hence the enlarged groups retain the lane symbols there.

*Proof.* Lemma 32.7 for each group, with `n = d + 768`. The absorption statements are Lemma 2.4 on the offsets of section 30 Definition 2.6 and Proposition 8.6 (columns `4⌊i/4⌋,…,4⌊i/4⌋+3` in lane `50 + ⌊i/4⌋`, quarters at offsets `0, 2^20, 2^21, 3·2^20`, column `i mod 4` at `2^22 (i mod 4)`), together with Corollary 32.17a: a coordinate drawn fresh and independent of all other bits absorbs any translate. The second columns' terminals are supplied by step 2 of Proposition 8.7 (Lemma 3.3 on the parity-separated `E²` tests), not by this section. ∎

Each order bit belongs to exactly one group (I-place), so no bit is used in two comparisons, and each comparison conditions only on bits of other groups.

## 8. The top of the dereference sector

**Lemma 32.20 [C] (eight sums given six roots; section 30 Proposition 10.7, `read-products.md`; imports I-H2 for the hypotheses).** At size `M/4` the last table sector has per side the sixteen entries `State, State, Code, Code | Q_0, Q_1, T_0, T_1 | H_0, H_1, State, Code | A, B, C, D` (rows 36 to 39, `read-products.md`), the public ones fixed. Suppose, conditionally on the information `Z` retained so far, that the eight variable entries `T_0, T_1, H_0, H_1, A, B, C, D` of each side are independent uniform on `E*`, independent of `Q` and across sides, while `Q` has an arbitrary joint law on the two sides. Let `δ` bound, for each side, `𝔼_Z Σ_Q Pr[Q = · | Z]²`. Then the eight sums `F(c) = w_36 x_(36,c) + … + w_39 x_(39,c)` on both sides, given the six roots `Y = Q_0 Q_1 T_0 T_1`, `Zr = H_0 H_1`, `W = ABCD` (per side) and `Z`, are within

`(1/2)(79/q² + 16δ/q)^(1/2)`

of eight independent uniform elements of `E`.

*Proof.* Characters of the eight sums: `κ ∈ (E^4)²`. Given the roots, the groups `(A,B,C,D)`, `(H_0, H_1)` and, given `Q`, `(T_0, T_1)` (with product `Y/(Q_0 Q_1)`, uniform for each `Q` because `Y` is uniform and independent of `Q`) are independent with given products, independently on the two sides. For a side with `r` nonzero coefficients among `κ_0,…,κ_3`, the `W` group has exactly `r` nonzero coefficients. By Lemma 3.6 and its two-element analogue `𝔼_P |g|² = (1 + (q-2)q²)/(q-1)^4 ≤ 2/q`: the `W` factor's squared modulus is `(q-1)^(-2r)` for `r ≤ 3` and has mean at most `2q^-3` for `r = 4`; a two-element factor is `(q-1)^-2` with one nonzero coefficient and has mean at most `2/q` with two. Jensen in `Q` (allowed: arbitrary law) leaves `𝔼_(Q,Y) |f_Y(Q)|²` for the `T` factor `f_Y(Q)`.

*One side nontrivial, `r ≤ 3`.* Per support: `r = 1`: the `W` factor and the one affected two-element factor give `(q-1)·(q-1)^-2·(q-1)^-2`; `r = 2, 3`: `(q-1)^r (q-1)^(-2r)`. Sum over supports below `7/q²` per side.

*One side, `r = 4`.* Fix `(κ_2, κ_3) ∈ (E*)²` and sum over all `(κ_0, κ_1) ∈ E²`, zeros allowed. The `W` and `Zr` factors together are at most `4q^-4` for every `(κ_0, κ_1)` (cases: both nonzero `2q^-3·2q^-1`; one zero `(q-1)^-6 (q-1)^-2`; both zero `(q-1)^-4`). The `Q, T` factor is `|Σ_Q p(Q) ψ(κ'_0 Q_0 + κ'_1 Q_1) f_Y(Q)|²` with `κ'_c = w_37 κ_c`, and additive orthogonality on `E²` (the energy rule with equality) gives `Σ_(κ_0, κ_1) |…|² = q² Σ_Q p(Q)² |f_Y(Q)|²`, whose mean over `Y` is at most `q² Σ_Q p(Q)² · 2/q = 2qδ`. So the sum over `(κ_0, κ_1)` is at most `8δ/q³`, and over `(κ_2, κ_3)` at most `8δ/q` per side.

*Both sides nontrivial.* Jensen in `Q` jointly on both sides, then the two sides' `W`, `Zr` and `T` factors are independent (the `T` products use independent `Y`), so the sum is at most `(Σ_(κ ≠ 0) b(κ))²` with the one-side preliminary bound `b`, `Σ b ≤ 8(q-1)^4/q^5 + 6/(q-1)² + 8/(q-1)³ < 8/q + 7/q²`; squared below `65/q²`.

Total `14/q² + 65/q² + 16δ/q`, and Lemma 3.1. The argument never draws the two sides' pointer products independently. ∎

**Lemma 32.21 [P] (pointer collision and `T_ptr`, `wide-active.md`).** Use `n = 512` extra pairs of `DEREF` rows at rows 256 to 1279, inside the first pointer block, each with two fresh pointer cells used once, initial count one, distinct fresh zero targets `a_i ≠ b_i` and an independent fair bit choosing which row's pointer holds `g^(a_i)` and which `g^(b_i)`. Suppose the only retained reading of these bits, given everything else, is the pointer terminal value at `χ` (import I-H2: the lane-58 symbols, the sector's lower sums and the memory products were replaced before). Then:

1. The terminal is the affine map `o ↦ Σ_i o_i (g^(a_i) + g^(b_i)) e(χ[1..], i) + const`. Let `T_ptr` be the tape event of the proof. On `T_ptr` its binary rank is 192, so it is uniform on `E` whatever the other bits, and each fiber has `2^320` elements. `Pr[T_ptr fails] ≤ 2·2^112·21/q + 2^160/(q-2) < 2^-31.99`.
2. With the conditional law of the bits uniform on a fiber, the mean of `δ` over the fingerprint challenges (`β` and the tuple weights) satisfies `𝔼 δ ≤ 2^-320 + 2n/q + 4n/q ≤ 3073/q`, for each fixed value of the other challenges, which fix the fiber. The mean over the tuple weights cannot be dropped: for fixed weights two distinct cells of the pairs can have the same fingerprint form, an event of probability of the order `n²/q` over the weights, and then two bit strings can give the same pointer products.
3. The charge of Lemma 32.20, averaged over the fingerprint challenges, is then below `2^-185.21` (`order_bits.py`), and also the form `(1/2)(4096/q² + 32·1025/q²)^(1/2) < 2^-185.41` of section 30 holds once `δ` includes the zero leaves (the larger `δ` is covered by the larger constant of Lemma 32.20 here).

*Proof.* (1) The two rows of a pair differ in their lowest bit, so the sum of their equality weights drops that coordinate, and the swap adds `c_i = g^(a_i) + g^(b_i) ∈ K*` times `e(χ[1..], i)`. Take 112 pairs with `i` even and 112 with `i` odd. Normalize by `(1+χ_1)` resp. `χ_1`: the even piece has values `c_i e(χ[2..], i/2)` and the odd piece `θ c_i e(χ[2..], (i-1)/2)` with the odds `θ = χ_1/(1+χ_1)` independent of `χ[2..]`. A nonempty binary combination within a piece is a nonzero multilinear polynomial in `χ[2..]` (distinct indices, nonzero coefficients `c_i`) of degree at most 21, so each piece is binary independent except with probability `2^112·21/q`. The characters of `E` vanishing on the even piece number `2^80`; for each nonzero one the odd piece imposes 112 independent conditions on `θ`, probability `2^80/(q-2)`; union `2^160/(q-2)`. Then the image is `E` (rank `112 + 80` at least, so 192), and the fiber of each terminal value is a coset of dimension `512 - 192 = 320`.

(2) Two independent draws from the fiber agree with probability `2^-320`. For distinct bit strings `o ≠ o'`, the designated factors of the pointer product on a side are products of the linear forms `β + α·(address of the cell, its value, its count)` in the challenges; each form is monic in `β`, distinct cells have distinct addresses, and a changed bit gives some cell a different value, so the two multisets of forms differ and, by unique factorization in the polynomial ring of the challenges, the two products are distinct polynomials of degree `2n` in `β` and the tuple weights jointly; the other factors are common and nonzero after the zero convention. The fiber and the two draws from it depend on `χ` and the bits only, so they are independent of the fingerprint challenges, which are independent uniform on `E`; for each pair `o ≠ o'`, Schwartz-Zippel over `E` in `β` and the tuple weights gives `2n/q`, and averaging over the two draws (Fubini) gives `2n/q` for the mean. This is where the mean over the weights is used: for fixed weights the two products are polynomials in `β` alone and can coincide. Each of the `2n` designated pointer leaves of a side takes one of two values, each zero with probability `1/q` over `β`: `4n/q` per side, which covers the zero convention on designated leaves.

(3) Lemma 32.20 holds at each tape with its `δ`. Its charge `(1/2)(79/q² + 16δ/q)^(1/2)` is concave in `δ`, so by Jensen its mean over the fingerprint challenges, with the test indicator at most one, is at most the same expression at `𝔼 δ ≤ 3073/q`. The charge is therefore an average over the fingerprint challenges, which section 30 Proposition 13.2(b) allows: the per-list charge is an average over the tape, and the step does not change the law of these challenges. ∎

## 9. Tests used and their failure probabilities

| Test | Content | Used in | Failure at a fixed list |
| --- | --- | --- | --- |
| `N` | `α_C ≠ 0`; `a_0, a_1` `K`-independent; GKR point coordinates at heights `4..16384`, `χ_1..χ_3`, `ζ_2..ζ_4` outside `{0,1}` | everywhere | inside `T_nz`, `T_mem` (each condition `≤ 2/q` or `k/q`) |
| `O1` | every designated cell, every count: `f + t_j ∉ Λ` | Lemmas 32.6 to 32.12 | `1/k` per (cell, count) |
| `O2` | every pair, all `y ∈ K`: the three `u_j(y)` in distinct orbits | Lemma 32.6 | `6/k` per pair |
| `O1 ∪ O2` | all designated cells of the construction | | `< 2^-40.38` (inside section 30's `T_orb` allowance `2^-22`) |
| `S_col` | first-block span (Lemma 32.18) | Theorem 32.17 | `< 2^-41.53` per column, `< 2^-38.53` for eight (inside `T_cnt`, `2^-30`) |
| `H` | binary rank 3648 on 4096 word columns | Lemma 32.18 lane part | an eligibility condition of the fast list, not a test of this section |
| `T_ptr` | pointer terminal rank 192 | Lemma 32.21 | `< 2^-31.99` (section 30: `2^-30`) |

No test involves a cell, a bit or a hint. Every bound of sections 3 to 7 holds at every tape passing the tests (an average over the cells only); Lemmas 32.20 and 32.21 are averages over the fingerprint challenges `β` and the tuple weights.

## 10. What the scripts check

`tree-energy.py` (rerun on h3: "energy excess below `2^-360`") checks, with exact rationals: that the placements fit (`4ms + 2048 ≤ B`, `2n ≤ s/4`, multipliers `≤ 3s/4`, `13·4096 ≤ B`, `4·16384 = B`), that `γ_s^(m_s) < 2^-bits` for the claimed bits, the inequality `3(r - ⌊r/4⌋) ≥ r + 2`, and that the product of the per-height factors exceeds one by less than `2^-360`. It does **not** check: the per-interval bounds themselves (Lemmas 32.8, 32.11, 32.12), the values `base = 1 + 2^-383` and `small = 1 + 2^-127` (asserted, not computed), the base block's energy with the `2^d` characters, the span condition, the independence of the cells, the coefficient counts `q²` per active child and `C(8,r)(q-1)^r`, or any test probability. It uses `(2n+5)/k` and the `17/√k` constant implicitly through `base`.

`order_bits.py` recomputes all of these from first principles: `base`, `small` and the base block energy from `ρ` (both `8/√k` and `17/√k`), the savings with both `(n+5)/k` and `(2n+5)/k`, the 16384 sum over all 255 supports with `min_c r_c` exactly, the energy excess `2^-379.36` and distance `2^-190.68`, Lemma 32.7 at `d = 576, 4032, 4224`, the margins `4800, 4992, 1344, 5056`, the designated cell counts (50176 pairs and 19336 multipliers per first column), the pair tests, the span failure, the pointer collision and the eight-sum charge, and `T_ptr`. It does not check the algebra of the lemmas, which is in the text.

## Exports

- **X1 (to section 30, Lemma 8.5 and Proposition 8.7 step 1).** Theorem 32.17 and Corollary 32.17a: per first column `< 2^-190.68` per passing tape, averaged over the designated cells; total for eight columns below `2^-187.68`, well inside the `8·2^-170` of section 14.
- **X2 (to section 30, Lemma 8.4 and Proposition 8.7 step 3).** Lemma 32.7 and Proposition 32.19: `< 2^-192.99999` per group at `n = d + 768` with `8/√k` (different words, the current placement), `< 2^-192.9999` with `17/√k`, with the affine data and margins of the table.
- **X3 (to section 30, `T_cnt`, Proposition 8.6).** Lemma 32.18: the span hypothesis exactly at `V_col`, failure `< 2^-41.53` per column.
- **X4 (to section 30, Proposition 10.7, `T_ptr`).** Lemmas 32.20, 32.21: eight-sum charge `< 2^-185.21` with `𝔼 δ ≤ 3073/q`, both averages over the fingerprint challenges (`β` and the tuple weights), not bounds at fixed weights; `T_ptr` failure `< 2^-31.99`.
- **X5 (to section 30, `T_orb`).** Definition 32.2 and Lemma 32.3: the pair tests as tape predicates, `< 2^-40.38` in total.
- **X6 (abstract, for reuse and for Lean).** Lemma 32.5 (energy rule), Lemma 32.14 (factorization) and Theorem 32.15 (recursion) are statements about finite abelian groups and independent blocks, with no protocol content.

## Imports

- **I-cells (section 40).** The designated cells of Definition 32.1: fresh cells, each accessed only by its hash row and, for pair cells, the two reads; two complete uniform base limbs in every first selected column; independent across distinct calls; their marginal unchanged by every earlier hybrid; the unmarked leaves of the ten blocks are other calls' cells or public, never a designated cell.
- **I-place (section 40, `combined.md`, `cut.md`, `early.md`, `mixed.md`).** The block and group positions of Definition 32.13 and Proposition 32.19; each order bit in exactly one group; the lane offsets of section 30 Proposition 8.6.
- **I-H2 (sections 10 and 13 of section 30).** After `H_2`, conditionally on the cells, the tape and the bits outside a group, the hybrid depends on the group's bits only through its retained data (product pairs, weighted sums of its sector, affine count data). This requires in particular that the `DEREF` target products, which carry the complement of the hash products' order dependence (Lemma 8.3: target product times hash product is fixed per pair), and the pointer and local products are masked by graph randomness independent of the bits, and that the graph products are drawn uniform on the coset of the one balance, a function of the remaining top products.
- **Weil (section 30 Lemma 3.5(4)).** For Lemma 32.6.
- **Section 30.** Lemma 2.4 (vanishing of the basis), Lemma 3.1 (Fourier bound), Lemma 3.5(2) (Gauss sums), Lemma 3.6 (groups with a given product), Lemma 3.10 (zero convention), Definitions 7.1, 8.1, Lemmas 8.2, 8.3, Proposition 13.2(b).

## Open gaps

1. **GAP 32.1 (interface, needs a written check in section 10, likely true).** I-H2 is asserted in section 30 Proposition 13.2(a) "by inspection". Section 30 Proposition 10.7 assumes the target entries `T_0, T_1` independent uniform and Proposition 10.6 makes the graph products uniform on a coset of the balance; it is not written down that the targets of the order pairs (whose product with the hash pair product is fixed) are vertices of that graph with an independent multiplier each, nor that the local words of the order pairs, which swap with the bit when the two words differ, are masked in every reading. If a target product were retained unmasked it would reveal the hash products exactly and Theorem 32.17 could not be applied. This is the most important open item for this section, but it belongs to section 10's proof.
2. **GAP 32.2 (placement, routine).** I-cells and I-place rest on `combined.py`, `cut.py` and the notes, not on the actual program of section 40.
3. **Imported Weil bound (accepted).** Lemma 32.6 uses the Riemann hypothesis for Dirichlet `L`-functions over `K(T)`; a Lean proof would take it as an axiom or prove the degree-9 case.

Nothing else in sections 3 to 8 is left as a sketch. I judge Theorem 32.17 correct given the imports, with high confidence: every step is an elementary character computation, the margins are about 200 bits beyond the `2^-170` charge, and the only nonelementary input is Weil.

## Edits needed in section 30

1. **Lemma 8.5:** change the tag to **[C]** (imports I-cells, I-place, Weil), replace the "Status. GAP 3" paragraph by "Proved in section 32, Theorem 32.17: `< 2^-190.68` at every tape passing `O1`, `O2`, `N` and `S_col`, averaged over the designated cells", and state the span hypothesis as `im A_(initial) = W_col` with `W_col` of Lemma 32.18.
2. **Lemma 8.4:** replace "With `n = d + 768` this is at most `2^-193`" by "below `2^-192.99999` for every `d ≤ 4224` with `8/√k`, below `2^-192.9999` with `17/√k`"; state that the degree and orbit test must hold for every value of the high limb (Definition 32.2 `O2`), which makes it a tape predicate; the proof may cite Lemma 32.7.
3. **Definition 6.1, `T_orb`:** add `O1` for every designated cell and count and `O2` for every pair, with failure `< 2^-40.38` in total (Lemma 32.3), inside the stated `2^-22`.
4. **Definition 6.1 and Proposition 6.2, `T_cnt`:** cite Lemma 32.18; failure `< 2^-41.53` per column, `< 2^-38.53` for eight.
5. **Proposition 8.6:** after "deleting the rows of invisible queries keeps independence" add "and all ten blocks are visible at exactly the same queries `V_col` (Lemma 32.18(1)), so the span is needed only there". Also the enlarged group in `R₀` is visible from `2^19` (its offsets lie in `[2^19, 2^20)`), not at all queries; this changes nothing since `d ≤ 4032` either way.
6. **Proposition 8.7:** step 1 cites Theorem 32.17 and Corollary 32.17a, step 3 cites Proposition 32.19; add the absorption condition of Proposition 32.19.
7. **Proposition 10.7:** `δ ≤ (1 + 2·512 + 4·512)/q = 3073/q` (zero designated pointer leaves), charge `< 2^-185.21` (cite Lemmas 32.20, 32.21), averaged over the fingerprint challenges `β` and the tuple weights (Lemma 32.21(2)), which Proposition 13.2(b) and the proof of Proposition 14.1 should name instead of `β` alone; the `T_ptr` sentence should read "binary rank 112 on one piece of 112 pairs, completed to 192 by the odds of the other piece", since 112 bits cannot have rank 192.
8. **Section 14 table** (`H_2 → H_3`): remove "GAP 3".
9. **Open gaps:** delete GAP 3; add GAP 32.1 (the target, pointer and local masking interface) with the judgement above.

## Differences from the notes

1. **Clean induction.** `tree-energy.md` adds heights one at a time and states the energy rule informally. Here the energy factorizes exactly over blocks (Lemma 32.14) and the recursion (Theorem 32.15) makes explicit that the expectation over new cells is taken for each fixed lower character before the sum over lower characters, which is bounded by the old energy. This order is what makes the `2^d q^48` lower characters free.
2. **Larger intervals.** The note proves nonconstancy from low limbs alone, by interpolation over addresses and a Chinese remainder argument on two cubics, which needs a six-element span and an orbit test on the multiplier constants `a, a'`. Using both limbs, three multipliers suffice (Lemma 32.10) and no such test is needed; the bound is `2^-n + (n+5)/k` for different words (Lemma 32.9: degree `n`, not `2n`).
3. **Four leaves.** The linear case needs only a dimension count (a plane meets a line in at most `k` points), not the product span.
4. **Constants.** Energy excess `2^-379.36` and distance `2^-190.68` (note: `2^-360`, `2^-180`). Lemma 8.4: `2^-192.99999` (`2^-192.9999` with `17/√k`). Pointer: `𝔼 δ ≤ 3073/q` over the fingerprint challenges.
5. **Tests.** The pair tests are stated as tape predicates over all high-limb values (`12/k` per pair, `2/k` per multiplier); the span test is written out with its three stages.
6. **Scope of the span.** The note and section 30 leave open whether `H` suffices below `2^21`; it is not needed there, since the ten blocks are invisible at those queries.
