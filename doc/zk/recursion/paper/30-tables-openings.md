# 30. Bus, counts, arithmetic, memory and the opening (ALG-3)

**Status: consolidated draft, not yet independently reviewed.** This section covers every part of the algebraic transcript of the published proof outside the Keccak reduction's own messages, and fixes the order of replacement for the whole algebra layer. Statements are tagged **[P]** when the proof here is complete, **[C]** when the proof here is complete modulo a cited public certificate or an imported theorem named in the statement, and **[S]** when only a proof sketch is given, in which case a numbered **GAP** says what is missing. The [gap list](#open-gaps) at the end ranks them. Numbers were recomputed by [`scripts/tables.py`](scripts/tables.py) on h3 (`python3 -I tables.py`), and the notes' own scripts (`rank.py`, `early.py`, `wide.py`, `tree-energy.py`, `budget.py --narrow`, `low.py --narrow`, `single.py --narrow`, `combined.py --early`, `light.py`, `twice.py`) were rerun there and pass.

## 1. Scope and the claim of this section

The algebra layer compares, on an independent uniform challenge tape and for an eligible ordered list `x = (x_1,…,x_57)` of first query positions, the honest algebraic transcript with fresh private hints against one public comparison law. This section supplies:

1. the inventory of the transcript outside the Keccak reduction (section 4);
2. for each item a proof that it is public or a masking statement (sections 5 and 7 to 12);
3. the public tape tests in its scope and their failure probabilities (section 6);
4. the product comparisons for the bus, including the order bits (sections 3, 7, 8);
5. the order of replacement for the whole algebra layer and the error total (sections 13, 14);
6. the entropy statement for unopened first-tree leaves that the native layer needs (section 15).

The claim, made precise as Proposition 14.1, is: for every eligible list `x` and every accepted child, on the independent tape with the indicator of the public tests, the replacements of this section change the joint law of the whole algebraic transcript by at most `2^-140 + 2^-150 + 8·2^-170 + 108·2^-192 < 2^-139.99`, and leave a law that depends on the child only through the data handed to sections 20 and 21. The rejection probability of the tests of this section is below `2^-11.99` at every eligible list.

## 2. Notation and model

**Definition 2.1 (fields).** `K = GF(2)[X]/(X^64+X^4+X^3+X+1)`, `k = |K| = 2^64`. `E = K[Y]/(Y^3+Y+1)`, `q = |E| = 2^192`. An element of `E` has three limbs in `K`. `Tr` is the absolute trace `E → GF(2)` and `ψ(u) = (-1)^Tr(u)` the canonical additive character. Every additive character of `E^n` is `u ↦ ψ(Σ a_i u_i)` for a unique `a ∈ E^n`. Multiplicative characters of `E*` are extended by `0` at `0`.

**Definition 2.2 (equality weights).** For a point `r ∈ E^n` and `i < 2^n` with bits `i_0,…,i_(n-1)` (least significant first), `e(r,i) = Π_j (i_j ? r_j : 1+r_j)`. `r[a..b]` is the half-open coordinate range.

**Definition 2.3 (novel basis, Annex D, `crates/verifier/src/whir.rs` `Subspace`).** A position `p < 2^28` is the field element `K(p) = Σ_c p_c X^c`. `W_j(Z) = Π_(u ∈ span(1,X,…,X^(j-1))) (Z+u)` and `Ŵ_j = W_j / W_j(X^j)`. For an index `c` with bits `c_j`, `φ_c = Π_(c_j = 1) Ŵ_j`. A lane is a vector `P ∈ K^(2^24)` and its codeword symbol at position `p` is `Σ_c P_c φ_c(K(p))`.

**Lemma 2.4 [P] (where the basis vanishes).** For `p ≥ 1` put `ℓ(p) = ⌊log₂ p⌋`. Then `φ_c(K(p)) ≠ 0` iff every set bit `j` of `c` satisfies `j ≤ ℓ(p)`, that is iff `c < 2^(ℓ(p)+1)`. For an aligned block `c = c_0 + c'` with `c_0` a multiple of `2^m` and `c' < 2^m`, `φ_c = φ_(c_0) φ_(c')`. The polynomial `φ_c` has degree `c` with nonzero leading coefficient.

*Proof.* `W_j` has the roots `span(1,…,X^(j-1)) = {K(p) : p < 2^j}`, each simple, so `Ŵ_j(K(p)) = 0` iff `p < 2^j` iff `j > ℓ(p)`. A product vanishes iff a factor vanishes. The factorization holds because the bits of `c_0` and `c'` are disjoint. `deg W_j = 2^j`, so `deg φ_c = Σ_(c_j=1) 2^j = c`, and the leading coefficient is a product of the nonzero normalizers. ∎

**Lemma 2.5 [P] (consecutive weights).** Let `x_1,…,x_n` be positions and `c_0` a multiple of `2^m` with `n ≤ 2^m` and `φ_(c_0)(x_t) ≠ 0` for all `t`. (a) If the `x_t` are distinct, the `n × n` matrix `(φ_(c_0 + j)(x_t))_(t, j<n)` is invertible over `K`. (b) If `j` ranges over `16 j'` for `j' < n` and the quotients `⌊x_t/16⌋` are distinct, `(φ_(c_0 + 16 j')(x_t))` is invertible over `K`.

*Proof.* (a) Strip the nonzero row factors `φ_(c_0)(x_t)`. The matrix `(φ_j(x_t))_(j<n)` is the Vandermonde matrix `(x_t^i)` times an upper triangular matrix with nonzero diagonal (the leading coefficients of Lemma 2.4), and `x_t` distinct makes the Vandermonde invertible. (b) The subspace polynomials compose: `Ŵ_(4+b) = V_b ∘ Ŵ_4` where `V_b` is the normalized subspace polynomial of `Ŵ_4(span(1,…,X^(3+b)))`, of degree `2^b`. Hence `φ_(16 j') = ψ_(j') ∘ Ŵ_4` with `ψ_(j')` of degree `j'` and nonzero leading coefficient, and (a) applies to the points `Ŵ_4(x_t)`. These are distinct iff `x_t + x_s ∉ ker Ŵ_4 = span(1,X,X²,X³)`, that is iff the quotients by 16 differ. ∎

**Definition 2.6 (layout).** The wrapper has stack log 30, inverse rate 16, memory log 27, bytecode log 24 and table row counts `XOR 131072, MUL 1048576, SET 2048, DEREF 2097152, JUMP 8192, KECCAK 4194304` (`routes.md`). Write `M = 2^22`, `L = 4M = 2^24` (one lane), and number lanes `0,…,63` in the verifier's equality order (`whir.rs:253-258`). The committed lanes are `0,…,60`: lanes 0 to 15 hold `q_keccak` (hash slots), lanes 16 to 47 memory (`lane = 8h+v` with sector `v = 0,…,7`, limbs `h = 2,3,4` and final counters `h = 5`), lane 48 the bytecode counts, lanes 49 to 57 the KECCAK own columns including the thirty access count columns (count column `i` at stack offset `(200+i)M`), lanes 58 to 60 dereference, multiplication, addition and jump columns (`wide-active.md`, `wide.py`). The permutation table's `M` calls are split into four quarters of `M/4` calls, in physical order `R₀, R₁, L₀, L₁`; a block is an aligned run of `2^16` calls, a pack 16 calls. The private child interval is packs 1792 to 2047 of `R₁` (`single.md`).

**Definition 2.7 (tape, positions).** The *independent tape* is a family of independent uniform challenges, one per sample of the transcript, with the first query window taken from the grind's successful reply (section 10 supplies this law). The 57 level-0 positions are ten consecutive 28-bit windows (`whir.rs:94-108`). The *fast eligibility* `C_fast` (`mixed.md`): all `x_t ≥ 2^17`, distinct quotients by 16, at most 14 below `2^18`, at most 40 below `2^19`, at most 32 in `[2^19, 2^20)`. The *word rank event* `H`: binary rank 3648 of the map `GF(2)^4096 → K^57`, `b ↦ (Σ_i b_i φ_(16 i)(x_t))_t` (`early.md`). The *low eligibility* `C_low`: all `x_t ∈ [2^17, 2^20)` with the same quotient and tail limits (`low.md`). A list is *eligible* if it satisfies `C_fast ∩ H` on the fast route or `C_low` on the low route. Write `ℓ_t = ⌊log₂ x_t⌋ ≥ 17`.

**Definition 2.8 (the experiment of this section).** Fix the public statement, the wrapper program and an accepted child `w`. A *run* is the wrapper execution with private hints `η` drawn from the hint law of section 40. The *honest algebraic transcript* `A(τ, w, η)` is the list of all scalars and opened symbols of the proof computed with tape `τ`, excluding digests, nonces and authentication paths (native layer). Its law at fixed eligible `x` is the law of `A` under `τ` independent uniform given `x`, `η` from the hint law, with the indicator `1_T(τ)` of the public tests. Distances are always for joint laws with this indicator (Lemma 3.9).

## 3. Generic lemmas

**Lemma 3.1 [P] (Fourier bound).** Let `W` be a random variable on a finite abelian group `Γ` and `b(λ) = 𝔼 λ(W)`. Then `TV(W, U_Γ)² ≤ (1/4) Σ_(λ ≠ 1) |b(λ)|²`. If `(W, Z)` is joint, `TV((W,Z), U_Γ × Z) ≤ (1/2) (𝔼_Z Σ_(λ≠1) |𝔼[λ(W) | Z]|²)^(1/2)`. If `W` takes values in a coset `g + Δ`, the same holds with `U_Γ` replaced by the uniform law on `g + Δ` and `λ` ranging over nontrivial characters of `Δ` (evaluated after subtracting `g`).

*Proof.* Let `f(γ) = |Γ| Pr[W = γ] - 1`. By Plancherel `𝔼_γ |f|² = Σ_(λ≠1) |b(λ)|²` (the trivial coefficient of `f` is `0`). `TV = (1/2) 𝔼_γ |f| ≤ (1/2)(𝔼_γ |f|²)^(1/2)` by Cauchy-Schwarz. For the joint statement apply this conditionally on `Z = z` and use `𝔼_Z sqrt(·) ≤ sqrt(𝔼_Z ·)`. The coset case is the same argument on `Δ`. ∎

**Lemma 3.2 [P] (partial uniformization).** Let `(W, V, Z)` be joint with `W ∈ Γ`, `V ∈ Γ'`. Then `TV((W,V,Z), U_Γ × (V,Z)) ≤ (1/2)(𝔼_Z Σ_(λ≠1) Σ_ν |𝔼[λ(W) ν(V) | Z]|²)^(1/2)`, the inner sum over all characters `ν` of `Γ'`.

*Proof.* Apply Lemma 3.1 conditionally on `Z` to the pair `(W,V)` on `Γ × Γ'` compared with `U_Γ × Law(V|Z)`. The density of `(W,V)` relative to `U_Γ × Law(V)` minus one has Fourier coefficients `𝔼 λ(W) ν(V)` at `λ ≠ 1` and `0` at `λ = 1`. Plancherel on `Γ × Γ'` against the reference law gives the stated sum after Cauchy-Schwarz, as in `estimates.md`. ∎

**Lemma 3.3 [P] (exact linear masking).** Let `F` be a field containing `GF(2)` (here `GF(2)`, `K` or `E`), `s` uniform on `F^n` independent of `Z`, `A` an `F`-linear map `F^n → F^m` and `c(Z) ∈ F^m`. Then given `Z`, `A s + c(Z)` is uniform on the coset `c(Z) + im A`. In particular if `A` is onto, `A s + c(Z)` is uniform and independent of `Z`. If additionally `B s` is retained for an `F`-linear `B`, then `A s + c(Z)` given `(Z, B s)` is uniform on `c(Z) + A(ker B) + A s_0` with `s_0` any solution of the observed `B s_0 = B s`; it is independent of `(Z, Bs)` iff `A(ker B) = F^m`, iff `(A, B)` has rank `m + rank B`.

*Proof.* `s` uniform makes `As` uniform on `im A`, as the fibers of a linear map are cosets of its kernel of equal size. Conditioning on `Bs` restricts `s` to a coset of `ker B` uniformly. The rank statement is linear algebra. ∎

*Remark (binary versus field rank).* An `F`-linear map applied to `K`-uniform words has image governed by `K`-rank. Order bits and switch bits are uniform on `GF(2)^n` and enter `K`- or `E`-valued data linearly over `GF(2)` only. Then only the binary rank of the induced `GF(2)`-linear map counts, and `K`-rank `57` of a `57 × N` matrix does **not** imply binary rank `57·64` (the event `H` is exactly this distinction). Every rank statement below names its field.

**Lemma 3.4 [P] (polynomial tests).** Let `f` be a nonzero polynomial of total degree `d` over `K` in the base coordinates of independent uniform challenges. Then `Pr[f = 0] ≤ d/k`. A polynomial in the three limbs of an `E`-challenge `u` is nonzero if it is nonzero after substituting for `(u, u^k, u^(k²))` three independent indeterminates over the algebraic closure, because the map from limbs to the three conjugates is linear and invertible over `E ⊗ \bar K` (a Vandermonde matrix on the three conjugates of `Y`). A rank statement holds if one minor is a nonzero polynomial, which may be shown at one specialization of these indeterminates, including in a finite subfield.

*Proof.* Schwartz-Zippel by induction on the variables. The conjugate substitution is an invertible linear change of coordinates over the splitting field, which preserves nonvanishing and total degree. ∎

**Lemma 3.5 [C] (character sums).** Let `χ, η` be multiplicative characters of `E*`, not both trivial, `d ≠ 0`, `a ∈ E`.

1. `|Σ_x χ(x) η(x+d)| ≤ √q`.
2. Every Gauss sum `G(χ, a) = Σ_(x≠0) χ(x) ψ(a x)` with `χ ≠ 1, a ≠ 0` has `|G| = √q`; with `χ = 1, a ≠ 0` it is `-1`.
3. `|Σ_x χ(x) η(x+d) ψ(a x)| ≤ 2 q^(3/4)`.
4. (Imported: Weil, see Keating and Rudnick, *Int. Math. Res. Not.*, section 3.4.) For a squarefree `Q ∈ K[T]` of degree `D` and a nonprincipal Dirichlet character `ω` modulo `Q`, `|Σ_(z∈K) ω(T+z)| ≤ (D-1)√k`.

*Proof.* (1) to (3) are proved in `estimates.md`; the proofs there are complete and elementary (rescale to `d = 1`; multiply by a Gauss sum of `χη`; for (3) square and group by differences, bounding the inner sums by (1) and Cauchy-Schwarz). (4) is the Riemann hypothesis for the L-function of `ω`, a polynomial of degree at most `D-1` whose linear coefficient is the displayed sum. ∎

**Lemma 3.6 [P] (four children with a given product).** Let `y_1,…,y_4` be uniform on `{y ∈ (E*)^4 : Π y_i = P}` given `P`, with `P` uniform on `E*`. For `a ∈ E^4` with `r` nonzero entries, `g(P) = 𝔼[ψ(Σ a_i y_i) | P]` satisfies `|g(P)|² = (q-1)^(-2r)` for `1 ≤ r ≤ 3` and every `P`, and `𝔼_P |g(P)|² = (1+(q-2)q^4)/(q-1)^8 ≤ 2q^(-3)` for `r = 4`.

*Proof.* If `r ≤ 3`, some `y_j` has `a_j = 0`; given `P` the other three are independent uniform on `E*` and `y_j` absorbs the constraint, and `𝔼 ψ(a y) = -1/(q-1)` for uniform `y ∈ E*` and `a ≠ 0`. If `r = 4`, write `S(P) = Σ_(Πy = P) Π ψ(a_i y_i)`, so `g = (q-1)^(-3) S`. Multiplicative Fourier inversion on `E*` gives `S(P) = (q-1)^(-1) Σ_χ \bar χ(P) Π_i G(χ, a_i)` and Parseval gives `Σ_P |S(P)|² = (q-1)^(-1) Σ_χ Π_i |G(χ, a_i)|² = (q-1)^(-1)(1 + (q-2) q^4)` by Lemma 3.5(2). Then `𝔼_P |g|² = (q-1)^(-7) Σ_P |S|²`. ∎

**Corollary 3.7 [P] (replacing the four weighted sums of a level).** Let a sector side have `n ≥ 2` parents whose products are given, and whose children are independent across parents with the law of Lemma 3.6, the parents being marginally independent uniform on `E*`. Let `F(c) = Σ_i ω_i p(4i+c)`, `c = 0,…,3`, with all `ω_i ≠ 0`. Then the joint law of `(F(0),…,F(3))` and the parents is within `(1/2)(5/q²)^(1/2)` of four independent uniform elements times the parents' law, uniformly in any other data independent of the children given the parents.

*Proof.* A character `b ∈ E^4 \ {0}` of `F` with `r` nonzero entries induces on parent `i` the test `(b_c ω_i)_c` with the same support. By independence across parents and Lemma 3.6 the squared conditional mean is at most `(q-1)^(-2r n)` for `r ≤ 3` and its average at most `(2q^(-3))^n` for `r = 4`. Summing over the `C(4,r)(q-1)^r` characters with `n = 2` gives `Σ_(r=1..3) C(4,r)(q-1)^(-3r) + (q-1)^4·4q^(-6) ≤ 5/q²` (`tables.py`), and more parents only decrease each term. Apply Lemma 3.2. ∎

**Lemma 3.8 [P] (products on a connected graph).** Let `G` be a finite connected graph whose vertex set is split into two sets `V_push, V_pull` such that every edge joins the two sets, with independent uniform weights `w_e ∈ E*`. Put `π(v) = Π_(e ∋ v) w_e`. Then `(π(v))_v` is uniform on `H = {π : Π_(V_push) π = Π_(V_pull) π}`. Multiplying each `π(v)` by a fixed `c_v ∈ E*` gives the uniform law on the translate `c·H`.

*Proof.* `w ↦ π` is a homomorphism `(E*)^edges → (E*)^vertices` with image in `H`, because every edge contributes its weight once to each side. For a spanning tree `T`, the restriction to weights on `T` (others `1`) is injective: a leaf edge's weight is the leaf's value, and induction removes leaves. `|(E*)^T| = (q-1)^(|V|-1) = |H|`, so the restriction is onto `H`. The image of the uniform law under an onto homomorphism is uniform. ∎

**Lemma 3.9 [P] (pass indicator and retries).** Let a trial pass with probability `p` and let `a` bound the distance of the two laws restricted to passing trials (each integrated with the indicator, so masses below one). For `T` independent trials publishing the first pass or failure, the distance of the published outputs is at most `a Σ_(j<T) (1-p)^j ≤ min(Ta, a/p)`. If moreover `p ≥ (1-b) r` and the per-list distance is `a'` on lists of probability `r`, the total is at most `a'/(1-b)`.

*Proof.* The `j`-th trial is published with weight `(1-p)^j` on the event that the first `j` failed, which has equal probability in both experiments because the rejection masses agree. Sum and telescope as in `early.md`. ∎

**Lemma 3.10 [P] (zero convention).** Let `Ω` be the event that some fingerprint leaf of the push, pull or count tree is zero in the actual run. Replace every zero factor of a product by `1`, on matching occurrences of the balanced multiset of push and pull leaves. The modified products still satisfy the balance, and differ from the actual products only on `Ω`. With fewer than `2^29` leaves per tree, `Pr[Ω] ≤ 2^30/q` on the independent tape, uniformly in the run.

*Proof.* A leaf is `β + ℓ(tuple)` with `β` a challenge independent of the tuple (`bus.rs:132-133`), so it is zero with probability `1/q` for each fixed leaf, and the tuples do not depend on `β`. Union bound over at most `2^29` leaves on two sides. Count leaves are powers of `g`, never zero. Balance holds because the multisets of push and pull tuples agree and the substitution is applied to equal tuples identically. ∎

## 4. Inventory of the transcript outside the Keccak reduction

**Definition 4.1.** The transcript of `verify_execution` (`crates/verifier/src/lib.rs`, `walk`, lines 268 to 397) consists of the following items in order. "Read" means a proof scalar, "sample" a tape challenge. Every sumcheck round with `count` coefficients sends `count-1` scalars, one coefficient being determined by the running claim (`transcript.rs:270-312`).

| # | Item | Formula | Code |
| --- | --- | --- | --- |
| 1 | 8 size scalars | public shape | `lib.rs:273-289` |
| 2 | root of the first tree, OOD point `z ∈ E^30`, value `v_ood` | `v_ood = Σ_i e(z,i) S(i)`, `S` the stack | `lib.rs:166-170, 292` |
| 3 | 16 tuple weights `α`, `β` | fingerprint `β + Σ α_i t_i` | `bus.rs:132` |
| 4 | GKR: push/pull root (one scalar, the balance), count root; then per step a combiner, a sumcheck with equality factor of `2^step` scalars per round, `3·2^step` child values, `step` new challenges | products of the push, pull and count trees | `bus.rs:23-58` |
| 5 | memory limbs `m_0,m_1,m_2` at `ζ[0..27]`, memory final counter, bytecode final counter | multilinear evaluations | `bus.rs:143-155` |
| 6 | bytecode share, 4-round sumcheck, `bytecode_value` | public bytecode and counts | `bus.rs:162-171` |
| 7 | table sumcheck: `ξ`, `max h_t = 22` rounds of 3 scalars, then 204 column evaluations at `χ` | `table_sumcheck` | `bus.rs:272-315`, `lib.rs:302-325` |
| 8 | public input challenge | nothing read | `lib.rs:330-341` |
| 9 | Keccak boundary and reduction | **sections 20, 21** | `keccak.rs:492-545` |
| 10 | ring switch: 16 challenges `f, g` | nothing read | `ring_switch.rs:72-78` |
| 11 | batching scale `ρ` of 151 stacked claims | nothing read | `lib.rs:136-161, 370-379` |
| 12 | WHIR level 0: 6 fold rounds (12 scalars, `c0, c2`), next root, OOD point and value, grind nonce, 57 queries, `λ`, first-tree opening of 61 lane symbols per distinct position | `whir.rs:223-322` | |
| 13 | WHIR levels 1 to 5: 4 fold rounds each, roots, OOD, grinds, queries, openings of 48-word leaves | functions of `G` and the tape | `whir.rs:290-318` |
| 14 | final level: 16 residual scalars, grind, queries, final sumcheck of 4 rounds | functions of `G` and the tape | `whir.rs:261-288` |
| 15 | bytecode evaluation check | public | `lib.rs:382-387` |

The GKR depth is `29` (the push leaves number between `2^28` and `2^29`), so the first step is a single level at the root and all lower steps pair two levels. Hence the children at a lower step are aligned products of `s = 4^t` leaves, which is the form used below.

**Proposition 4.2 [P] (what determines each item).** On a fixed tape:

- items 1, 3, 6, 8, 10, 11, 15 and the bytecode and memory final counters of item 5 are public (given section 5);
- item 2's root and all digests, nonces and paths are native data (section 10); `v_ood` is a linear form in the stack;
- item 4 is determined by the products `p_s(i)` of aligned intervals at every size and the challenges (section 7);
- item 7 is determined by the table shares, the running values `T_j`, the quadratic coefficients `Q_j` and the 204 column evaluations (section 9);
- items 12 to 14 are determined by `v_ood`, the stacked claims, eleven free scalars of the six lane rounds, the folded word `G` and the 57 opened level-0 rows, given the tape (section 12). In particular every later tree, its openings, the residual and the final sumcheck are deterministic functions of `G` and the tape.

*Proof.* Each listed item is computed by the cited code from the named data and earlier challenges; the last claim is `calculation.md` "Opening": after the six lane folds the remaining WHIR protocol is the honest prover's computation on `G` (`whir.rs:261-322`), and level `ℓ ≥ 1` leaves are the 16 sub-lanes of the folded word at the query, computed from `G`. ∎

## 5. Public data under the fixed schedule

**Proposition 5.1 [C] (imported from section 40).** In the fixed wrapper program every program counter, instruction, flag, frame value, operand address, pointer address, table row assignment, output mode, final memory count and bytecode count is a function of the public statement alone. Dummy hash calls are at public positions with public output modes constant on every pack. The only child-dependent or hint-dependent cells are: the child data and private computation in the private interval and its memory region; fresh uniform words (arithmetic masks, local words, unused memory, fresh call inputs); the selection bits choosing between public pairs (switches); the order bits of paired reads, which change only (i) the two access counts of the hash column pair, (ii) the pointer values `g^a` or `g^b` of the two extra reads; and the counts of the 512 extra zero-target pairs.

*Consequences [P].* Items 1, 3, 6, 8, 10, 11, 15 are public. The memory and bytecode final counters (item 5) are public evaluations of public columns. The count root of item 4 is `g^(N)` for the public total number of count increments, nonzero (`BusCountZero` never fires). Every padding row contributes a public form (`pad_weight` in `bus.rs`).

## 6. Public tape tests in this section

All tests are predicates of the tape and the public list `x`, never of hints or child data. "Nonzero" tests concern challenges, never fixed zeroes and ones (`tests.md` item 2).

**Definition 6.1 (tests).**

- `T_nz` (nonzero conditions): every denominator, selector, slope and combiner used in sections 7 to 12 is nonzero, `0, 1` are excluded from free interpolation coordinates, `χ_j+ζ_j` and `1+χ_j+ζ_j` are nonzero, distinct block selectors at one size are distinct (`tests.md`, `active.md`, `passive.md`, `fold.md`).
- `T_mem` (unused memory): the limb vector `b` and the fingerprint vector `a` are bases of `E` over `K`; the rank and direct sum conditions on `H, c, e, S, S'` of section 11.4; the five-message rank; the six augmented rank-six tests; the high profile rank tests with three and four low bits removed, augmented by any extra image (via the truncation test of `tests.md`); the two endpoint determinants (`opening-endpoints.md`); the joint OOD rank six on offsets 64, 65 of the last unused sector (`twice.md`; the charge is the native section's `2^-56`).
- `T_ar` (arithmetic): the 32 (residue 15) and 40 (early, rank 34 and joint rank 91) multiplication minors, the 80 triples per residue, the addition and jump rows, the 132-row dereference list, the unused half-block ranks (`active.md`, `wide-active.md`, `early.md`, `arithmetic.md`).
- `T_ptr`: rank 192 of the pointer terminal on each of the two 112-pair pieces of the 512 extra pairs (`wide-active.md`).
- `T_cnt`: the count first-block span (140 tests and the offsets 4, 8, 2 lists, `cut.md`).
- `T_orb`: the plane and orbit tests of the paired reads, in the address-free form of `arithmetic.md` (`Q(U) ≠ 0`, `Tr_(E/K) V ≠ 0`, `Q(T+V g^j)/Q(U) ∉ {0} ∪ {g^i}`) and the two-limb plane misses zero.
- `T_ring`: the two-stage ring determinant over all 1023 runs.

**Proposition 6.2 [C] (failure on an independent tape at a fixed eligible list).** `Pr[T_nz ∪ T_mem ∪ T_ar fails] ≤ 2^-12`, `Pr[T_ptr fails] ≤ 2^-30`, `Pr[T_cnt fails] ≤ 2^-30`, `Pr[T_orb fails] ≤ 2^-22`, `Pr[T_ring fails] ≤ 2^-22`, and the joint multiplication ranks cost `2^30/k = 2^-34`. Together below `2^-11.999` (`tables.py`).

*Proof.* Each test is the nonvanishing of a polynomial in base coordinates of independent challenges, nonzero by the witnesses cited (certified by `rank.py`, `early.py`, `wide.py`, which pass), so Lemma 3.4 applies with the degree counts of `tests.md` ("Probability of accepting a tape": fewer than `2^20` conditions of degree at most `2^23`, plus the augmented profile determinant of degree below `2^12` for each of at most `2^27` extra positions) and the larger allowance `2^47` of `coverage.md`: `2^47/k = 2^-17 < 2^-12`. `T_ptr`: on each piece each nonempty binary subset gives a nonzero multilinear polynomial of degree at most 21, so `2·2^112·21/q < 2^-74`, plus `2^-32 q/(q-1)` for the 112 conditions on the bit-one odds, inside `2^-30`. `T_cnt`: `12·2^140/(q-1) + 2^(244-288)(q/(q-1))² + 2^(192-288) q/(q-1) + 6·12·2^144/(q-1) < 2^-30` (`cut.md`). `T_orb`: at most `(2+3(2^27+1))/k < 2^-35` per designated cell family by `arithmetic.md`, and `50/k` per leaf for fewer than `2^25` leaves: `2^25·50/k < 2^-22`. `T_ring`: `12·1024·(1+2^28)/k < 2^-22`. All bounds hold at every fixed eligible list because no test involves the positions except through the public augmented profiles, whose witnesses hold for every list satisfying the quotient condition. ∎

*Remark.* The value `0.008` of `single.md` and `LowQueries.other` is the sum of these charges and the charges of sections 20, 21 and 10: 500 coefficient sets at about `2^-16` each (`2^-7.03`, section 20), the grid `2^-19`, specialization `2^-25`, the OOD rank `2^-56` and others. `tables.py` recomputes `other = 0.0078766 < 0.008`, matching `single.py`. This section's share is below `2^-11.99`.

## 7. The bus

### 7.1 What the GKR messages are a function of

**Definition 7.1 (sectors and weighted sums).** Cut the push, pull and count trees into aligned *sectors* of `L = 2^24` leaves. For a step whose children have `s = 4^t` leaves let `p_s(i)` be the product of the aligned interval `i` of size `s`, and `x` the point of that step's sumcheck. For `s < L/4` and each sector and tree put `F_s(c) = Σ_i e(x_low, i) p_s(4i+c)`, `c = 0,…,3`, indices relative to the sector, `x_low` the first `J = log₂(L/(4s))` coordinates of `x`. For `s = 1`, `x_low = ζ[2..24]`.

**Lemma 7.2 [P] (reparametrization of one step, `calculation.md`).** Fix the tape. At a step with child size `s < L/4`, the round polynomials of rounds `J+1,…` and the twelve child values are functions of the `F_s` of all sectors, the products of size at least `L/4`, and the challenges. The first `J` round polynomials are in bijection, given these data and the incoming claim, with the `4J-2` free values: `h_j(0), h_j(1)` for `2 ≤ j ≤ J` and two chosen coefficients (degrees three and four) of each `h_j`, `1 ≤ j ≤ J`, where `h_j` is the quartic cofactor after removing the equality factor of round `j`.

*Proof.* Each round folds the arrays from the low end, so after `J` folds the arrays are exactly the supplied `F_s` (for every sector, on each of the three trees combined with the step's combiner powers), and the rest of the step is computed from them; at sizes at least `L/4` the arrays are the products themselves. For `j ≤ J`: `h_1(0), h_1(1)` are known from the previous step's child values split by the low bit (`calculation.md`). The Gruen relation `(1+r_j) h_j(0) + r_j h_j(1) = claim_j` and `claim_(j+1) = h_j(x_j)` (`transcript.rs:270-312`) give `h_j(x_j)` from the next endpoints for `j < J`, and `h_J(x_J)` from the folded arrays. A quartic is fixed by its values at `0, 1, x_j` (distinct by `T_nz`) and two top coefficients. Conversely the round messages determine all these values. ∎

**Corollary 7.3 [P].** The whole bus part of the transcript (item 4) is a function of the tape, the public data and the following *bus data*: for every tree, sector and size `s < L/4` the four `F_s(c)`, all products at sizes `≥ L/4`, and for every step the `4J-2` free values of Lemma 7.2. Moreover push and pull `F_1` in a sector differ by public constants (counts and addresses are public, `calculation.md`), so only one side's `F_1` is free; the count tree `F_1` are the count leaves weighted by `e(ζ[2..24], ·)`.

### 7.2 Which sectors carry hidden data

The push tree consists, largest first (`multilinear.rs:134`), of the memory block (8 sectors), the KECCAK flushes (32 columns of `M` leaves, 8 sectors; two public columns precede the thirty access columns), the bytecode block (one sector, public) and the last table sector holding the DEREF, MUL, XOR, JUMP and SET flushes and padding (`read-products.md` table). The pull tree has the same shape. The count tree holds one block per count column.

**Proposition 7.4 [C] (sources of hiding per sector).**

| Sector | Hidden data | Replaced by | Section |
| --- | --- | --- | --- |
| memory sectors 3 to 7 | uniform unused words | passive comparison | 11.2 |
| memory sectors 1, 2 | uniform prefix `i < 2^20`, graph groups above | prefix fold comparison, graph | 11.2, 10.5 |
| memory sector 0 | child memory, masks, graph groups | unused high half of `R_i`, graph, four-child | 10, 11.1 |
| last table sector | DEREF, MUL, XOR, JUMP values | arithmetic comparisons, last-sector lemma | 10 |
| 8 KECCAK sectors | call data (switches, private calls), counts (order bits) | order-bit comparisons here, words in sections 20, 21 | 8 |
| bytecode sector | none | public | 5 |

At the end every top product (size `L/4` and above) is independent uniform on `E*` subject to the single balance `Π push = Π pull` (Proposition 8.7, Proposition 10.6), the four `F_s` of every hidden sector side at `s < L/4` are independent uniform (Corollary 3.7 and sections 10, 11), and the free values of Lemma 7.2 are independent uniform (section 11.2). The *word parts* of `F_1` in the eight KECCAK sectors are left to section 20.

*Proof.* Assembled from the cited propositions in the order of section 13. ∎

**Proposition 7.5 [P] (the published roots).** The push/pull root is `Π push` (equal to `Π pull` by the balance) and the count root is public. Under the final law the push root is uniform on `E*`, a function of the top products.

## 8. Counts and order bits

### 8.1 What an order bit changes

**Definition 8.1 (paired reads, `paired-reads.md`, `combined.md`).** An order pair is two adjacent dummy KECCAK rows `2j, 2j+1` (aligned) which access, in the same column, two fresh cells at addresses `a ≠ b` holding the call's word. Two `DEREF` rows in cell mode with middle offset zero read one cell before both calls and the other after both. A fair private bit `o` chooses which cell is read first; the pointer cell holds `1` or `g^(b-a)` accordingly (fixed frame `0`), and the two fresh local cells receive the read words in the chosen order. Every pointer and local address is touched once.

**Lemma 8.2 [P] (effect of one order bit).** Changing `o` changes exactly: the two access counts of the hash column at rows `2j, 2j+1`, which are `(1, g)` or `(g, 1)`; the corresponding push and pull leaves of these two rows; the pointer values of the two `DEREF` rows; and, if the two cells hold different words, which local word sits in which `DEREF` row. All count products over aligned intervals of size at least two are independent of `o`; the final memory counts and the target counts seen by the `DEREF` rows (`1` before, `g` after) are independent of `o`.

*Proof.* The count tree has `β = 0` and weight `1` (`bus.rs`, count blocks), so its leaves are the counts themselves; an aligned pair contributes `1·g` either way. The target cells are accessed exactly by the two hash rows and the two reads; the read before both hash accesses sees count `1`, the one after sees `g` (each cell's count advances once at the hash row and once at its own read). The final count of each target is the same in both orders. The other statements are the definition. ∎

**Lemma 8.3 [P] (the pair of products, `paired-reads.md`, `tree-energy.md`).** For one pair write `X, Y` for the fingerprints of the two cells before the count term and `t_j = α₂ g^j` for the count term of count `g^j`. The two possible pull products of the hash column pair are `P_0 = (X+t_0)(Y+t_1)`, `P_1 = (X+t_1)(Y+t_0)`, and the push products `D_0, D_1` have indices increased by one. `P_0 + P_1 = (t_0+t_1)(X+Y)` and `D_0 + D_1 = (t_1+t_2)(X+Y)`. If the two cells hold the same word, `X + Y = α₁(g^a+g^b)` is a public constant.

*Proof.* Expand; the cross terms cancel in characteristic two. ∎

### 8.2 The product comparison with linear side information

**Lemma 8.4 [C] (product-only group, imported Weil bound).** Let `n` pairs in one hash column have independent order bits `o_i` and independent cells holding different words (the version used by `combined.md`), and suppose for each pair the first cell's fingerprint is `X_i = X_(i,0) + λ_i z_i` with `z_i` a low limb uniform on `K` given the second cell and all other limbs, and that the three-element degree and orbit test of `T_orb` holds (the elements `(X_(i,0) + t_j)/λ_i`, `j = 0,1,2`, have degree three over `K` and lie in distinct Frobenius orbits). Reveal all cells and any affine binary map `A(o)` of rank at most `d` whose linear part does not depend on the `z_i`. Then the joint law of `(cells, A(o), Π_i P_(o_i), Π_i D_(o_i))` is within

`(1/2) (2^d (q-1)^2 ρ^n)^(1/2)`,  `ρ = (1 + 8/√k)/2`,

of the law with the last two entries replaced by independent uniform elements of `E*`, averaged over the cells. With `n = d + 768` this is at most `2^-193` (`tables.py`).

*Proof.* Condition on all cells and on all bits other than the `o_i`. Every other revealed datum is then fixed, and the products and `A(o)` are functions of `o` alone, so the conditional distance is bounded by Lemma 3.2 with randomness `o`; at the end average over the cells with Jensen's inequality, which requires only the true joint law of the cells: the designated cells of different pairs belong to different fresh calls and are independent, and `z_i` is uniform given the other limbs of its own array and the pair's other cell. For a nontrivial pair of characters `(χ, η)` of `E*` and a linear sign `ε(o) = (-1)^(c·o)`, the average over `o` factorizes over pairs since the bits are independent: the pair `i` contributes `(v_(i,0) + (-1)^(c_i) v_(i,1))/2` with `v_(i,b) = χ(P_b^(i)) η(D_b^(i))` of modulus one, whose squared modulus is `(1 ± Re ω_i)/2` with `ω_i = χ(P_1^(i)/P_0^(i)) η(D_1^(i)/D_0^(i))`. As a function of `z_i`, `ω_i` is a Dirichlet character modulo the product `Q` of the three minimal polynomials of `-(X_(i,0)+t_j)/λ_i`, evaluated at the monic linear polynomial `T + z_i` (powers of `λ_i` cancel because the numerator and denominator have the same degree); `Q` is squarefree of degree 9 by the test, and the character is nonprincipal because the factor at `t_0` carries `χ^(-1)` alone and the factor at `t_2` carries `η` alone (Lemma 8.3), and `(χ, η) ≠ (1, 1)`. Lemma 3.5(4) gives `|𝔼_(z_i) ω_i| ≤ 8/√k`, so `𝔼_(z_i)(1 ± Re ω_i)/2 ≤ ρ`. Multiply over the independent `z_i`. The characters of the image of `A` are `2^d` linear signs times a constant phase. Lemma 3.2 with `W` the product pair and `V = A(o)`, summing over fewer than `(q-1)^2` nontrivial product characters, and Jensen over the remaining cell coordinates, give the bound. (Conditioned on `Y_i`, `ω_i = χ((X_i+t_1)/(X_i+t_0)) η((X_i+t_2)/(X_i+t_1))` up to a constant of modulus one.) If the two cells hold the same word, `Y_i = X_i + u` also depends on `z_i`, the modulus has six cubic factors and degree 18, and the bound `17/√k` of `paired-reads.md` replaces `8/√k`; `tables.py` checks that `n = d+768` still gives `2^-193`. ∎

*Why linear side information correlated with the order bits is allowed.* The bound sums over **all** `2^d` signs of the image of `A`, so the revealed affine data may be arbitrary affine functions of the bits as long as their linear part is fixed before the cells are drawn (it depends on challenges and positions only). What is excluded is information about the bits through another nonlinear function of the same bits, for example the `DEREF` pointer products; those are removed earlier (section 10.6) or kept fixed by Lemma 8.2.

**Lemma 8.5 [S] (ten-block comparison, `tree-energy.md`).** Let one first selected column have ten aligned blocks of `B = 2^16` calls in `L₁` (one block per child at each of the three levels between `B` and `M`, plus the initial block), with the marked pairs, reserves and extra multipliers of `tree-energy.md` and `cut.md` (initial block 1, pairs at rows `16j`, `j < 4096`, and `16j+2, 16j+4, 16j+8`, `j < 320`), independent order bits, and independent uniform call inputs at all marked positions. Retain the product pair of every block, the weighted sums `F_s(c)` at `s = 4,…,16384` aggregated over the ten blocks, and an affine map `A` of the bits with linear part fixed in advance whose image on the initial block contains the contributions of the other nine blocks, of binary dimension `d ≤ 57·64 + 3·192 = 4224`. Then, averaged over the uniform inputs and on tapes passing `T_orb` and `T_cnt`, the law of these data is within `2^-170` of independent uniform block product pairs, independent uniform weighted sums and the uniform law on the image of `A`.

*Status.* **GAP 3.** I checked the energy recursion rule (the inequality `Σ_φ |𝔼 h φ(U)|² ≤ |range| Σ_u Pr[U=u]²` and its use block by block), the four-leaf estimate `(1+2/k)/2`, the larger-interval estimate `2^-n + (2n+5)/k`, the Gauss sum step at sizes 4096 and 16384, and that `tree-energy.py` reports energy excess below `2^-360`. I did not re-derive the table of bits of saving per active child, and the span hypothesis on `A` is supplied by `T_cnt` together with `H` only at queries `x_t ≥ 2^21` (Proposition 8.6). A complete write-up should state the energy induction as a lemma on abstract independent blocks and then instantiate it.

### 8.3 Which count data are visible, by query range

**Proposition 8.6 [P given Definition 2.6 and the placement of `single.md`, `mixed.md`, `low.md`, `early.md`, `cut.md`] (count lanes at the opened positions).** Count column `i` is the quarter `[(200+i)M, (201+i)M)` of the stack, so lane `50 + ⌊i/4⌋` holds columns `4⌊i/4⌋,…,4⌊i/4⌋+3`, and the six first selected columns `0, 4, 12, 20, 24, 28` start their lanes while `9, 17` start the second quarter of lanes 52, 54. Within a column the call quarters are `R₀, R₁, L₀, L₁` at lane offsets `0, 2^20, 2^21, 3·2^20` (plus `2^22` for a second-quarter column). By Lemma 2.4 a column entry at lane offset `c` is visible at `x_t` iff `c < 2^(ℓ_t+1)`. Hence:

- `x_t < 2^20`: only `R₀` of the first quarter column of each count lane is visible. In columns `0,4,12,20,24,28` it carries the enlarged group of 4800 order pairs in the 600 shared packs; in columns 8 and 16 it carries no order bit (public).
- `2^20 ≤ x_t < 2^21`: `R₀` and `R₁` of the first quarter column, with the enlarged groups in both.
- `2^21 ≤ x_t < 2^22`: all of the first quarter column, including the ten-block group of `L₁` for first selected columns and column 8's group of 4992 pairs in block 0 of `L₁`; column 16 is a public slot count.
- `x_t ≥ 2^22`: all four columns of the lane.

In every case the contribution of the order bits to the 57 symbols of a count lane is an affine function of the bits with public linear part, and the following retained affine data suffice for every count reading of the transcript: per group, its contribution to the visible lane symbols, to the column's terminal value at `χ`, and the two residue sums of `F_1` at `ζ` (residues 0 and 2 of the pair's first row). The dimensions are at most `57·64 + 2·192 = 4032` for the enlarged groups (terminal supplied separately by `L₁`), `57·64 + 3·192 = 4224` for the ten-block groups and for column 8's group, so `4800 = 4032 + 768`, `5056 ≥ 4224 + 768` and `4992 = 57·64 + 3·192 + 768` leave the margin 768 of Lemma 8.4.

*Proof.* The offsets follow from the stack layout of `wide-active.md` and `wide.py` (rerun). The visibility is Lemma 2.4. At a swap the increment of an opened count symbol is `(1+g)(φ_(2j)(x) + φ_(2j+1)(x)) = (1+g)(1+x) φ_(2j)(x)` times the quarter's selector, since `φ_(2j+1) = φ_(2j) Ŵ_0` and `Ŵ_0(x) = x`; the increments at `χ` and at `ζ` are `(1+g)` times the sum of the two rows' equality weights, which loses the low coordinate (`combined.md`). These are affine in the bits with linear parts depending only on the tape and positions. For the ten-block groups the initial block's pairs at rows `16j` have base vectors `(1+x_t) φ_(16j)(x_t)`; after the invertible row scaling by `(1+x_t)` (nonzero since `x_t ≠ 1`) these are the word columns of `H`, so `H` gives binary rank 3648 on the visible rows, and deleting the rows of invisible queries keeps independence (`cut.md`, `mixed.md`). ∎

**Proposition 8.7 [C] (the count and product law, `combined.md` "Order of replacement", `low.md`, `mixed.md`).** Start after section 10. In the following order, each step conditioning on all bits not yet processed and averaging over the fresh call inputs whose marginal is unchanged:

1. the eight ten-block comparisons (Lemma 8.5), one first selected column at a time; take each lane output as its sum with all other contributions and absorb the terminal translates of the other three quarters of the same column;
2. for each second selected column the product of its block 0 of `L₁` with its own linear measurements and the joint rank in that block (two `E²` span tests per parity) absorbing its other terminal contributions;
3. Lemma 8.4 on every remaining group (enlarged groups in `R₀, R₁`, the 1152-pair groups in `L₀`, column 8's group, column 17's extra groups, the 1344-pair groups of second and remaining columns), keeping the group's affine data;
4. the four-child estimate (Corollary 3.7) at sizes `B, 4B, M/4`, using two complete parents per side from the marked paths (in sector 4 at size `M/4` the four subproducts of column 17 drawn directly);
5. the column products independent uniform on both sides, then the memory products subject to the one balance (Lemma 3.8).

The resulting law of all count and order-bit dependent data is: draw the order bits uniform and compute every retained affine datum by its public map; draw every block product pair, weighted sum and column product independent uniform (`E*` for products, `E` for sums), the last products subject to the balance. The charge is `8·2^-170 + (7·7 + 11 + 3·15 + 3)·2^-192`, an average over the fresh call inputs on tapes with the indicator of `T_orb, T_cnt`.

*Proof.* Steps 1 and 3 are Lemmas 8.5 and 8.4 (108 groups: seven second columns in seven blocks, eleven remaining columns, fifteen columns in each of three other quarters, three extra groups of column 17). Step 2 uses Lemma 3.3 on the parity-separated `E²` tests. Step 4 is Corollary 3.7 with the parents given; every product with a marked descendant is independent uniform on each side before forming its parent, so the hypotheses hold. Step 5 is Lemma 3.8 on the graph of section 10.5 augmented by the column products. The affine data are exactly simulated because the bits are uniform and the maps public (Lemma 3.3 needs no rank here). No step uses a rank bound on the call switches, and all call inputs are side information. ∎

## 9. The table sumcheck

**Definition 9.1 (`bus.rs:272-315`, `calculation.md`).** The point `χ` is the reversed challenge list. For a table of log height `h` the combined form `f` (two JUMP constraint powers and three bus form powers of `ξ`) has degree at most two. `C_j` is the column vector after folding the top bits at `χ[j..h]`, `U_j = Σ_i e(ζ[0..j], i) f(C_j(i))` and the *share* `R = U_h`. Round `j` (bits folded from the top, `j = 21,…,0`) has polynomial `s_j(X) = (1+ζ_j+X) G_j(X) + X c_j`, where `G_j = Σ_(active) D_j H_j` is the combined quadratic cofactor of the tables with `h > j`, `D_j = Π_(j<l<h)(1+ζ_l+χ_l) Π_(h≤l<22) χ_l`, and `c_j` is the sum of the shares of the shorter tables times the earlier high challenges. `T_j` is the running claim after folding bit `j`, and `Q_j` the leading coefficient of `G_j`.

**Lemma 9.2 [P] (determination).** Given the shares `R` of all tables, the running values `T_1,…,T_21` and the `Q_j`, every round polynomial is determined; the final value `T_0` is determined by the 204 terminal column evaluations. Conversely the messages determine these data, including each height's share.

*Proof.* `T_22 = Σ R` (with the form powers). In round `j` the unknowns are `G_j(0)` and the linear coefficient; the equations `s_j(0)+s_j(1) = T_(j+1)` and `s_j(χ_j) = T_j` form the system with matrix `[[1, ζ_j], [1+ζ_j+χ_j, (1+ζ_j+χ_j)χ_j]]`, of determinant `(1+ζ_j+χ_j)(χ_j+ζ_j) ≠ 0` by `T_nz`. Conversely `s_j(1+ζ_j) = (1+ζ_j) c_j` reveals `c_j`, hence by differences each height's share. ∎

**Proposition 9.3 [C] (sources of the table data).**

- The literal row constraints vanish in each `R`. All variable parts of a bus form in a literal row carry the common factor `ξ^base(1+ξ)` (`xi_form_base`), because push and pull differ by public constants and counts are public; so a share is a public constant plus `b·Σ (selector)·a(value)` over variable words, linear in the words.
- `R` for MUL, XOR, JUMP, DEREF, the `T_j` for `j ≤ 20` (the shorter tables' parts) and `Q_4,…,Q_19` are replaced in section 10 jointly with the arithmetic data. `Q_0,…,Q_3` are computed from the multiplication and jump operands folded to 16 rows (section 10), since the remaining tables have no secret quadratic term (fixed pointer and frame; KECCAK flags constant on its table, `flushes_keccak`).
- The KECCAK share is word data (section 20) plus count data (section 8). The transition `T_21` and `Q_20, Q_21` are determined by the counts (section 8), the additional left-restricted word scalar of section 20 and public data, because the flags are constant within packs and gated output counts have constant flag vectors across corresponding quarter rows (`combined.md`).
- The 204 terminal evaluations: 67 for XOR, MUL, SET, DEREF, JUMP are public columns at `χ` or arithmetic data of section 10; the 30 count columns of KECCAK are count data (section 8); the remaining KECCAK columns (63 virtual, 25 input lanes, 14 head columns and the public flags) belong to sections 20 and 21 or are public.
- The single relation between the four `F_1` of the table sector and the shares (`calculation.md`): solve the fourth `F_1` from three and the shares.

*Proof.* `calculation.md` "Table sumcheck" with the height-22 extension of `wide-active.md`; the classification of columns is from `layout.rs` (`flushes_*`) and Proposition 5.1. ∎

## 10. Arithmetic, extra reads and the last table sector

### 10.1 Masks

**Definition 10.1 (`wide-active.md`, `early.md`, `placement.md`).** The fixed program reserves, besides the child's own work: 4096 multiplication groups of 256 rows with the residue-15 rule (A read fresh, B public `0` or `1`) and the two groups of 15 single-access reads at the other residues per block; in the 160 blocks `i < 640` with `i mod 64 < 16`, all sixteen residue-15 rows as fresh A reads (lane-60 rows `16j+15 < 2^18`); a contiguous group of 256 fresh XOR rows at the start of that table with operands and results in separate aligned memory blocks; at least 64 multiplication copy rows `x·1 = x`; six groups of 16 untaken jumps with uniform base operands; 512 extra zero-target `DEREF` pairs at rows 256 to 1279 with independent order bits; fifteen aligned groups of 256 `DEREF` rows with a public pointer, two fresh addresses and one common uniform extension word per row (the 75 vertices of `wide.py`); one unused high half of some `R_i` block in memory sector 0 (offsets 640 to 767 of the lane) and at least eight unused cells per memory block. Every fresh value is an independent uniform word of `E` (base element for jump operands), independent of the child.

### 10.2 The products below 256

**Proposition 10.2 [S] (three low sizes, `active.md` "Removing the nonlinear measurements below 256", `wide-active.md`).** Keep all products at size 256. The `F_s` for `s = 4, 16, 64` on both sides of the three active memory sectors and the last table sector can be replaced by independent uniform values jointly with at most 400 extension coordinates of side measurements, at squared Fourier charge `q^400 (16/q)^682 < q^-4` (`tables.py`).

*Proof sketch.* For a nonzero test choose a sector and child with a nonzero coefficient pair at the largest size used. In each of at least 682 selected even groups resample the four distinguished A words `X` given their two products (unshifted and shifted), holding all B operands and all other words fixed, which keeps every retained product and makes all side data affine in the resampled words. Release two further A words `u, v` in the same size-`s` interval. In the difference of the two resamplings the coefficient of `u` is `(X+X')(a v + b(v+d))` with `(a, b) ≠ (0,0)`, which vanishes for at most one `v` unless `X = X'`, and the two-products collision bound (`estimates.md`) gives `Pr[X = X'] ≤ 4/q`. Each group thus contributes at most `16/q` to the squared average, independently across disjoint groups. **GAP 5:** I did not recheck the placement facts used (that `u, v` lie in the same size-`s` interval outside the selected child, in blocks disjoint from all selected groups on the opposite side, and that no selected word is a dereference target), which are properties of `wide.py`'s layout. ∎

### 10.3 Linear readings, keeping products

From here a zero factor is replaced by `1` in products (Lemma 3.10). Each step below replaces the listed linear readings by independent uniform values, conditionally on all other words, keeping the stated products, by the product estimate of `estimates.md`: on disjoint groups of independent uniform words keep the product of each group (and of its translates by public shifts); a nontrivial multiplicative test on a group of `n` words costs at most `(3q^(-1/4))^(2n)` in the squared average (Lemma 3.5(3)), and a test with trivial multiplicative part and a nonzero additive part on some word of the group has mean exactly zero. With a linear map of rank `D` (in extension entries) onto the retained readings, and every nonzero additive test active in at least `r` groups, the squared Fourier charge is at most `q^D·(sum over active group sets)` as computed in each item.

**Proposition 10.3 [C] (memory readings of sector 0, `active.md`, `wide-active.md`).** On the reserved unused high half (offsets 640 to 767) the map from its 128 words to (the 57 symbols of each of the three sector-0 limb lanes, the four `F_1` of the active memory sectors) has full rank, so these readings are uniform keeping the single product of the half block, at squared charge below `q^-4`.

*Proof.* For the symbols: by Lemma 2.4 `φ_(640+j)(x_t) = φ_640(x_t) φ_j(x_t)` with `φ_640(x_t) ≠ 0` (`ℓ_t ≥ 17 > 9`), and Lemma 2.5(a) with `c_0 = 640`, `m = 7` gives `K`-rank 57 on `j < 57` for each limb; since the limbs of a word are its three `K`-coordinates, the three lanes are independent. For `F_1`: split `E` into its three conjugate components (Lemma 3.4) and specialize the high part of the equality weights in the interval to select four consecutive positions past the first 57, one per low residue, using disjoint positions for the three components; the fingerprint vector `a` has full rank, so this minor is nonzero, a public test in `T_ar`. Then `D = 61`, `n = 128`, and the single-product bound `q^61 (2/√q)^256` is below `q^-4`. ∎

**Proposition 10.4 [C] (local words of the extra reads, `wide-active.md`).** The fifteen groups of 256 rows with one uniform word `X` per row (pull at the target `X`, push `X+d`, locals `X+u, X+u+d`, four distinct public shifts) make the following 65 extension readings uniform, keeping the four products per group: the three terminal local limbs, the `DEREF` share, three free coordinates of the combined `F_1` of the last table sector, `T_1,…,T_20`, and the 57 base symbols of each of lanes 58 and 59 (which include the pointer, the order-pair locals and any multiplication contributions). Squared charge `q^65((1+q^4(6q^(-1/4))^512)^15 - 1) < q^-4`.

*Proof.* Rank: on each local limb the 132-row list (57 novel values, 21 hybrid evaluations at `(ζ[0..j], χ[j..21])`, four residue evaluations) has a witness by specializing the three `χ` points to the three starting vertices `x = 2^20+u`, `u ∈ {0,5,40}`, and the `ζ` points to their complements, so the profiles become unit vectors on the 75 designated sites (all above 56) while the first 57 positions give the query columns full rank (Lemma 2.5(a), since they lie in the first aligned group of lane 59 and in an aligned group of the upper half of lane 58). Each `T_j` sees the locals through a nonzero scalar (the two cell-mode selectors have nonzero sum), and every queried symbol has at least one local limb with nonzero lane weight in each of lanes 58 and 59 (for lane 58 only when `x_t ≥ 2^23`, which is exactly when the pointer and locals of the upper half are visible, Lemma 2.4). Products: for a nontrivial character on the four factors `X, X+d, X+u, X+u+d` with any additive twist, squaring and grouping by differences gives at most `6q^(-1/4)` (eight distinct linear factors for all but sixteen differences, `7√q` by Lemma 3.5(4) for a nonprincipal character of an eight-factor modulus, sixteen trivial terms). A nontrivial product test on a group gives 256 such factors. ∎

**Proposition 10.5 [C] (addition, multiplication and jumps, `wide-active.md`, `early.md`, `arithmetic.md`).**

1. The 256 fresh XOR rows give the six terminal limbs, the XOR share and the 57 symbols of lane 60 at queries `x_t ≥ 2^23` (all XOR and JUMP columns lie at lane-60 offsets in `[2^23, 2^24)`, visible iff `x_t ≥ 2^23`), at squared charge `q^32 (3q^(-1/4))^512 < q^-4`.
2. Multiplication at residue 15: in each of forty disjoint sets the 34 extension profiles (share, intermediate values, `Q_j`, three folded limbs) together with the 57 base profiles `φ_(16j)(x_t)` at the reserved rows have row rank 91 over `E` (`early.py`: rank 34 in all forty sets; the 57 base rows by Lemma 2.5(b) on the 64 consecutive reserved `j`). This supplies the lane-60 symbols at `x_t < 2^23`, because each such symbol is `L_t(Σ_j φ_(16j+15)(x_t) A_j)` for a nonzero `K`-linear functional `L_t` of the limbs (limb 1 has coefficient one; limb 2 enters with `Ŵ_20(x_t)`). Every nonzero additive test is active in at least forty groups of eight; with `D = 53`, `2q^(53-1.7·40) < q^-4`.
3. Multiplication at the other residues: 80 disjoint triples of blocks, `D = 90`, `r = 80`: `2q^(90-136) < q^-4`. `Q_0,…,Q_3` are computed from the folded operands. Jumps: six aligned groups of 16 untaken dummy jumps give the share and the two folded operands by a base-field rank test.

*Proof.* As in the cited notes, using Lemma 3.4 for the minors (certificates `rank.py`, `early.py`, `wide.py`, rerun on h3) and the rule of `estimates.md` above. The second operand B is public at residue 15 and fixed at the other residues during each comparison, so every measurement is affine in the resampled A words; the argument never linearizes a product of two varying words. ∎

### 10.4 Products from 256 up and the last sector

**Proposition 10.6 [C] (graph and heights, `active.md`, `wide-active.md`).** With the products retained so far, the bipartite graph whose vertices are the memory blocks of 256 cells (two copies, push and pull) and the A and B operand blocks of 256, and whose edges are the single-access reads (each giving one independent multiplier at memory push and table pull, another at memory pull and table push), plus the unused-cell products joining the two copies of each memory vertex, is connected. By Lemma 3.8 the vertex products are uniform subject to the one global balance, conditionally on all other products. For `256 ≤ s < M/4`, in increasing order, Corollary 3.7 replaces the `F_s` of each sector and side given the parents (at least two complete parents per side in the last table sector, four in memory, from the marked paths of `wide.py`). Charge `(1/2)(5/q²)^(1/2)` per sector, side and height.

**Proposition 10.7 [C] (last table sector, `read-products.md`).** At `s = M/4` the last table sector has, per side, the pointer pair `(P_0, P_1)` with arbitrary law and sixteen other entries independent uniform nonzero. If `δ` bounds the conditional collision probability of the pointer pair, the eight weighted sums can be replaced by independent uniform values given the six roots at cost `(1/2)(4096/q² + 32δ/q)^(1/2)`. With the 512 extra zero-target pairs, the pointer products of two different bit strings are different polynomials in the fingerprint challenges, so `δ ≤ (1+2·512)/q` on average over the challenges, giving below `2^-185` (`tables.py`). The linear reading of these 512 bits (the pointer terminal) has rank 192 by `T_ptr` and is drawn from fresh bits.

*Proof.* `read-products.md` "Proof" and "Getting a collision bound"; I checked the case analysis on the number `r` of nonzero coefficients, the identity `Σ_(a,b) |Σ_P p(P) ψ(aP_0+bP_1) f_Y(P)|² = q² Σ_P p(P)² |f_Y(P)|²` (additive orthogonality on the two pointer coordinates), and that the bound never draws the two sides' pointer products independently. The collision bound is an average over `β` with the test indicator, not a bound on each tape; this suffices because the per-list charge of the Lean interface is an average over tapes (section 14). ∎

**Corollary 10.8 (arithmetic law).** After sections 10.2 to 10.4 the arithmetic part of the transcript (the shares, terminal limbs, folded operands, `T_j` and `Q_j` contributions, lanes 58 to 60 at the queries, and every product of the last table sector and the active memory sector) has the law: all listed linear readings independent uniform, all products independent uniform nonzero subject to the one balance, with total charge inside `2^-150` (section 14).

## 11. Memory

### 11.1 The active sector

Memory sector 0 holds the child's memory region (at most 260000 cells), the private computation and the graph groups. Its contribution to every reading of the transcript is replaced in section 10: the 57 symbols per limb and its `F_1` by Proposition 10.3, its products by Propositions 10.6 and 10.7. Its contribution to `G`, to the memory claims `m_0, m_1, m_2` and to `v_ood` is a translate in the passive comparison below.

### 11.2 The unused sectors

**Definition 11.1 (passive data, `passive.md`, `wide-fold.md`, `low.md`).** Sectors `v = 3,…,7` of the three memory limbs and the prefixes `i < 2^20` of sectors 1 and 2 consist of independent uniform words never accessed by any instruction. Write `t = (t_0,…,t_5)` for the six lane challenges of WHIR level 0, `G(i) = Σ_lane e(t, lane) S_lane(i)` for the folded word, `C_v(i) ∈ K^3` for the limbs at `vL+i`, `a ∈ E^3` for the fingerprint coefficients of the limbs, `b = (e(t[3..6], h))_(h=2,3,4)` for the limb lane weights. The *passive retained data* are: `G`; the 57 opened symbols of the three limbs of sectors 1 to 6 (sector 7's three symbols are solved from `G` and the other 58 lane symbols, since `b` is a basis of `E` over `K`); two free coordinates of the memory claim vector `M = Σ_v e(ζ[24..27], v) C_(ζ,v)` modulo its fingerprint `a(M)` (fixed by the sector `F_1`); the global OOD value `v_ood`; the eleven free scalars of the six lane rounds (Lemma 12.1); the passive bus data (every `F_s` and the free values of Lemma 7.2 for the passive sectors).

**Lemma 11.2 [P] (algebraic facts used).** (a) If `s ∈ E \ K` and `w ∈ K` then `w - S` is invertible, where `S = diag(s, s^k, s^(k²))` acts on split coordinates. (b) `x ↦ a(x) = Σ a_l x_l` is a `K`-isomorphism `K^3 → E` iff `a_0, a_1, a_2` are `K`-independent; the same for `b`. (c) Three consecutive powers `1, ρ, ρ²` of `ρ ∈ E \ K` are a `K`-basis of `E`.

*Proof.* (a) The eigenvalues `w - s^σ` are nonzero since `s^σ ∉ K`. (b) Definition. (c) `[E:K] = 3` is prime, so `ρ ∉ K` has degree three. ∎

**Proposition 11.3 [S] (passive comparison, `passive.md`, `fold.md`, `wide-fold.md`, `low.md`).** On a tape passing `T_nz` and `T_mem`, at every eligible list, the joint law of the passive retained data and everything else is within `2^-140` of the law in which `G`, the 18 opened passive symbols per query, the two memory claim coordinates, `v_ood`, the eleven lane scalars and the passive bus data are independent uniform (products uniform nonzero, sums uniform), subject only to the stated linear determinations, and in which everything else keeps its law. The comparison conditions on all data outside the passive words, so its error bound holds for every value of the active sectors, arithmetic, counts and call data.

*What is proved in the notes and checked here.* (i) The pair lemma for one fold with a prescribed product (`fold.md`): with `r_l = x_(1,l)/x_(0,l)`, `(p_0, p_1, Y)` is in bijection with `(Y, S, D)` where `Y` is independent of the ratios and `(S, D)` is within `1/q` of uniform by Lemma 3.5(1); the local character table (`64/q` for one active index, `64/q²` for two) follows by drawing two ratio sets with the same `S, D`. I checked this. (ii) The first fold's contribution of `G` at one position is the space `H` of dimension three over `K` spanned by `c_σ ⊗ e_σ`, and survival of a test through the first fold means its coefficient difference lies in `H + S H`; for a query profile the low weights are `1, w, w', ww'` with `w, w' ∈ K`, so survival through both folds forces `(w-S)y, (w'-S')y ∈ H` and then `y = 0` by Lemma 11.2(a) and the public condition that the diagonal ratios of `(w'-S')/(w-S)` are not all equal. I checked this algebra. (iii) The counting lines of the shorter-prefix argument, `q^420 (2^71/q)^1023`, `q^272 (2^71/q)^511`, `q^142 (2^71/q)^255`, are each below `q^-5`, and the second fold `q^72 (64/q)^127` too (`tables.py`). (iv) The eleven lane scalars and the two endpoint tests (`opening-endpoints.md`), whose truncation test covers every extra image at once.

**GAP 1** (needs real work). The comparison as a whole is not written as one proof. Missing in a self-contained form: the statement and proof that a failing high profile forces a nonzero residual on at least the stated number of eight-position blocks (the "spread" step), with the run counts `1023, 511, 255` derived from the tail limits of `C_fast` and `C_low` (at most 14 queries below `2^18`, 40 below `2^19`); the sparse first-block analysis of the public-input weight `W_π` (two free entries of `Y_π` and the scalar `p_(π,2) + d₁ p_(π,1)`); and the bookkeeping that every remaining dependence on the active and table sectors passes through `a(M)`, `a(Y_ζ)` and the translates. I found no error, and the numerical margins are very large (each line is below `q^-5` where `q^-4` would do), so I judge it likely true.

## 12. The opening

**Lemma 12.1 [P] (eleven lane scalars).** WHIR level 0 runs six fold rounds of degree two without equality factor, each sending two scalars (`c0, c2`; `c1` from `q(0)+q(1) = claim`), 12 in all. Given the incoming batched claim, the challenges `t_0,…,t_5` and `G`, these 12 scalars are in bijection with the 11 values `q_j(0)` (`j = 0,…,5`) and `q_j(t_j)` (`j = 0,…,4`).

*Proof.* A quadratic is fixed by its values at `0, 1, t_j` (distinct by `T_nz`); `q_j(1) = claim_j - q_j(0)` and `claim_(j+1) = q_j(t_j)`. The last value `q_5(t_5)` equals the honest folded claim `Σ_i G(i) ω(i)`, where `ω` is the batched weight folded at `t`, a public function of the tape; so it is determined by `G`. ∎

**Proposition 12.2 [C] (the opening data).** On a tape passing the tests of this section:

1. `v_ood = Σ_i e(z, i) S(i)` is uniform and independent of everything except the passive retained data, by Proposition 11.3; its linear form on the passive words is onto `E` (it has nonzero weight on unused words, and the joint rank six with the first WHIR OOD value is a native test).
2. The eleven lane scalars and `G` have the law of Proposition 11.3.
3. Ring switching sends nothing (`ring_switch.rs:72-78`); its target `Σ_i x^i Φ(s_i)` is a public function of the Keccak slices (sections 20, 21) and its weight enters the batched claim and the endpoint test of round six (`opening-endpoints.md`), whose determinant is tested in two stages over `g` then `f` (`T_ring`).
4. The level-1 root, the first WHIR OOD value (an evaluation of the polynomial of `G`), all later rounds, roots, openings, the residual and the final sumcheck are functions of `G` and the tape (Proposition 4.2).
5. The opened level-0 rows: see Proposition 12.3.

**Proposition 12.3 [C] (the 57 opened rows).** At each query `x_t` the row has 61 base symbols, one per committed lane. Their law under the final comparison is as follows, where "visible" means `φ_c(x_t) ≠ 0` (Lemma 2.4) and every mask is visible whenever the hidden data it covers is.

| Lanes | Content | At `x_t` | Source of the law |
| --- | --- | --- | --- |
| 0 to 15 | hash slots (`q_keccak`) | entries `< 2^(ℓ_t+1)` | section 20 (words, `T_x V`, base coefficients) |
| 16, 24, 32 | memory sector 0 limbs | all accessed cells visible | Proposition 10.3: 57 consecutive unused cells at offsets 640 to 767, always visible |
| 17 to 22, 25 to 30, 33 to 38 | memory sectors 1 to 6 | prefix `i < 2^20` always visible | uniform (Proposition 11.3) |
| 23, 31, 39 | memory sector 7 | uniform words | solved from `G` and the other 58 symbols |
| 40 to 47 | final memory counters | public | public |
| 48 | bytecode counts | public | public |
| 49 to 57 | KECCAK own columns | counts variable, other columns public | Proposition 8.6 (counts), public flags; the last quarter of lane 57 holds public `DEREF` columns |
| 58 | lower half public `DEREF` columns; upper half pointer and two local limbs | upper half iff `x_t ≥ 2^23` | Proposition 10.4 |
| 59 | third local limb at offset 0; multiplication columns at offsets `≥ 2.5M` | offset 0 always; the rest iff `x_t ≥ 2^23` | Proposition 10.4 |
| 60 | multiplication A limb 1 at offset 0 and further multiplication columns below `2^23`; XOR and JUMP at `[2^23, 2^24)` | as stated | Proposition 10.5 (residue-15 masks if `x_t < 2^23`, XOR group if `x_t ≥ 2^23`) |

*Proof.* The lane assignment is `wide-active.md` and `wide.py` (rerun: "lanes checked 52 54 58 59 60" in `early.py`). The visibility claims are Lemma 2.4 applied to the stated offsets: an offset in `[2^m, 2^(m+1))` is visible iff `x_t ≥ 2^m`, so all columns placed in `[2^23, 2^24)` of a lane have identical visibility, which is why the XOR group masks every XOR and JUMP contribution exactly at the queries where any is visible. The masks at offsets below `2^18` are visible at every query since `x_t ≥ 2^17`. The sector-7 solve uses `Σ_lane e(t, lane) S_lane(x_t) = Ĝ(x_t)` (the folded row equals the evaluation of `G`'s polynomial, which the verifier enforces through `fold_row` and the induced weights, `whir.rs:190-202`), one `E`-equation, and `b` a basis. ∎

*Remark (a mask where a weight vanishes).* The prompt's concern "a mask placed where a basis weight vanishes" was checked for every lane above. The only places where hidden data and its mask have different visibility would be lane 58's lower half and lane 49, which by Proposition 5.1 carry only public columns, and the count lanes below `2^21`, where the `L₁` masks are invisible but so is every `L₁` order bit (Proposition 8.6).

## 13. Order of replacement

**Definition 13.1 (hybrids).** All hybrids are on the independent tape with the indicator of all public tests (of all sections), at a fixed eligible list. `H_0` is the honest algebraic transcript. Each subsequent hybrid replaces the named data by the stated law **conditionally on all data not yet replaced**, and leaves the other data unchanged:

1. `H_1` (unused sectors): Proposition 11.3. Afterwards `G`, `v_ood`, the eleven lane scalars, the passive opened symbols, the memory claim coordinates and the passive bus data are uniform with their linear determinations.
2. `H_2` (arithmetic and extra reads), in this order: the three low sizes (10.2); the sector-0 memory readings (10.3); the local words of the extra reads (10.4); XOR (10.5.1); multiplication and jumps (10.5.2, 10.5.3); the graph and heights `256 ≤ s < M/4` (10.6); the last sector and the pointer terminal (10.7); the memory products are drawn last subject to the balance.
3. `H_3` (order bits): Proposition 8.7 steps 1 to 5.
4. `H_4` (call switches, linear images): section 20.
5. `H_5` (call switches, quadratic messages): section 21. `H_5` is the comparison law `L`.

**Proposition 13.2 [P] (why this order is valid).** (a) No step uses a rank or character bound on variables that still occur nonlinearly in a not-yet-replaced product: the passive words occur only in passive products, replaced in `H_1`; the order-pair locals and pointers occur in `DEREF` products, replaced in `H_2` before the order bits are compared in `H_3`; the call data occur in the KECCAK column products, made independent of the calls in `H_3` (averaging over fresh call inputs whose marginal is unchanged and keeping all call cells as side information) before `H_4`, so the switch comparisons of sections 20, 21 see the calls only through linear data and the hash reduction. (b) Each step's bound holds for every value of the not-yet-replaced data, or is an average over data whose marginal the step does not change (fresh call inputs in `H_3`, `β` in 10.7). Hence the triangle inequality gives `TV(H_0, H_5) ≤ Σ_i TV(H_(i-1), H_i)`.

*Proof.* (a) by inspection of Propositions 8.7, 10.2 to 10.7, 11.3. (b) If `TV(Law(X | Z = z), Law(X' | Z = z)) ≤ ε(z)` with the same marginal of `Z`, then `TV((X, Z), (X', Z)) = 𝔼 ε(Z)`. ∎

**Proposition 13.3 (interface to sections 20 and 21).** After `H_3`, the data still depending on the call switches and private calls are exactly: lanes 0 to 15 at the queries; the word parts of `F_1` in the eight KECCAK sectors, given as eight sector coordinates on each of the four row residues (`combined-weights.md`); the KECCAK terminal columns other than counts and the literal share; the extra left-restricted scalar at `T_21`; the Keccak reduction messages and slices. Every other datum of this section is, under `H_3`, independent of the child, the switches and the private calls, and is sampled from public maps, fresh bits and uniform field elements.

## 14. Errors

**Proposition 14.1 [C] (charge of this section).** At each eligible list, integrated over the tape with the indicator of the public tests:

| Step | Charge | Content |
| --- | --- | --- |
| `H_0 → H_1` | `2^-140` | squared character sums at the first two folds `≤ 2^94/q²` (distance `≤ 2^47/q`), passive fold total `< 2^40/q`, all low bus folds `< 2^34/q`, endpoint and truncation lines `< q^-5`; total below `2^-145` |
| `H_1 → H_2` | `2^-150` | zero fingerprints `2^30/q` (Lemma 3.10), four-child `≤ 2^11/q`, fewer than `2^24` comparisons of squared charge `< q^-4`, last sector `< 2^-185`; total `< 2^36/q + 2^-170 < 2^-150` |
| `H_2 → H_3` | `8·2^-170 + 108·2^-192` | Lemma 8.5 (eight columns, GAP 3) and Lemma 8.4 (108 groups) |
| total | `< 2^-139.99` | `tables.py` |

With sections 20 and 21 the per-list algebra charge is `LowQueries.algebra < 2^-138.42`, below both `(4/5)·2^-137` (low route, `Retention`) and `(124/125)·2^-137` (fast route, `fastCore`); sections 20 and 21 account for about `2^-139.02` of it. The rejection of this section's tests is below `2^-11.99` (Proposition 6.2) inside `other < 0.008`.

*Proof.* Sum of the cited bounds; the numerical comparisons are in `tables.py` (all pass on h3). The charges are averages over the tape with its indicator and over the fresh hints, which is the form required by `Retention` (`Σ_c row(c)·tv(K c, L c) ≤ algebra`) and by `fastCore` (`tv(K i, L i)` for each list `i`, the kernel including the tape and hints). Lemma 3.9 converts them into the multi-trial bounds. ∎

## 15. Entropy of unopened first-tree leaves (export to section 10)

**Proposition 15.1 [P] (equal leaves).** For two distinct positions `y ≠ y'`, the 21 passive symbols `S_y, S_(y') ∈ K^21` (three limbs of sectors 1 to 7) satisfy `Pr[S_y = S_(y')] = 2^(-21·64)` in the honest run, for any fixed child, hints outside the passive words and tape. Across independent attempts the same holds for any positions, equal or not.

*Proof.* For each passive lane the difference is `Σ_i (φ_i(y) + φ_i(y')) u_i` with the uniform words `u_i`; the coefficient at `i = 1` is `Ŵ_0(y) + Ŵ_0(y') = K(y) + K(y') ≠ 0`, and `u_1` is uniform (index `1 < 2^20` lies in every passive region). The 21 lanes use disjoint independent words. Across attempts the words are fresh. ∎

**Proposition 15.2 [S] (guessing an unopened leaf, `oracle.md`, `low.md`, `wide-fold.md`).** Fix an eligible list, a tape passing the tests, a child and the hints outside the passive words. Let `Ω'` be the event of a zero passive leaf or zero folded entry (charged once, inside Lemma 3.10 and the opening charge). Let `V` be: the complete algebraic transcript, all level-0 opened symbols, `G`, the passive side measurements, the entire active and table sectors, and in the passive sectors the full parent products and the rows after the first leaf fold. For every position `y ∉ {x_1,…,x_57}` and every function `g`,

`Pr[S_y = g(V), not Ω'] ≤ 2^-240`.

*Proof of the reduction [P].* Let `W ∈ E^7` be the fingerprints `a(C_v(y))`, `v = 1,…,7`, an invertible `K`-linear image of `S_y` (novel weights lie in `K`). Let `Z` be the conditioning data of the first fold (everything outside the passive sectors) and `U` the remaining measurements, so that `V` is a function of `(Z, U)`. Writing `1[W = w] = q^(-7) Σ_θ θ(W - w)`,

`𝔼 max_w Pr[W = w | Z, U] ≤ q^(-7) Σ_θ (𝔼_Z Σ_ν |𝔼[θ(W) ν(U) | Z]|²)^(1/2)`

by summing the absolute signed masses over the values of `U`, Cauchy-Schwarz and Parseval on `U`, and Jensen over `Z`. By Cauchy-Schwarz over the `q^7` characters `θ` the right side is at most `(𝔼_θ Σ_ν 𝔼_Z |𝔼[θ(W) ν(U) | Z]|²)^(1/2)`. **GAP 2** (needs real work, same machinery as GAP 1): the estimate `𝔼_θ Σ_ν 𝔼_Z |·|² ≤ 2^74 q^-3`, proved in `oracle.md` and extended in `low.md` and `wide-fold.md` by cases on `y` (`y ≥ 2^19`: at least 1023 runs with nonzero extra scale and the augmented rank test, or a coincident image separated by the two low coefficients; `y < 2^19`: the first-block calculation `2q²(2^70 q^-5 + 21³ q² (65/q)^7)` plus tails). I verified the numerical part (`2^-505` for the first-block term, square root of `2^74 q^-3` equal to `2^-251`) but not the case analysis. Given it, the bound is `2^-251 < 2^-240`. ∎

*Remarks.* (1) The bound is for the honest law, before any replacement, so section 10 can use it directly in the coupling; it holds for every child because the passive words are independent of the child. (2) In a discarded attempt the observer sees no algebraic data of that attempt, and `S_y` is uniform on `K^21` (guess probability `2^-1344`), since the rejection test depends on the tape only. (3) The union over guessed positions and attempts is the native section's charge `2^58·2^28·2^-240`.

## Exports

- **E1 (to 00-main, step E).** Proposition 14.1: this section's per-list charge `< 2^-139.99` and rejection `< 2^-11.99`, in the averaged form required by `LowQueries.Retention` and `fastCore`.
- **E2 (to 00-main and sections 20, 21).** Definition 13.1 and Proposition 13.2: the order of replacement `H_0, …, H_5`, with section 20 entering at `H_4` and section 21 at `H_5`, and Proposition 13.3: the exact data still depending on the switches after `H_3`.
- **E3 (to section 10).** Propositions 15.1 and 15.2: equal-leaf probability `2^-1344` and guessing probability `2^-240` for the 21 passive symbols of any unqueried position, for the honest law at every child; and the fact that the rejection test is independent of all words.
- **E4 (to 00-main, simulator).** The comparison law of this section is sampled from public data and the tape alone: fresh order bits through public affine maps; independent uniform `E` values for all weighted sums, shares, `T_j`, `Q_j`, terminal arithmetic limbs, memory claim coordinates, `v_ood`, the eleven lane scalars, `G` and the passive and arithmetic opened symbols; independent uniform `E*` products subject to the one balance; public values elsewhere; then all later WHIR data computed from `G` and the tape.
- **E5 (to section 20).** Proposition 8.6: the count lanes need no data from the call switches; Proposition 12.3: lanes 0 to 15 are the only opened lanes left to section 20.

## Imports

- **I1 (section 40).** Proposition 5.1: the fixed schedule; which cells are public, child data, fresh words, switches, order bits; that SET values, KECCAK flags and output modes, the lower half of lane 58, lane 49 and the non-count KECCAK own columns are public; that no instruction's control flow depends on a hint or child value; the layout offsets of Definition 2.6 and Proposition 12.3 for the actual program (the paper uses `wide-active.md` and `wide.py`).
- **I2 (section 20).** The law of lanes 0 to 15 at the queries, the word parts of `F_1` in the KECCAK sectors, the KECCAK terminal word columns and literal share, the left-restricted scalar at `T_21`, given that every product involving call data is already independent uniform.
- **I3 (section 21).** The law of the Keccak reduction messages, slices and ring-switch target inputs.
- **I4 (section 10).** The independent tape law: uniform challenges, the first query window from the grind reply, and the reduction of the real experiment to it; the native OOD rank test `2^-56`.
- **I5 (external).** Weil's bound for Dirichlet character sums over function fields (Lemma 3.5(4)).
- **I6 (certificates).** `rank.py`, `early.py`, `wide.py`, `tree-energy.py`, `low.py`, `single.py` (rerun on h3, all pass) as witnesses of nonzero polynomials and integer bounds.

## Open gaps

Ranked by how much they block the theorem.

1. **GAP 1 (needs real work, likely true).** The passive comparison (Proposition 11.3) is not written as one self-contained proof: the spread step with run counts from the tail limits, the sparse first-block analysis, and the bookkeeping of the remaining dependence on active sectors. Largest charge of this section (`2^-140`). Numerical margins are huge.
2. **GAP 2 (needs real work, likely true).** The key estimate `2^74 q^-3` in the leaf guessing bound (Proposition 15.2). Same machinery as GAP 1; the reduction is complete.
3. **GAP 3 (needs real work, likely true).** The ten-block energy comparison (Lemma 8.5) needs a clean statement of the energy induction and a re-derivation of the table of savings; `tree-energy.py` passes.
4. **GAP 5 (routine, likely true).** Placement facts in the three-low-sizes comparison (Proposition 10.2) and the existence of two complete parents per side at every height (Proposition 10.6), to be checked against the actual program once section 40 fixes it.
5. **GAP 4 (routine).** Several [C] items rest on public tests certified by scripts and on the notes' arguments that I read but compressed here (Propositions 10.3 to 10.5); a reviewer should expand the rank witnesses of Proposition 10.4 (75 vertices, two `χ`/`ζ` specializations) and the 91-row joint rank.
6. **Interface risk (routine).** Proposition 13.3 must match exactly what section 20 assumes; in particular whether the KECCAK sector `F_1` word parts are handed over per residue (four copies of eight coordinates) as `combined-weights.md` states.

## Differences from the notes

1. **Count positions.** `combined.md` places the initial count block at block 0 with pairs `0,…,4095`; `combined-weights.md` then needs a separate binary-rank test on `φ_(2i)` ("counts"). The current design uses `cut.md`'s move to block 1 with pairs at rows `16j`, whose base vectors are the word columns times `1+x`. Only with this move does "the test uses only `H`" (`mixed.md`) hold. The prototype's `weights.rs::run` still tests both ranks; that is the superseded coverage test, not the current rule.
2. **Product-pair lemma.** Stated here for different words in the two cells (`8/√k`, modulus of degree 9), which is the version `combined.md` uses; the notes' main statement is for equal words (`17/√k`). Both give `2^-193` at `n = d + 768`.
3. **Eleven lane scalars.** The verifier sends 12 scalars in the six lane rounds; the twelfth free value `q_5(t_5)` is determined by `G` (Lemma 12.1). The notes say "eleven" without this explanation.
4. **GKR shape.** The push tree has depth 29, so the first GKR step is a single level at the root and every lower step pairs two levels; this justifies the 4-ary children `s = 4^t` that the notes assume.
5. **Attribution of the extra charge.** `(2^32 + 2^25)/q` in `LowQueries.algebra` belongs to the certificate's extra scalar and response exceptions (sections 20, 21), not to this section.
6. **Rejection split.** Of `other = 0.0078766`, this section's tests contribute below `2^-11.99`; most of the rest is the 500 coefficient sets of section 20 (`2^-7.03`).
7. **Entropy export.** The notes state the guessing bound inside the native argument; here it is a separate export (Proposition 15.2) with the Fourier reduction proved and the key estimate marked GAP 2, and the equal-leaf bound proved directly from the coefficient at index one.
