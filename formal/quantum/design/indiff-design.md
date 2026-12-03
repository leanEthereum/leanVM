# Route 1 (sponge indifferentiability, then QROM): design

Scope: a mathematically complete plan for a fixed-good-permutation, bounded-message, explicitly budgeted Msponge indifferentiability theorem (ePrint 2025/731 = arXiv 2504.16887v2, Section 7, Appendix A), its composition with the QROM proofs of [qrom-design.md](qrom-design.md), and the comparison with the direct QRPM bounds. No Lean was edited. [INFERENCE] marks claims argued on paper here but not checked in Lean; numbers were computed, not proved.

## 0. Summary

Finding 1 (new, decisive): Lemma 7.6 (the `k'` commutator) is false, and the conclusion of the hybrid in Theorem 7.10, `‖ψ^I − V ψ^R‖ ≤ Õ(√(q⁵ 2^-min(r,c)))`, fails after 4 queries (counterexample in §2). The relabeling isometry `V` moves an `h` record keyed by a capacity that encodes a `k'` value into an `f` record keyed by the message, which does not; when the adversary then uncomputes that `k'` query, the ideal world forgets the `k'` record while the real world keeps it (entangled with the `h` key). So Theorem 7.10, hence Theorem 7.22, currently has no valid proof; the blueprint's issues (Eq. (37), budgets, Lemma 7.20) are secondary to this one.

Finding 2: the honest hashing breaks the paper's route for our schemes even if repaired as printed. Lemma 3.12 charges construction queries as distinguisher queries, and leanXMSS's challenger makes up to `2^65` honest Keccak calls (leanSPHINCS `2^64`); the printed `l²√(q⁹ 2^-512)` is then vacuous (`2^42.5`).

Repair (proposed, [INFERENCE] for two lemmas): replace `V` (real to ideal, compressed tails) by the path-materialization isometry `W = C R C` (ideal to real): decompress `K`, `K'`, place every `f` record `F(m)` at the capacity `zend(m)` that `m` reaches under the decompressed tables (adding the head), recompress. Then `k`, `k'` and `π` calls commute with `W` exactly, a construction query `cO_F(m)` is intertwined exactly with the real Msponge circuit (up to a collision subspace of amplitude about `2^-200`), and the only nontrivial lemma is the `h` port. Validity bookkeeping (Eq. (37)), recording (Lemma 7.15) and Lemma 3.12 disappear, and the ideal databases only grow by adversary calls, so honest hashing costs nothing beyond collision terms. Target: `ε_W ≤ 815 q^3.5 / 2^256 + 2^-200` at Keccak sizes, `q` permutation calls.

Eq. (37), proved for the paper's split architecture (kept as fallback, §4): with a frozen-on-bad tail selection and a sum of squares over cells, `‖Π^¬v ψ^I_j‖ ≤ 1.001 · n_h · 12 (t+1)^1.5 / 2^256`, order `t^2.5 √d`, better than the claimed `t^3.5 √d`; the consistency total is then order `q_c q^2.5 √d`.

Composition: a QRPM adversary with `q` permutation calls becomes a QROM adversary with `q_H ≤ 2(2l−1) q` hash calls (`l = 9` padded blocks for the 1088-byte domain: `q_H ≤ 34 q`; `q_H = 2q` when every simulated `h` call sits on a one-block tail). With the QROM bounds of [qrom-design.md](qrom-design.md):

| q | leanXMSS direct | leanXMSS route 1 (34q / 2q) | leanSPHINCS direct | leanSPHINCS route 1 (34q / 2q) | `ε_W` |
|---|---|---|---|---|---|
| 2^30 | 2^-54.3 | 2^-52.9 / 2^-58.9 | 2^-43.6 | 2^-52.6 / 2^-59.8 | 2^-141.3 |
| 2^40 | 2^-38.3 | 2^-33.5 / 2^-41.6 | 2^-23.7 | 2^-32.7 / 2^-40.9 | 2^-106.3 |
| 2^50 | 2^-18.4 | 2^-13.5 / 2^-21.7 | 2^-3.7 | 2^-12.7 / 2^-20.9 | 2^-71.3 |
| Pr = 1/2 at | q = 2^58.7 | 2^56.2 / 2^60.3 | 2^51.3 | 2^55.9 / 2^59.9 | |

So route 1 (once repaired) is about 9 bits better for leanSPHINCS (the QROM proof gets the joint-digest "route B" for free) and within 2.5 bits of the direct leanXMSS bound in the worst case (better by 1.6 bits when tails are one block). Everything rests on the unproven `W` lemmas (§3.4, §9).

## 1. Setting and target statement

Notation: rate `X` (`|X| = 2^1088`), capacity `Z` (`N = |Z| = 2^512`), `π : Equiv.Perm (X × Z)` fixed with `PermGood π G` (`G = 18` at Keccak sizes, failure `≤ 2^-777` by `Sponge.Keccak.prob_not_permGood_keccak`). Databases: `K, K' : Database X Z`, `H : Database Z X` (real and simulator), `F : Database (Msg l) X` (ideal), `Msg l` the block lists of length `1..l`. `d = 2^-min(r,c) = 2^-512`.

Msponge of `m = [t_1..t_j]` (Section 5.2) on tables `(κ, κ')` (partial, read with `getD 0`): `z_0 = 0`; `(x_i, zi_i) = π (t_i, z_{i−1} + κ t_i)`; `z_i = zi_i + κ' x_i`; output `x_j + h(z_j)`. Write `zend(m) = z_j`, `hd(m) = x_j`. `IsTail π D m z` (Database.lean) is exactly "the path of `m` through recorded cells ends at `z`".

Simulator `S` (frozen variant): `k`, `k'` ports are `cO_K`, `cO_K'`. Selection `sel(D, z) := some (m, hd m)` if `Good π D` and `z` has a tail `m` with `1 ≤ |m| ≤ l` (unique by goodness), else `none`; noncomputable is fine (see §5.4). `h` port: `S^h = Σ_{D,z} P_D ⊗ |z⟩⟨z| ⊗ M_{sel(D,z)}` with `M_none = cO_H(z, Y)` and `M_{(m,hd)} = X_Y^hd ∘ cO_F(m, Y)`; this equals the paper's `fT† M fT` and is a database-controlled unitary.

Target theorem (Msponge, fixed π): for every distinguisher making at most `q_k, q_k', q_h` calls to the three primitive ports (any interleaving with `π`, `π⁻¹` and local operations) and `q_c` construction calls of length `≤ l` (quantum or classical), `|Pr[D^{(h,k,k',π), MSp}] − Pr[D^{S^f, f}]| ≤ ε_W(q_k + q_k', q_h, q_c, l)` with the explicit `ε_W` of §3.6. The QRPM statement follows by averaging over `π` (adding `Pr[¬PermGood]`), Lemma 5.1/`Sponge.Simulate` (exact), and the perfect conversions of §5.

## 2. The paper's proof: issues and resolutions

Issue 10 (new): Lemma 7.6 false, Theorem 7.10's hybrid fails. Counterexample, all databases real-good and of size `≤ 1`. Step 0: query `k(xp0)` (measure it, value `a0`); let `(x, zi) = π(xp0, a0)`. Step 1: query `k'(x)` into register `A` (value `a`). Step 2: compute `z_a = zi + a` from `A`, query `h(z_a)` into `B`, uncompute `z_a`. Step 3: query `k'(x)` into `A` again (`A` returns to 0). Real final state (compressed): `(1/√N) Σ_a |x ↦ a⟩_K' ⊗ Σ_w |z_a ↦ w⟩_H |w⟩_B` (up to `O(N^-1/2)`), the `K'` cell stays recorded because the `H` key `z_a` encodes `a`. Ideal: in step 2 the simulator finds tail `[xp0]` and head `x` for every `a`, so `F([xp0])` is recorded with a key independent of `a`, `(A, K'_x)` stays in the exact post-query state, and step 3 (`cO² = 1`) returns `K'_x` to `⊥`: `ψ^I = |⊥⟩_K'x ⊗ Σ_v |[xp0] ↦ v⟩_F |x + v⟩_B`. But `V ψ^R = |μ⟩_K'x ⊗ (same)`, orthogonal: `‖ψ^I − V ψ^R‖ = √2 − O(N^-1/2)`. The failing step is the `k'` call of step 3, i.e. Lemma 7.8 via Lemma 7.6: on the state `ψ = (1/√N) Σ_a |x ↦ a⟩ |z_a ↦ w⟩` (good, nearly valid) `‖[V, L_{XK'}] ψ‖ ≈ √2`. The proof of Lemma A.1 applies Lemma 3.7 with `D_h` fixed, but the blocks indexed by `D_h` violate hypothesis (9): `V` maps different `(a, D_h^{(a)})` to the same `F` image, so the images of `[V, L]` interfere. Lemma 7.5 (`k` cells) survives: outside `badAttachK` no tail changes, independently of `D_h`.

Issue 10, exact commutator identity behind it (useful for any repair): for a cell-controlled `V = Σ_a |a⟩⟨a| ⊗ V_a` and `L = 1 − 2|e⟩⟨e|`, `e = (|⊥⟩ − |μ⟩)/√2`, with `Δ_a = V_a − V_⊥`: `[V, L] ψ = (2/√(2N)) Σ_a (|a⟩ ⊗ Δ_a ⟨e|ψ⟩ − |e⟩ ⊗ Δ_a ψ_a)` and `Σ_a Δ_a ψ_a = √N (⟨μ|Vψ⟩ − V_⊥ ⟨μ|ψ⟩)`. Hence `‖[V, L] ψ‖ ≤ √(8|S|/N) ‖ψ‖ + √2 (‖Q_x V ψ‖ + ‖Q_x ψ‖)` with `S` the change set and `Q_x = |μ⟩⟨μ|` on the cell: the commutator is small iff `V` maps valid states to (nearly) valid states, which `V` does not for `k'` cells.

Issue 1 (Lemmas 3.12, 3.13 omit query expansion): in the `W` route Lemma 3.12 is not used (one hybrid covers both ports). Lemma 3.13 is used only with perfect steps (§5), where budgets compose as stated in §5: a QROM adversary inherits `q_H ≤ Σ_calls (2 j_call − 1)`. In the fallback, Lemma 3.12' must read: indistinguishability against distinguishers making `q_p + (4l+1) q_c` primitive calls (quantum construction calls) or `q_p + 3B` (classical, `B` blocks), plus consistency at `(q_p, q_c, l)`.

Issue 2 (Eq. (37)): not needed in the `W` route; for the split architecture proved in §4 with order `t^2.5 √d`.

Issue 3 (Lemma 7.20's goodness error `β + γ`): in §4.3 the one-query lemma carries `β_j` and `γ_j` separately: `‖(MSp^S − cO_F) φ‖ ≤ 2ρ_l + 2β_j + 4γ_j + 2Λ_U`.

Issue 4 (Eq. (35) needs goodness): the tail recovery is applied on `R = recorded ∧ Good` only; the rest is charged as `‖(1 − R) U ψ‖ ≤ ρ_l + β + γ + Λ_U`.

Issue 5 (bijection onto ideal-good databases is only an injection): `V` is abandoned; `W` is shown to be an isometry by an explicit junk register (§3.2).

Issue 6 (find-tail underspecified on bad databases): frozen selection: `none` on every bad database, and tails restricted to lengths `1..l`. It is a function of `(D_k, D_k', z)`, total, and needs no order on tails (unique on good databases). Efficiency is irrelevant here (§5.4).

Issue 7 (Lemma 7.15 assumes product `K`, `K'` states): in the `W` route no recording lemma is needed. In the fallback, VCVio's `Consistency.lean` gives the joint statement: `‖P̂ − P‖² ≤ 2d/N` for the check projector `P` of `d` logged cells and its compressed conjugate `P̂`, for several databases at once (`piKron_checkProjector_mul_piKron_compressedCheckProjector_mul`), controlled on the `(X, W)` registers. On a state valid at the logged cells after the out-of-place circuit `U`, `P̂ ψ' = ψ'`, so recording fails with amplitude `ρ_l ≤ 2√(l/N)` (`d ≤ 2l`), with no fourth root (the paper's `(l 2^-c)^1/4` came from Lemma 3.8).

Issue 8 (Appendix A writes `2^{r−c}` where Section 5 has `2^{c−r}`): all counts come from `Combinatorics.lean` with `PermGood π G` (rate and pair conditions), which already absorbs the `2^{c−r}` average into `G`; no exponent appears.

Issue 9 (efficiency, XOF): §5.3 and §5.4: single squeeze of 256 bits (`≤ r`), so no XOF; the simulator's efficiency does not enter a query-only QROM bound.

## 3. The repaired proof: path materialization `W`

### 3.1 Frames

`C := C_K ⊗ C_K'`, the compression of every cell (an involution; `cO = C P C` globally, VCVio `Equivalence.lean` and Lemma 4.2). The middle frame is `C`-conjugated: `K`, `K'` hold tables `κ, κ' : X → Option Z` (total on valid states, `⊥` read as `0` by `getD 0` otherwise), and `k`, `k'` calls are the diagonal XOR oracles `P_K`, `P_K'`. `H`, `F` stay compressed in both frames.

### 3.2 Definition

For tables `(κ, κ')`, `R_{κ,κ'}` maps ideal `(D_h, D_f)` to real `H`: if `m ↦ zend_{κ,κ'}(m)` is injective on `dom D_f` and disjoint from `dom D_h`, then `|D_h ∪ {zend(m) ↦ D_f(m) + hd(m)}⟩ ⊗ |0⟩_J`, else `|D_h, D_f⟩` into an orthogonal junk summand `J`. `R = Σ_{κ,κ'} P_{κ,κ'} ⊗ R_{κ,κ'}`, `W = C R C`, acting on ideal `(K, K', H, F)` into real `(K, K', H)` plus `J`.

Isometry ([INFERENCE], slice `Materialize`): `R_{κ,κ'}` alone is not injective (an ideal `h` record at `z` and an `f` record `m` with `zend(m) = z` merge); in `W` the merged images differ in the recorded cells after the outer `C` (a hidden path's cells become recorded, entangled with the `H` key), so `W†W = 1 − E` with `E` supported on configurations where a hidden path of an `f` record ends on an existing record. Required bound: `‖E Π^{≤t}‖ ≤ n_F G l / N` (per hidden path, the last hidden cell makes the next capacity or rate uniform, at most `G` values collide by `rateCount`). Then replace `W` by the isometric part of its polar decomposition at cost `‖E‖`.

### 3.3 Exact intertwinings

`k`, `k'`: `W cO_K = C R P_K C = C P_K R C = cO_K W` since `R` is diagonal in `(κ, κ')` and `P_K` acts on `Y` controlled by `(X, κ)`. Exact, no goodness, no validity.

`π`, `π⁻¹`, local operations: act on adversary registers only. Exact.

Construction port: in the middle frame the real Msponge circuit `U† (X^hd ∘ cO_H(z)) U` with `P_K`, `P_K'` computes `zend_{κ,κ'}(m)` and `hd(m)` exactly and uncomputes exactly, so it equals `X^{hd(m)} ∘ cO_H(zend(m))` controlled on `(X, κ, κ')`. And `R ∘ (X^hd ∘ cO_F(m)) = (X^hd ∘ cO_H(zend m)) ∘ R` off the junk summand. Error per construction call: the collision amplitude `≤ √(n_F G l / N)`. No recording lemma, no validity, independent of whether the call is classical.

### 3.4 The `h` port ([INFERENCE], slice `HPort`)

Lemma: for ideal states `ψ` with sizes `≤ t`: `‖(cO_H W − W S^h) ψ‖ ≤ 2 ‖Π^bad_I ψ‖ + √(n_F G l / N) + 2√(2l/N)`, where `bad_I = ¬Good π (D_k, D_k') ∨ (∃ z ∈ dom D_h, z has a tail of length 1..l)` (ideal goodness). Proof plan. Recorded tail case (`sel = (m, hd)`): the path cells of `m` are recorded; after `C` each recorded value `a` is `|a⟩ + (|⊥⟩ − |μ⟩)/√N`, so with amplitude `1 − O(√(2l/N))` the middle values equal the records, `zend(m) = z` and `R` maps the cell `F(m)` (shift `hd`) to `H(z)`; hence `W M_{(m,hd)} = cO_H(z) W` there. No-tail case: `R`'s cell `H(z)` is the ideal `H(z)` unless some `f` record `m'` with a hidden cell has `zend(m') = z` in the branch (an `m'` with a fully recorded path has `zend(m') = z(m')`, a tailed capacity, so `≠ z`); amplitude `≤ √(n_F G / N)` by the last-hidden-cell argument. Bad case: frozen selection answers from `H`, `R` still materializes, so charge `2‖Π^bad_I ψ‖`. Main risk: the per-block bounds must be combined over superpositions; this is exactly where Lemma A.1 failed, so the combination must be done with an explicit `E†E` computation (the error images of different blocks are separated by the materialized cell sets), not with Lemma 3.7.

### 3.5 Event bound in the ideal world

`bad_I` is upward closed in `(K, K', H)` and empty at the start. `S^h` preserves `Π^bad_I` exactly: it is diagonal in `K, K'`, writes `H(z)` only when `z` has no selected tail, and `F` does not enter `bad_I`. `cO_F` does not touch `K, K', H`. Fresh fractions: `k` cell `≤ (t+1)((t+1)t + 2t) G / N`; `k'` cell `≤ ((t+1) + t((t+1)t + t + 1) G + t² G + t) / N` (the last `t`: the new tail `zi + y` lands in `dom D_h`); both `≤ ε_t := (3G(t+1)³ + t)/N` (`rateK_le`, `rateK'_le`). Steps that commute with the event projector cost nothing in the potential argument, so `‖Π^bad_I ψ^I_j‖ ≤ √6 · (q_k + q_k') · √ε_t` (generalized `eventWeight_spongeCompressedRuntime_le`).

### 3.6 Assembly and constants

Telescoping with real suffixes: `ψ^R − W ψ^I = Σ_j (real steps after j)(O^R_j W − W O^I_j) ψ^I_j`; only `h` steps and construction steps contribute. Lemma 3.6 (isometry on the oracle side) gives the advantage. With `t = max(q_k, q_k', q_h) + 1` (ideal databases grow only by adversary calls), `n_F ≤ q_c + q_h`, `δ_iso` the polar-decomposition cost:

`ε_W ≤ 2 q_h √6 (q_k + q_k') √ε_t + q_h (√(n_F G l/N) + 2√(2l/N)) + q_c √(n_F G l/N) + δ_iso`.

At Keccak sizes, QRPM `q` calls (`q_h = q_k = q_k' = 2q`, `t ≤ 2q + 1`, `G = 18`, `q_c ≤ 2^66`, `l ≤ 9`): `ε_W ≤ 815 q^3.5 / 2^256 + 2^-200` for `q ≤ 2^64` (`2^-141.3` at `q = 2^30`, `2^-71.3` at `2^50`, `2^-22.3` at `2^64`). The `q^3.5` (not `q^2.5`) comes from charging the bad amplitude at every `h` step; a projected hybrid would give `q^2.5`, not worth the work at these sizes.

## 4. Eq. (37) for the split architecture (fallback), with proof

Used only if the paper's split (indistinguishability + consistency) is kept, e.g. with a different indistinguishability repair. Throughout, the ideal world of Theorem 7.21 (`S^f` and `f`), the frozen simulator of §1, `Q_c = |μ⟩⟨μ|` on cell `c` of `K` or `K'`, `Π^¬v = 1 − Π_c (1 − Q_c)`.

### 4.1 Lemma (inspection invalidity, one call)

Statement: for `ψ` with sizes `≤ t`, valid (`Π^¬v ψ = 0`), `‖Π^¬v S^h ψ‖ ≤ √(8G(t+1)³/N) · ‖ψ‖ + √(24 G t (t+1)³ / N) · ‖Π^bad ψ‖`, with `bad = ¬Good π (D_k, D_k')`.

Proof, step 1 (union over cells as a sum of squares): the `Q_c` commute (different tensor factors), so `Π^¬v ≤ Σ_c Q_c` and `‖Π^¬v φ‖² ≤ Σ_c ‖Q_c φ‖²`; the paper's triangle inequality over cells loses a factor `√(2t)`.

Proof, step 2 (one cell): `S^h` is block diagonal in the `Z` register and in every `K, K'` cell other than `c`; fix such a block `b` and write the cell-`c` component `ψ = |⊥⟩ψ_⊥ + Σ_{a∈Z} |a⟩ψ_a`. Validity at `c` is `Σ_a ψ_a = 0`. With `M_a := M_{sel(b[c ↦ a], z)}` and `Δ_a = M_a − M_⊥`: `Q_c S^h ψ = |μ⟩ ⊗ N^-1/2 Σ_a M_a ψ_a = |μ⟩ ⊗ N^-1/2 Σ_{a ∈ S} Δ_a ψ_a`, `S = {a : sel changes}`. Since `‖Δ_a‖ ≤ 2`, Cauchy-Schwarz gives `‖Q_c S^h ψ_b‖² ≤ (4|S|/N) Σ_{a∈S} ‖ψ_{b,a}‖²`.

Proof, step 3 (change sets, from `Combinatorics.lean`): if `b[c ↦ ⊥]` is bad, every extension is bad (`Good.mono`), the frozen selection is `none` throughout, `S = ∅`. If it is good and `z` has a selected tail `m`: for good `b[c ↦ a]` the tail is unique and its path avoids `c`, so the selection is unchanged; `S ⊆ {a : b[c ↦ a] bad}`, `|S| ≤ s_t := 3G(t+1)³`, and `Σ_{a∈S} ‖ψ_a‖² ≤ ‖Π^bad ψ_b‖²`. If it is good and `z` has no selected tail: a `k` cell creates a new tail only through a new intermediate pair `π(c, z_0 + a)` with `z_0` an old tailed capacity (`≤ t+1`) and rate in `dom D_k'` (`≤ t`), at most `G` values each (`rateCount`): `|S| ≤ G t (t+1)`. A `k'` cell has no effect unless an intermediate pair `(c, zi)` exists (`update_k'_tail_of_forall`); then `zi + a = z` is one value and deeper new tails need a new pair `π(xp, zi + a + D_k xp)` with rate in `dom D_k'`: `|S| ≤ 1 + G t²`.

Proof, step 4 (sum): at most `t` occupied cells in each of `K`, `K'`, and `Σ_c ‖Π^{c occupied} φ‖² ≤ 2t ‖φ‖²`. Hence `Σ_c ‖Q_c S^h ψ‖² ≤ (4/N)(t · G t(t+1) + t (1 + G t²)) ‖ψ‖² + (4 s_t / N) · 2t · ‖Π^bad ψ‖² ≤ (8G(t+1)³/N) ‖ψ‖² + (24 G t (t+1)³ / N) ‖Π^bad ψ‖²`, and `√(A + B) ≤ √A + √B`.

### 4.2 Theorem (Eq. (37) repaired)

Every operation of the ideal world other than `S^h` commutes with `Π^v_{KK'}` (compressed calls on `K`, `K'`, `H`, `F`, controlled branches of `M`, adversary unitaries). Writing `ψ = Π^v ψ + Π^¬v ψ` and using unitarity: `γ_{j+1} ≤ γ_j + ν(Π^v ψ_j)`, and `‖Π^bad Π^v ψ‖ ≤ β_j + γ_j`. With `κ = √(24 G t (t+1)³ / N)` (`≤ 2^-60` for `t ≤ 2^64`), by induction `γ_j ≤ (1 + κ)^{n_h} · n_h · (√(8G(t+1)³/N) + κ β_max) ≤ 1.001 · n_h · 12 (t+1)^1.5 / 2^256 + 2^-300` at `G = 18`, where `n_h` counts `S^h` calls before step `j` (adversary calls only: hash queries in the ideal prefix are `cO_F`). Order `t^2.5 √d`, against the printed `t^3.5 √d` and the naive `t^4.5 √d`; the gain is the sum of squares (step 1) and the frozen selection (no `t β` term).

### 4.3 Consistency total (fallback)

One-query lemma (corrected Lemma 7.20): for an ideal prefix state `φ` (sizes `≤ t`), `ψ = Π^v φ`: on `R = recorded ∧ Good` after `U`, the selected tail of the computed `z` is the message and the head is `Hd`, so `X^Hd ∘ S^h = cO_F(m)` there exactly; `cO_F` commutes with `U`. Hence `‖(MSp^S − cO_F) φ‖ ≤ 2ρ_l + 2β_j + 4γ_j + 2Λ_U` with `ρ_l = 2√(l/N)` (§2 issue 7), `Λ_U ≤ 2l √(6 ε_{t+2l})` (leaks inside `U`, transition capacity via `commutator_compressedOracle_sizeProjector_sq_le`). At Keccak sizes with `q` QRPM calls: per construction query about `679 q^2.5 / 2^256`, so `q_c ≤ 2^65` honest calls cost `2^-106.6` at `q = 2^30`. The indistinguishability half would still need a repaired isometry (§2 issue 10).

## 5. Conversions to the QROM interface

### 5.1 Msponge to sponge (Lemma 5.4 with budgets)

The XOR sponge is `Sp(m) = MSp(absorbTail m)` (`Sponge.Hash.absorbTail`), where `absorbTail` needs the rates after each prefix, i.e. `C_2^g` with `j` calls of `g = MSp` for `j` blocks (`2j − 1` for a quantum out-of-place evaluation). Ideal side: `(g, C_2^g) ≡ (C_1^{f'}, f')` exactly as joint truth-table laws (Lemma 5.5, by induction on length: `fix` is a bijection whose recursion uses only shorter inputs). The simulator for the sponge is `S^{C_1^{f'}}`; one `g` call on a tail of length `j` costs `2j − 1` calls of `f'` (compute `fix` of the prefixes, query, uncompute).

### 5.2 Padding and truncation (replaces Claim 3.15)

`HashDomain` = byte strings of length `≤ 1088` ([qrom-design.md](qrom-design.md) §1); padded with Keccak's pad10*1 they have `≤ 9` blocks of 136 bytes (scheme inputs `≤ 1072` bytes need `≤ 8`). The RO `f' : Msg 9 → X` is simulated perfectly from `H : HashDomain → BitVec 256`: on a block list that is a valid padding `pad(s)`, the first 256 bits are `H(s)` and the other 832 bits come from a private compressed oracle; on other lists, all bits are private. One `f'` call costs at most one `H` call. Perfect (the joint laws are equal), so it composes with no loss.

### 5.3 Single squeeze

Keccak-256 outputs the first 256 bits of the rate after absorption, `256 ≤ 1088`: one squeeze; no XOF statement is needed.

### 5.4 The composed adversary and its budget

`A^{QRPM}` with `q` permutation calls becomes, by `Sponge.Simulate` (exact), a program with `2q` calls of each of `h, k, k'`. In the ideal world `A' := A^{S^{C_1^{T^H}}}` is a QROM adversary for the single-stage SUF-CMA game of [qrom-design.md](qrom-design.md) (challenger hashes with `H`). Each `S^h` call with a selected tail of length `j ≤ l` makes `2j − 1` `H` calls; tails longer than `l` are `none`. So `q_H ≤ 2(2l − 1) q = 34 q` (`l = 9`), and `q_H = 2q` if every selected tail has one block. The QROM bounds are query-only, so the (noncomputable) simulator's running time is irrelevant. Final: `Pr_QRPM[win] ≤ bound_QROM(q_H) + ε_W + 2^-777`.

## 6. The comparison

leanXMSS: direct `((28q + 21·2^14 √q + 75·2^30)/2^64)²`; route 1 `((4.5 q_H + 2^17.1 √q_H + 2^33.1)/2^64)² + ε_W`, `√Pr` coefficient `153 q` (worst) or `9 q` (one-block tails) against `28 q`. leanSPHINCS: direct `((4611q + 2^11 √q + 2^36)/2^64)²`; route 1 `((5.86 q_H + 2^9 √q_H + 2^32.5)/2^64)² + ε_W`, coefficient `199 q` or `11.7 q` against `4611 q`. Numbers in §0. Why: the QROM proof prices one `H` call per target class at `√6 · 2^-64` and gets the joint FORS digest (route B) for free, while the direct QRPM proof pays `T = 6q` per permutation call and, for leanSPHINCS, the `2^16` half-coverage loss; the indifferentiability conversion pays `2(2l − 1)` `H` calls per permutation call. The printed Theorem 7.22, even if its proof were fixed as stated, would be vacuous here: with the honest calls counted, `l² √(q⁹ d) = 2^42.5` at `q = 2^65`, and `2^-16` already at the expected `2^52` grinding calls.

## 7. Slices (all under `Quantum/Sponge/Indifferentiability/`)

| Slice | Module | Contract | Depends on | Lines |
|---|---|---|---|---|
| I0 | (paper, no Lean) | Written proofs of `Materialize` isometry (§3.2) and `HPort` (§3.4) with the `E†E` combination; reviewer sign-off before I5/I8 start | §2 counterexample | 0 |
| I1 | `Selection.lean` | frozen `sel`, `hd`, uniqueness on `Good`, change-set bounds per (cell, `z`): `≤ G t (t+1)` (`k`), `≤ 1 + G t²` (`k'`), bad-only when a tail exists | `Database`, `Combinatorics` | 600 |
| I2 | `Paths.lean` | `zend`, `hd` on partial tables with `getD 0`; agreement with `IsTail` on recorded paths; last-hidden-cell collision count `≤ G` | `Hash`, `Database` | 500 |
| I3 | `Simulator.lean` | four-database register, `S^h` as a database-controlled unitary, ideal runtime (`EmulatedOracle` + `QuantumRuntime`), `φ` ports via `Simulate` | I1, `Oracle/Runtime`, `Simulate` | 700 |
| I4 | `IdealEvent.lean` | `bad_I` up-closed, fresh fractions `ε_t`, `S^h` and `cO_F` preserve the projector, generalized event bound `√6 (q_k + q_k') √ε_t` | I3, `Oracle/Event` | 800 |
| I5 | `Materialize.lean` | `R`, junk summand, `W = C R C`, `W†W = 1 − E`, `‖E‖` bound, isometric part, initial states | I2, VCVio `Equivalence` (`compressAll`) | 1400 |
| I6 | `Commute.lean` | `W cO_K = cO_K W`, `W cO_K' = cO_K' W`, `π` and local steps | I5 | 300 |
| I7 | `HashPort.lean` | middle-frame Msponge circuit = `X^hd ∘ cO_H(zend m)` exactly; `R` intertwines it with `X^hd ∘ cO_F(m)` off junk; collision amplitude | I2, I5 | 900 |
| I8 | `HPort.lean` | §3.4 lemma with constants | I1, I4, I5 | 1600 |
| I9 | `Hybrid.lean` | telescoping over runs with an oracle-side isometry (Lemma 3.6 in `QuantumRuntime` terms), `ε_W` assembly, Keccak closed form | I4, I6, I7, I8 | 900 |
| I10 | `Fix.lean` | `fix`, `fix⁻¹`, Lemma 5.5 (perfect, joint laws), converters `C_1` (`2j−1` calls), `C_2`, `Sp = C_2^MSp` from `absorbTail` | `Hash` | 900 |
| I11 | `Pad.lean` | `HashDomain` ↔ padded block lists (`Xmss/Keccak` view), truncation converter, perfect simulation of `f'` from `H` | I10, `qrom` F1 | 600 |
| I12 | `Composition.lean` | `A ↦ A'`, `q_H ≤ 2(2l−1) q`, game fidelity, `Pr ≤ bound_QROM(q_H) + ε_W + 2^-777` | I9, I11, `PermTail`, qrom X11/S11 | 900 |
| I13 | `Xmss/Route1.lean`, `Sphincs/Route1.lean` | closed forms and the §0 numbers | I12 | 300 + 300 |
| F1 | `InspectionValidity.lean` (fallback) | §4.1 and §4.2 | I1, I3 | 900 |
| F2 | `Recording.lean` (fallback) | `ρ_l = 2√(l/N)` via `Consistency.lean`, corrected Lemma 7.20 | F1, VCVio `Consistency` | 700 |

Order: I0 first (gate); I1, I2, I10, I11 in parallel at once (independent of the risk); then I3, I4; then I5 to I9; then I12, I13. Total about 11.2k lines plus 1.6k fallback.

## 8. Reuse of existing modules

`Sponge/Database`: `Dbs`, `IsTail`, `HasTail`, `IP`, `Good`, `Extends`, `PermGood` unchanged; `Good.mono` gives the frozen-selection monotonicity. `Sponge/Combinatorics`: `update_k_tail`, `update_k'_tail_of_forall`, `update_k'_of_not_mem`, `card_badAttachK_le`, `card_badCompleteK'_le` feed the change sets of I1 and the fresh fractions of I4 (`rateCount`, `card_rate_shift` for the `≤ G` per pair counts). `Sponge/Oracle/Runtime`: `DbReg`, `toDbs`, the register splits and `EmulatedOracle`; I3 extends the register by `Database (Msg l) X` and the junk summand lives only in proofs. `Sponge/Oracle/Event`: `UpClosed`, `FreshBound`, `dbsProjector`, `dbGrade`, `commutator_compressedOracle_sizeProjector_sq_le` (the `√6` per call), and the potential argument of `rpow_inv_two_eventWeight_spongeCompressedRuntime_le`, generalized in I4 to runtimes with steps that commute with the event projector. `Sponge/Simulate` (QRPM to `h, k, k'`, `2q` calls each), `Sponge/PermTail` and `Sponge/Keccak` (`G = 18`, `2^-777`, `rateK_le`, `rateK'_le`), `Sponge/Hash` (`absorb`, `absorbTail` = `fix⁻¹`), `Xmss/Keccak` (byte to block view, to be shared as `KeccakView` per the SPHINCS plan). VCVio: `Equivalence` (`compressAll`, `cO = C P C`), `Action` (basis formulas for `cO`), `Size` (database growth), `Consistency` (fallback recording), `CommutatorSharp` (not needed in the `W` route).

## 9. Risks

R1 (high): the `HPort` lemma (§3.4) must combine per-block bounds over superpositions; Lemma A.1 failed exactly there. Mitigation: gate I0, explicit `E†E` computation, test the counterexample family (uncompute after `h`, phase queries with `Y` in Fourier states) on paper.

R2 (high): `W` is only approximately isometric (§3.2); the overlap bound `n_F G l / N` is argued from the last hidden cell and must also cover `f` records sharing hidden prefixes (common prefixes are materialized once; the walk is over a canonical order of `dom D_f`).

R3 (medium): the order of `ε_W` is irrelevant at our sizes (`2^-71` at `q = 2^50`), but if I8 only yields a bound with `t` including the honest calls (as in the paper), the honest `2^65` calls make it vacuous; the design depends on ideal databases growing only by adversary calls.

R4 (medium): the `2(2l − 1)` factor of §5.4 is worst case and costs 2.5 bits for leanXMSS; a tighter count (only prefixes that are valid paddings call `H`) needs a per-call charge in the QROM statement, not available in [qrom-design.md](qrom-design.md)'s interface.

R5 (low): fallback F1/F2 alone does not give indifferentiability (issue 10); it is useful only with a different indistinguishability repair.

R6 (low, Lean): the four-database register and the middle frame live on huge types; follow [qrpm-plan.md](qrpm-plan.md)'s kernel traps (abstract `X`, `Z`, `Msg l`; named Fintype instances; no `rfl` across `Function.update` on Keccak types).

* Integrator note (IndiffBase): I1, I2, I10, I11 committed (+ FixCircuit, PadCircuit). Simulating f' from H costs 2 calls (HashOutput adds mod 2^256, rate xors): q_H <= 4(2l-1)q = 68q worst case, 4q one-block tails, unless the QROM's output group becomes xor (Fin 256 -> ZMod 2). C1/C2 make exactly 2l-1 calls.

* DECISION (integrator): route paused after IndiffReach ([indiff-reach.md](indiff-reach.md)): reachable-state lemma for the h-port and construction bounds unproved (8 to 12 pages estimated), I5-I9 not started; keep I1, I2, I10, I11. Reopen only with a reviewed paper proof.
