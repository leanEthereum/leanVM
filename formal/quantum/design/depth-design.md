# Depth-limited (parallel-query) security of leanXMSS and leanSPHINCS in the QRPM and the QROM: design

Scope: a parallel-query (depth-limited) version of the four pinned theorems (`Quantum.Xmss.Assembly.leanXmss_qrpm_security`, `Quantum.Sphincs.Assembly.leanSphincs_qrpm_security`, `Quantum.Qrom.Xmss.leanXmss_qrom_security`, `Quantum.Qrom.Sphincs.leanSphincs_qrom_security`), the parallel transition lemma it rests on (proved here on paper with explicit constants and checked by exact simulation), the depth-aware closed forms, and the comparison with NIST category 1 under MAXDEPTH. Design only: no Lean was edited or built. [INFERENCE] marks claims not checked against Lean or by computation. Interface agreed with GateCostDesign ([gatecost-design.md](gatecost-design.md)): width-indexed rounds, `q` = total width (oracle calls), `d` = number of rounds.

## 0. Result

The model: an adversary round is one call of a port `hashPar w` (QROM) or `permPar w dir` (QRPM) acting on `w` disjoint query registers at once; `q = Σ_r w_r` counts oracle calls, `d` counts rounds (sequential query depth). The sequential theorems are the case `w_r = 1`, `d = q`.

The parallel transition lemma (§2, Lemma B and Corollary C): for a database event that is a union of one-cell targets (every QROM event of the chain, and the QRPM events restricted to `h` cells), one round of width `w` raises the square root of the event weight by at most `√(6·Σ_j ε_j) ≤ √(6·w·ε)`, against `w·√(6ε)` for `w` sequential calls. Summed over rounds with Cauchy-Schwarz, `Σ_r √(6 w_r ε) ≤ √(6 ε d q)`: the Grover-type term `6 q² ε` of the sequential bound becomes `6 q d ε`. The constant `6` is VCVio's one-cell commutator constant and is sharp (numerics §7: `5.7188` at `N = 32`, `→ 6`). The hidden-value hybrid improves the same way (§3): `2q·2^-64` becomes `2√(q d)·2^-64`.

Depth-aware bounds (`d' = min(d, q)`, all amplitudes in units of `2^-64`):

```
Pr ≤ ((a·√(q·d') + e·q + b·√q + c) / 2^64)²
```

| Theorem | a (event + hybrid) | e | b | c | valid for | Pr ≤ 1/2 needs |
|---|---|---|---|---|---|---|
| XMSS QROM | 4.45 = 2.45 + 2 | 2^-35.5 | 0.523·2^17 | 0.709·2^33 | q ≤ 2^100 | q·d ≥ 2^122.7 |
| SPHINCS QROM | 5.86 = 3.852 + 2 | 2^-55 | 257.3 | 1.818·2^32 | q ≤ 2^100 | q·d ≥ 2^121.9 |
| XMSS QRPM | 20.5 = 8.49 + 12.01 | 2^-32.1 | 22.2·2^14 | 75·2^30 | q ≤ 2^96 | q·d ≥ 2^118.3 |
| SPHINCS QRPM | 2666 = 2636 + 30 | 2^-48 | 2^11 | 2^36 | q ≤ 2^84 | q·d ≥ 2^104.2 |

(The last column ignores `b`, `c`, `e`.) Reference: `w` parallel Grover searches of depth `d` on one 128-bit target succeed with about `4 q d / 2^128` (`a = 2`); XMSS QROM is within `2.3` bits of it. At `d = q` every row is at most the pinned sequential bound except for the `b`, `e` adjustments of the QRPM rows (the QRPM `a` drops from 28 to 20.5 and from 4611 to 2666 because only `h` cells carry the `2^-128` fraction, §4.4). The `e·q` term is new: the sequential closed forms absorbed `q²` terms of the classical costs under `q ≤ 2^64` (§5). The `b√q` term (expected adversary-recorded mass on later-revealed trial cells, a counting term) is not improved by depth and matters at MAXDEPTH `2^40` (§6).

NIST category 1 (§6), gates `G` needed for `Pr ≥ 1/2`, margin `log2 G - log2(K/MD)` against AES-128's `K/MAXDEPTH` with `K = 2^157` (NIST 2022) and `K = 2^170` (NIST 2016), clean Keccak-f query costs from the literature (SJS: Song-Jang-Seo 2023 low depth, `G_K = 2^21.29`, `D_K = 2^11.98`; Amy: Amy et al. 2016 in place, `G_K = 2^26.06`, `D_K = 2^14.43`):

| | MD = 2^40 (SJS / Amy) | MD = 2^64 (SJS / Amy) | MD = 2^96 (SJS / Amy) |
|---|---|---|---|
| XMSS QROM | -3.0 / +2.8 (2^157); -16.0 / -10.2 (2^170) | -1.0 / +6.2; -14.0 / -6.8 | G = 2^82.6 / 2^87.4 (AES unconstrained 2^82.4) |
| SPHINCS QROM | -1.8 / +5.4; -14.8 / -7.6 | -1.8 / +5.4; -14.8 / -7.6 | 2^82.2 / 2^87.0 |
| XMSS QRPM | -7.6 / -1.9; -20.6 / -14.9 | -5.4 / +1.8; -18.4 / -11.2 | 2^80.4 / 2^85.2 |
| SPHINCS QRPM | -19.5 / -12.3; -32.5 / -25.3 | -19.5 / -12.3 | 2^73.4 / 2^78.2 |
| ideal Grover, one 128-bit target | +1.3 / +8.5 (2^157) | +1.3 / +8.5 | |

Without the depth layer the pinned theorems give at MAXDEPTH `2^40` only `G ≥ 2^82.6` (XMSS QROM, SJS) against the threshold `2^117`, 34.4 bits short; the depth theorems recover all of it except 3 bits (SJS) and pass by 2.8 bits with the in-place circuit. Against the 2016 figure `2^170/MD` nothing passes, not even an ideal Grover search on one 128-bit target (11.7 bits short with the SJS query): that gap is a property of 128-bit digests under that benchmark, not of the proofs.

Slices (§8): generic parallel ports and runtime (D1, D2), the parallel commutator lemma (D3), the round-graded event bound (D4) and hybrid (D5), the parallel games (D6, D7), and one depth file per theorem reusing every cost lemma of the sequential chain unchanged on the serialized adversary (XD, SD, XPD, SPD). About 14.6k lines.

## 1. The model and the target statements (slices D1, D6, D7)

### 1.1 Parallel queries are rounds of disjoint calls

In the standard parallel-query QROM (Chung-Fehr-Huang-Liao 2021 §4.4; Zalka 1999; Jeffery-Magniez-de Wolf 2017) a `w`-parallel query is `O^w : |x⃗, y⃗⟩|H⟩ ↦ |x⃗, y⃗ + H(x⃗)⟩|H⟩`, the `w` oracle applications on disjoint register pairs. For a fixed function they are basis maps on disjoint registers and commute, so `O^w` is the product of `w` consecutive single calls with no adversary operation in between. The definition below takes this as the semantics: a round is a block of `w` calls on the components, in order. This keeps the model statement auditable (no new oracle semantics, only a substitution into the pinned games) and lets the whole sequential chain run on the serialized adversary. The same holds in the QRPM with `π` or `π⁻¹` per slot.

Widths are per round and may depend on earlier measurement outcomes (adaptive). A round of width 0 is allowed and costs nothing in the bound (`d' = min(d, q)`). Padding is never needed, which matters for the gate translation (GateCostDesign's point: a round of width `2^80` followed by `2^40` rounds of width 1 must cost `Σ w_r·d`, not `max w·d²`).

### 1.2 Generic layer (D1)

```lean
namespace Quantum.Par
/-- Rounds of a spec's ports: `w` calls on the components of `Π i : Fin w, spec.In (f i)`. -/
inductive ParPort (P : Type) | round (w : ℕ) (f : Fin w → P)
@[reducible] def parSpec (spec : QuantumOracleSpec) (quantum : spec.Port → Prop) : QuantumOracleSpec where
  Port := spec.Port ⊕ ParPort {p // quantum p}      -- classical ports (signing) stay single
  In  | .inl p => spec.In p | .inr (.round w f) => QReg.of (Π i, spec.In (f i))
  Out | .inl p => spec.Out p | .inr (.round w f) => QReg.of (Π i, spec.Out (f i))
  Result | .inl p => spec.Result p | .inr _ => Unit
def widthCharge : (parSpec spec quantum).Port → ℕ | .inr (.round w _) => w | .inl _ => 0
def roundCharge : (parSpec spec quantum).Port → ℕ | .inr (.round _ _) => 1 | .inl _ => 0
/-- A round is its `w` calls in order. -/
noncomputable def parToSeq : CommandSubstitution (parSpec spec quantum) spec
/-- The runtime whose round port is the product of the component ports' unitaries. -/
noncomputable def QuantumRuntime.par (R : QuantumRuntime spec) (hU : ∀ p, quantum p → R.IsUnitaryPort p) :
    QuantumRuntime (parSpec spec quantum)
theorem run_subst_parToSeq : R.run I (x.subst parToSeq) ρ = (R.par hU).run I x ρ
theorem isChargeBound_subst_parToSeq : x.IsChargeBound widthCharge q → (x.subst parToSeq).IsChargeBound quantumCharge q
theorem totalWeight_subst_parToSeq (hw : weight vanishes on quantum ports) : R.totalWeight I w (x.subst parToSeq) ρ = (R.par hU).totalWeight I w' x ρ
end Quantum.Par
```

`run_subst_parToSeq` is induction on `x`; at a round it is `run` of `w` consecutive calls on the components equals one call of the product (`R.par` defines the product in the order `0, …, w-1`, so this is definitional up to the register relabelling). No commutation is needed for this lemma.

### 1.3 The parallel games (D6 QROM, D7 QRPM)

```lean
namespace Quantum.Qrom.SufCma
inductive AdvPortPar (Req : Type) | hashPar (w : ℕ) | sign (r : Req)
@[reducible] def advSpecPar : QuantumOracleSpec.{0, 0} where
  Port := AdvPortPar Req
  In | .hashPar w => QReg.of (Fin w → HashDomain × HashOutput) | .sign _ => QReg.of Unit
  Out | .hashPar w => QReg.of (Fin w → HashDomain × HashOutput) | .sign _ => QReg.of Unit
  Result | .hashPar _ => Unit | .sign _ => Resp
abbrev AdversaryPar := PK → QComp (advSpecPar Req Resp) (QReg.of Unit) (QReg.of Unit) F
def widthCharge : AdvPortPar Req → ℕ | .hashPar w => w | .sign _ => 0
def roundCharge : AdvPortPar Req → ℕ | .hashPar _ => 1 | .sign _ => 0
def signChargePar : AdvPortPar Req → ℕ | .hashPar _ => 0 | .sign _ => 1
/-- A round of width `w`: the `w` hash calls on the components, in order (they commute). -/
noncomputable def toSeq : CommandSubstitution (advSpecPar Req Resp) (advSpec Req Resp)
noncomputable def winProbPar [Fintype Seed] (sch) (A : AdversaryPar …) : ℝ≥0∞ := winProb sch (fun pk ↦ (A pk).subst toSeq)
def QuantumStronglyUnforgeablePar [Fintype Seed] (sch) (limit : ℕ) (bound : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ q d A, (∀ pk, IFreeM.IsChargeBound (A pk) (cmdCharge widthCharge) q) →
    (∀ pk, IFreeM.IsChargeBound (A pk) (cmdCharge roundCharge) d) →
    (∀ pk, IFreeM.IsChargeBound (A pk) (cmdCharge signChargePar) limit) → winProbPar sch A ≤ bound q d
/-- Fidelity: for each function `H`, a round is the product unitary `|x⃗, y⃗⟩ ↦ |x⃗, y⃗ + H x⃗⟩`. -/
theorem run_toSeq_eq_parOracle (H : HashDomain → HashOutput) : …
end Quantum.Qrom.SufCma
```

QRPM (D7): `Quantum.SufCma.AdvPortPar | permPar (w : ℕ) (dir : Fin w → PermutationPort) | sign (r : Req)`, `In (.permPar w dir) = QReg.of (Fin w → (X × Z) × (X × Z))`, same charges, `winProbPar`, `QuantumStronglyUnforgeablePar`.

End theorems (bounds defined from the sequential chain's terms, §5):

```lean
theorem Quantum.Qrom.Xmss.leanXmss_qrom_depth_security :
    Qrom.SufCma.QuantumStronglyUnforgeablePar xmssRom lifetime xmssQromDepthBound
theorem xmssQromDepthBound_le (hq : q ≤ 2^100) : xmssQromDepthBound q d ≤
    ENNReal.ofReal (((4.45 * √(q * min d q) + q / 2^35.5 + 0.523 * 2^17 * √q + 0.709 * 2^33) / 2^64)^2)
theorem Quantum.Qrom.Sphincs.leanSphincs_qrom_depth_security :
    Qrom.SufCma.QuantumStronglyUnforgeablePar sphincsRom signatureLimit sphincsQromDepthBound
theorem sphincsQromDepthBound_le (hq : q ≤ 2^100) : sphincsQromDepthBound q d ≤
    ENNReal.ofReal (((5.86 * √(q * min d q) + q / 2^55 + 257.3 * √q + 1.818 * 2^32) / 2^64)^2)
theorem Quantum.Xmss.Assembly.leanXmss_qrpm_depth_security :
    SufCma.QuantumStronglyUnforgeablePar sufCmaScheme keccakStateEquiv lifetime qrpmDepthBound
theorem qrpmDepthBound_le (hq : q ≤ 2^96) : qrpmDepthBound q d ≤
    ENNReal.ofReal (((20.5 * √(q * min d q) + q / 2^32.1 + 22.2 * 2^14 * √q + 75 * 2^30) / 2^64)^2)
theorem Quantum.Sphincs.Assembly.leanSphincs_qrpm_depth_security :
    SufCma.QuantumStronglyUnforgeablePar … sphincsQrpmDepthBound
theorem sphincsQrpmDepthBound_le (hq : q ≤ 2^84) : sphincsQrpmDepthBound q d ≤
    ENNReal.ofReal (((2666 * √(q * min d q) + q / 2^48 + 2^11 * √q + 2^36) / 2^64)^2)
/-- Consistency: a sequential adversary is a parallel one with `w = 1`, `d = q`. -/
theorem xmssQromDepthBound_self_le : xmssQromDepthBound q q ≤ xmssQromBound q   -- QROM rows; QRPM rows: `≤` up to the b adjustment
```

Decimal exponents are written as rationals in Lean (`2^-35.5 ≤ 0.7072·2^-35`, `2^-32.1 ≤ 0.934·2^-32`).

## 2. The parallel transition lemma

### 2.1 Setting and block reduction

One compressed cell: register `C[Ȳ]`, `Ȳ = Y ∪ {⊥}`, `N = |Y|`. For a character `ψ ≠ 0` the compressed phase oracle on the cell is `V_ψ = C M_ψ C`, with `C` the involution swapping `|⊥⟩` and `|φ₀⟩ = N^{-1/2} Σ_u |u⟩` and `M_ψ = diag(1, ψ(u))`; its entries are CFHL's Figure 1: `V(⊥,⊥) = 0`, `|V(u,⊥)| = |V(⊥,u)| = N^{-1/2}`, `V(u,u) = (1 - 2/N)ψ(u) + 1/N`, `V(u,r) = (1 - ψ(u) - ψ(r))/N` (checked numerically, §7). `V_0 = 1`, `V_ψᴴ = V_ψ̄`.

A round of width `w` in the phase basis of its `w` output registers, at query tuple `x⃗` and characters `ψ⃗`, acts on the database as `U = ⊗_{c} V_{Ψ_c}` over the distinct queried cells `c`, with `Ψ_c = Σ_{i : x_i = c} ψ_i` (the compressed calls on one cell compose to the cell oracle of the summed character; CFHL §4.4: the `cO_{x_i ŷ_i}` commute and act on cell `x_i` only). Cells with `Ψ_c = 0` are untouched. Write `c_1, …, c_k` (`k ≤ w`) for the cells with `Ψ ≠ 0`, `r ∈ Ȳ^k` for their contents and `R` for the rest of the database and the classical data (hardwired cells `W`, memory `M`). `U` is block diagonal in `(x⃗, ψ⃗, R)`, and the event projector `Q = diag(1_S)` is diagonal, so every operator norm below is the maximum over blocks of the block norm; `S_block = {r | (r, R) ∈ S}`. Hardwired cells are answered from `W` (a classical shift) and are never block coordinates. For an upward-closed `S`, if `D₀ := (⊥^k, R) ∈ S` then `S_block` is everything and the block commutator is `0`; assume `D₀ ∉ S`. The grade constraint: if the round's input has at most `n` entries then every configuration in the block has at most `n + k` entries, so fresh bounds are needed below `n + w` entries (the sequential `FreshBound S (n + K + 1)` becomes `FreshBound S (n + K + w)` per round).

### 2.2 Lemma 0 (the two directions)

`[Q, U] = Q U (1 - Q) - (1 - Q) U Q`. The two terms have orthogonal domains and orthogonal ranges, so `‖[Q,U] x‖² = ‖Q U (1-Q) x‖² + ‖(1-Q) U Q x‖²` and `‖[Q,U]‖ = max(‖Q U (1-Q)‖, ‖(1-Q) U Q‖)`. Moreover `(1-Q) U Q = (Q Uᴴ (1-Q))ᴴ` and `Uᴴ = ⊗ V_{Ψ̄_c}` has the same form. Every bound below on `‖Q U (1-Q)‖` uses only hypotheses that do not mention the characters, so it bounds `‖[Q, U]‖` as well. (Numerics §7 checks `‖[Q,U]‖ = max(into, out)` on every instance.)

### 2.3 Lemma A (one cell, sharp constant 6)

For `β ⊆ Y` (so `⊥ ∉ β`) and `ψ ≠ 0`: `‖Π_β V_ψ (1 - Π_β)‖² ≤ ‖[Π_β, V_ψ]‖² ≤ 6 |β| / N`.

Proof: the one-cell database with label `1_β` is upward closed (a filled cell is never refilled; filling `⊥` enters `β` for `|β|` of the `N` answers), so its instability at any `t ≥ 1` is `|β|/N` (`Quantum.Sponge.instability_le_of_fresh`), and VCVio's `l2_opNorm_labelProjector_commutator_truncatedOracle_sq_le_six_mul` gives `≤ 6·|β|/N` (truncation is vacuous for one cell). Sharpness: take `ψ(u) = -1` on `β` (e.g. `ψ = χ_{N/2}`, `β ⊆ odd values`); then `Π_β V (1 - Π_β) = |1_β⟩⟨v|` up to phases with `‖v‖² = 1/N·(1 + ‖a + b‖²)`, `a_r = (1 - ψ(r))/√N`, `b_r = 1/√N` over `r ∉ β`, `‖a‖² → 2`, `‖b‖² → 1`, `⟨a,b⟩ → 1`, so `‖·‖² → 6|β|/N`. Numerics: `5.7188·|β|/N` at `N = 32`.

### 2.4 Lemma B (a cover by one-coordinate sets, with influence)

Hypotheses, for one block (`k` cells):
* (H1) cover: there are maps `β_j : Ȳ^{[k]∖j} → 2^Y` with `S_block = ⋃_j G_j`, `G_j := {r | r_j ≠ ⊥ ∧ r_j ∈ β_j(r_{-j})}`;
* (H2) small targets: `|β_j(s)| ≤ ε_j N` for every `s`;
* (H3) small influence: for `i ≠ j` and every assignment of the coordinates other than `i, j` there is `λ_ij ⊆ Y` with `|λ_ij| ≤ α_ij N` such that `β_j` is constant as `r_i` ranges over `Ȳ ∖ λ_ij`.

Conclusion: `‖Q U (1-Q)‖² ≤ Σ_j (√(6 ε_j) + κ_j)²` with `κ_j = Σ_{i≠j} √(12 α_ij)`, hence `‖[Q,U]‖ ≤ √(6 Σ_j ε_j) + (Σ_j κ_j²)^{1/2}` (Minkowski).

Proof. Step 1 (orthogonalize, CFHL Thm 5.17): `M_j := G_j ∖ ⋃_{i<j} G_i` are orthogonal diagonal projectors with `Σ_j M_j = Q` on the block (H1) and `M_j ≤ G_j ≤ Q`. For any `x`, Pythagoras gives `‖Q U (1-Q) x‖² = Σ_j ‖M_j U (1-Q) x‖²`, and `M_j U (1-Q) x = M_j · G_j U (1 - G_j) · (1-Q) x` because `M_j = M_j G_j` and `1 - Q = (1 - G_j)(1 - Q)`. So `‖Q U (1-Q)‖² ≤ Σ_j ‖G_j U (1 - G_j)‖²`. Step 2 (split the round): `U = V^{(j)} U_{-j}` with `V^{(j)}` on coordinate `j` and `U_{-j} = ⊗_{i≠j} V^{(i)}`; `G_j U_{-j} = U_{-j} G_j + [G_j, U_{-j}]`, so `‖G_j U (1-G_j)‖ ≤ ‖G_j V^{(j)} (1-G_j)‖ + ‖[G_j, U_{-j}]‖`. Step 3 (the own coordinate): `G_j = Σ_s |s⟩⟨s| ⊗ Π_{β_j(s)}` and `V^{(j)} = 1 ⊗ V`, so `‖G_j V^{(j)} (1-G_j)‖ = max_s ‖Π_{β_j(s)} V (1 - Π_{β_j(s)})‖ ≤ √(6 ε_j)` by Lemma A and (H2). Step 4 (the other coordinates): by Leibniz `[G_j, ⊗_{i≠j} V^{(i)}] = Σ_{i≠j} (Π_{i'<i} V^{(i')}) [G_j, V^{(i)}] (Π_{i'>i} V^{(i')})`, so `‖[G_j, U_{-j}]‖ ≤ Σ_{i≠j} ‖[G_j, V^{(i)}]‖`. Fix the coordinates other than `i, j` (block diagonal); then `G_j = Σ_{a∈Ȳ} |a⟩⟨a| ⊗ Π_{β(a)}` on `(i, j)`. Write `V = Δ + F` (diagonal and off-diagonal parts); `[G_j, Δ ⊗ 1] = 0`, and `[G_j, F ⊗ 1]` has the block entries `F(a', a) (Π_{β(a')} - Π_{β(a)})` for `a' ≠ a`, which vanish unless `a ∈ λ` or `a' ∈ λ` (H3). The norm of a block matrix is at most the norm of the matrix of block norms, which is at most its Frobenius norm: `Σ_{a'∈λ} Σ_{a≠a'} |V(a',a)|² + Σ_{a∈λ} Σ_{a'≠a} |V(a',a)|²`. A row or column of the unitary `V` at a filled `u` has off-diagonal mass `1 - |V(u,u)|² ≤ 1 - (1 - 3/N)² ≤ 6/N`, so the sum is at most `2 |λ| · 6/N = 12 α_ij` and `‖[G_j, V^{(i)}]‖ ≤ √(12 α_ij)`. Step 5: combine Steps 1-4; the other direction by Lemma 0. ∎

### 2.5 Corollary C (one-cell targets: the QROM events)

If `S = {D | ∃ x, D x = some y ∧ y ∈ tgt(c, x)}` with targets depending only on the classical data `c` (Qrom's `CellTargetBad`, F6), then on every block with `D₀ ∉ S`, `S_block = ⋃_j {r_j ∈ tgt(c, c_j)}`: (H1) with constant `β_j`, so `α = 0`, and

```
‖[Q, U]‖² ≤ 6 Σ_j ε_j ≤ 6 · w · ε,   ε = sup_{c,x} |tgt(c,x)| / N.
```

This covers every QROM event: Struct (`2^-128`, exemption by classical `Ex`), Enc (`2^-128`, `cSel` classical), SPHINCS Cov on the regrouped register (`X = Y × Y`, target the static `S★` cover, fraction = price, averaged later exactly as in the sequential `epsBarQ`). Programming and read ports are classical calls and keep their sequential costs.

### 2.6 Corollary D (the QRPM sponge events)

`TargetBad π out tgt = {¬Good} ∪ {∃ t y, tgt t = some y ∧ Reaches π D out t y}` on the triple `(h, k, k')` (`Sponge/Target.lean`). Two structural facts from `Sponge/Database.lean`: tails, intermediate pairs and hence `Good` do not depend on `D.h` ("`h` plays no part in tails or intermediate pairs"), and `Reaches` reads `D.h` only at the tail's end. Split a round (in the simulated program, a sub-round, §4.5) as `U = U_h U_kk'` (commuting: different databases). Then

```
‖[Q, U]‖ ≤ ‖[Q, U_h]‖ + ‖[Q, U_kk']‖ ≤ √(6 Σ_{j ∈ h cells} ε_h) + Σ_{i ∈ k,k' cells} √(6 ε_cap).
```

The first term: in a block of `U_h` the `k`, `k'` cells belong to the rest `R`, so the tails are fixed; if `R` is not good, `D₀ ∈ S` and the block is trivial; otherwise each capacity `z_j` has at most one head-tail, `S_block = ⋃_j {out(ξ_j + r_j) ∈ targets of that tail}`, a union of one-cell targets with constant `β_j`, and Corollary C applies with `ε_h = F/|X| = 2^960/2^1088 = 2^-128` (the `h` entry of `preimageRateBound`, `freshBound_preimageBad`). The second term is the existing sequential per-port certificate (`posSemidef_spongeCompressed_certificate`, Leibniz over the `k`, `k'` cells), with `ε_cap` the `k`, `k'` entries of `preimageRateBound (T) 18 F`, `≤ 18 (T+1)³ / 2^512`. No influence lemma is needed. (Lemma B covers mixed rounds directly with capacity-scale `α ≤ L·G/2^512`, `L` the tail length; it is not on the plan's critical path, but it is proved and checked numerically as the general tool.)

### 2.7 The round-graded event bound

For a program whose rounds have widths `w_r` (adaptive, per path) and classical ports with costs as in `eventWeight_spongeHardwiredRuntime_le`:

```
√ eventWeight ≤ Σ_r √(6 ε · w_r) + residual + √(classical costs)
             ≤ √(6 ε · d · q) + residual + √(classical costs).
```

The first line is VCVio's `rpow_inv_two_eventWeight_le_commutators` on `R.par` (the sum over rounds of the commutator amplitudes at the actual inputs) with the per-round certificate `(6 ε w) • 1 - Cᴴ C ⪰ 0` of Corollaries C, D on grades `≤ n` (block reduction as `posSemidef_port_certificate`). The second line is Cauchy-Schwarz over rounds on the weights: `Σ_j √(6 ε μ_j) ≤ √(6 ε · d · Σ_j μ_j)`, `μ_j` the width-weighted trace at the `j`-th round (at most `d` rounds on every path), and `Σ_j μ_j ≤ q` (width-weighted `totalWeight_clsTrace_le`). The residual (QRPM only): `Σ (k, k' cells) √(6 ε_cap) ≤ 4q · √(108 T³) / 2^256` (four `k`, `k'` calls per permutation call), `≤ 2^-182.7 q^{2.5}·2^-64` for `q ≥ 2^64`, below `2^-9 b√q` for `q ≤ 2^96`.

### 2.8 What is not claimed

General upward-closed events do not get the `√w` gain: a collision event among the round's own cells is not a union of one-cell sets, and (H3) fails with `α = 1`. CFHL's collision bound is `O(k² q³/M)`, worse than `k q³`. Our chain never needs it in the parallel form: the QRPM `¬Good` part lives on `k`, `k'` cells and is charged sequentially within the round (Corollary D) at capacity scale.

## 3. The hidden-value hybrid per round (slice D5)

Runtime 1 (hidden honest values hardwired) and runtime 2 (not) agree on every query basis state whose queried cells are all non-hidden. For a round `U¹ = Π_i U¹_i`, `U² = Π_i U²_i`: `(U¹ - U²)(1 - Π_any) = 0` with `Π_any` the projector onto query tuples with some `x_i` hidden (diagonal in the query registers and the classical label, so it commutes with both). Hence `‖(U¹ - U²) x‖ ≤ 2 ‖Π_any x‖` and, since `Π_any ≤ Σ_i Π_i` as commuting diagonal projectors, `‖(U¹ - U²) x‖² ≤ 4 Σ_i ‖Π_i x‖² = 4 · M_r`, `M_r` the round's hidden mass (Zalka's and BBBV's union argument; numerics §7, max ratio `0.54`). This is `krausWeight_le_hidden` for the round port. The graded hybrid `rpow_inv_two_outcomeLawWith_le_graded` applies verbatim to `R1.par` against `R2.par` (they are Kraus runtimes with classical labels moved along the same maps), giving `√P₁ ≤ √P₂ + Σ_r √(4 M_r) + √(classical masses)`; Cauchy-Schwarz over `≤ d` rounds and the per-component view bound (`sum_queryWeight_view_le_on`, hidden mass `≤ κ` per call on average, `w_r κ` per round) give

```
Σ_r √(4 E M_r) ≤ √(4 · d · q · κ).
```

QROM: `κ = 2^-128` (+ `2^-256`), hybrid term `2√(q d)·2^-64`. QRPM XMSS: `κ = kappaS = 2^-128 + 2^-189` over `6d` sub-rounds and `6q` sponge calls, `√(4·6d·6q·κ) = 12.0√(qd)·2^-64`; SPHINCS QRPM: `kappaSph ≤ 6.25·2^-128`, `30√(qd)·2^-64`. The classical read masses (`readCap`, `√(clsCapQ·κ)`, verification) are unchanged.

## 4. Which parts of the chain benefit

| Part | Sequential | Parallel | Why |
|---|---|---|---|
| Event bound, adversary calls | `Σ_{calls} √(6ε) = q√(6ε)` | `Σ_r √(6 w_r ε) ≤ √(6ε q d)` | Corollaries C, D |
| Hidden-value hybrid | `√(4 q · qκ)` | `√(4 d · qκ)` | §3 union bound |
| Classical read costs (Enc, recorded trial mass, re-grinds, `ReadCost`, `CostJoint`, Persistence) | linear in `q` under the root | unchanged | they count adversary entries: potentials move by `≤ 1` per call (`posSemidef_diagonalPotential_drop`), `≤ w` per round; they are evaluated on the serialized program, where nothing changes |
| Verification reads | `(√6 + 2) v 2^-64 + √(v 2^-128)` | unchanged | classical, after the adversary; `< 2^-54` |
| QRPM simulation (6 calls per permutation call) | `T = 6q` sequential calls | `6d` sub-rounds of total width `6q`; only `2q` are `h` calls | §4.5 |

### 4.1 Event

Every QROM event is a union of one-cell targets (Corollary C), so the full gain applies. In the QRPM only `h` cells carry the `2^-128` fraction (Corollary D); the `k`, `k'` cells are charged sequentially at capacity scale.

### 4.2 Hybrid

Full gain, both models.

### 4.3 Read costs and verification

No gain, no loss. These terms are expected counts (an adversary entry lands on one of `2^32` later-revealed trial cells with probability `2^32/2^128`, an Enc collision needs a recorded codeword, ...). Depth cannot help an adversary place entries, and no amplification is possible since the trial cells are hidden until revealed; the bound is linear in `q` and that is the right order. They are the `b√q` and `e·q` terms.

### 4.4 The `h`-only accounting (QRPM)

Per permutation call the simulation makes two `h` calls (`ω_h` and its inverse) and four `k`, `k'` calls. With `h_s` the number of `h` cells in sub-round `s`, `Σ_s √(6 · 2^-128 · h_s) ≤ √(6 · 2^-128 · 6d · 2q) = √72 · √(qd) · 2^-64 = 8.49√(qd)·2^-64`. The pinned sequential theorem charges all `6q` calls at `advEps = 2^-128` (`6√6 = 14.70`); the same refinement would lower it to `2√6 = 4.90` (not planned for the pinned files). SPHINCS QRPM: `h` cells carry `freshK + covPS ≤ (1.04 + 2^16·1.4726)·2^-128` (the Half event's price), so `√(72 · 96510) = 2636`, against `15 + 4566 = 4581` sequentially.

### 4.5 The sponge simulation in rounds

`simCall` (`Sponge/Simulate.lean`) runs a forward call as `k, k', h` (evaluate `φ`) then `h, k', k` (evaluate `φ⁻¹` to clean the copy), an inverse call in the opposite order; the six calls are sequentially dependent. A round of `w` permutation calls becomes the lockstep schedule: sub-round `s ∈ {1..6}` performs the `s`-th sponge call of every slot (mixed ports are fine: Corollary D splits by database, and Lemma B's blocks are per cell). Equality with the serialized simulation (`simulate` applied slot by slot) holds because for fixed `(h, k, k')` every simulated call is a basis map on its own registers (`runsAs_simCall`), so the two orders give the same unitary, and the compressed runtime equals the average of the fixed-function runtimes (Runtime exactness) for every program. So the simulated program has `6d` rounds and total width `6q`; the event coefficient `√(6ε·6d·6q) = 6√6√(qd)` (all cells charged) or `8.49√(qd)` (`h` only), the hybrid `√(4·6d·6q·κ)`.

## 5. The depth-aware bounds with constants

The bounds keep every term of the sequential `xmssQromBound` etc. and replace two: `advTerm` by `advTermD q d = √(6 ε · min d q · q)` (QRPM: `√(6·2^-128·6·min d q·2q) + residual`) and the hybrid's `√(4 q · qκ)` by `√(4 · min d q · qκ)`.

### 5.1 XMSS QROM

`xmssQromDepthBound q d = (√eventTermQD + hybTermQD)²`, `eventTermQD = (advTermQD + verTermQ + √(clsBoundQ q + verLinQ))² + readErrQ`, `advTermQD = √(6·2^-128·q·d')` (`≤ 2.45√(qd')·2^-64`), `hybTermQD = √(4 d' q κ) + √(v κ)` (`≤ 2√(qd')·2^-64 + 20·2^-64`). The classical part from the Lean definitions (`Costs/Bound.lean`): `aR = 2^-127(2^22(q + 4(q+K)τ + (q+K)K 2^-250) + 2^-128 S) + 2^-255 K` with `τ = q 2^-96 + K 2^-1000`, `K ≤ 2^65 + 2^41`; so `aR ≤ q(2^-105 + 2^-134) + q²·2^-199 + const` and `pR = q 2^-96 + R 2^-128 + …`. The `q²·2^-199` term (Enc weight times recorded mass) was absorbed for `q ≤ 2^64`; for `q ≤ 2^100` it stays: `√aR + √pR ≤ (2^-52.5 + 2^-48)√q + 2^-99.5 q + const`, i.e. `b = 0.523·2^17` (unchanged), `e = 2^-35.5`, `c = 0.709·2^33` (unchanged; the `(q+K)K` term is `≤ 2^-190`). No capacity terms in the QROM, so `q ≤ 2^100` needs nothing else.

### 5.2 SPHINCS QROM

`aRS = 2^-127(2^15(q + 4(q+K)(q 2^-128 + K 2^-200) + (q+K)K 2^-510) + 2^-128 K) + 2^-511 K`: the `q²` term is `2^-238 q²`, so `e = 2^-55`; `b = 257.3`, `c = 1.818·2^32` unchanged; `a = √(6·2.4726) + 2 = 5.852`. The averaging over the stream (`uavg_epsQ_le`, `epsBarQ`) is linear in the squared event term and goes through unchanged: `uavg(6 q d ε(S★)) = 6 q d epsBarQ`.

### 5.3 XMSS QRPM

From `Security.lean`: `clsBound = (√(encEC + 2 encBeta·flipMassCap + 2 encGamma(progBound + recJCap)) + √flipMassCap)² + progBound` with `encBeta = 2^-106·3(nW + nD q)`, `nD q = 6q + clsCap`, `flipMassCap ≈ 6q·2^-94`: the product is `≈ 216 q² 2^-200 = q² 2^-192.2`, so `e = 2^-32.1` (plus `2 encGamma·recJCap ≈ q² 2^-201` if `recCap` grows linearly beyond `2^64` [INFERENCE]). Capacity terms grow polynomially: `kapS q·6q` (`∝ q^{3.5}` under the root) and the `k`, `k'` residual (`∝ q^{2.5}`); a numerical model of the definitions (§7) shows both below `2^-8 b√q` up to `q = 2^96`, absorbed by `b = 22.2·2^14` (pinned `21·2^14`). `a = 8.49 + 12.01 = 20.5`; `c = 75·2^30` unchanged.

### 5.4 SPHINCS QRPM

`a = 2636 + 30 = 2666`; `flipCapS ≈ 6q 2^-126` makes the Enc product `≈ q² 2^-224`, `e ≈ 2^-48`; `b = 2^11`, `c = 2^36` from the pinned form, claimed for `q ≤ 2^84` [INFERENCE: SPHINCS's Enc constants differ from XMSS's (`2^15` against `2^22` factor in the QROM analogue); the slice re-derives `b`, `e` and may extend the range].

### 5.5 Values

`Pr ≤ 1/2` along `q·d = const` (large `q`): XMSS QROM `q d ≥ 2^122.7`, SPHINCS QROM `2^121.9`, XMSS QRPM `2^118.3`, SPHINCS QRPM `2^104.2`; ideal parallel Grover `2^125`. Example, XMSS QROM at `q = 2^90`, `d = 2^30`: amplitude `(2^62.15 + 2^54.5 + 2^61.07 + 2^32.5)/2^64`, `Pr ≤ 2^-2.57`; the sequential bound exceeds `1` already at `q = 2^62` (`2^0.31`).

## 6. NIST category 1 under MAXDEPTH

NIST (Call for Proposals 2016, §4.A.5, https://csrc.nist.gov/csrc/media/projects/post-quantum-cryptography/documents/call-for-proposals-final-dec-2016.pdf): category 1 = at least as hard as AES-128 key search, `2^170/MAXDEPTH` quantum gates (from Grassl et al. 2016), `MAXDEPTH ∈ {2^40, 2^64, 2^96}`, at most `2^64` signing queries. The 2022 call for additional digital signature schemes (§4.B.3, as read in [gatecost-design.md](gatecost-design.md)) restates it with `2^157/MAXDEPTH` (after Jaques-Naehrig-Roetteler-Virdia, EUROCRYPT 2020, https://eprint.iacr.org/2019/1146: AES-128 oracle 434,259 gates at depth 2,086, and `(π/4·2^64)²·g·d = 2^157.06`). The formula presumes Grover must be parallelized, i.e. `MAXDEPTH` below Grover's sequential depth (`2^74.7` with JNRV's oracle); at `2^96` AES-128 costs its unconstrained `G ≈ 2^82.4` and the formula's `2^74` / `2^61` understates it, so the `2^96` column compares with `2^82.4`.

Keccak-f[1600] query costs (as read in [gatecost-design.md](gatecost-design.md) §1; not re-read here): Amy, Di Matteo, Gheorghiu, Mosca, Parent, Schanck, SAC 2016 (https://arxiv.org/abs/1603.09383, Table 2): in place, 34,974,805 Clifford+T gates, depth 11,040 per Keccak-f; Song, Jang, Seo, Appl. Sci. 13(6):3558, 2023 (https://www.mdpi.com/2076-3417/13/6/3558): low depth, 1,282,646 gates (38,400 Toffoli at 16 gates), depth 2,020. A clean query (compute, copy out, uncompute, like JNRV's AES oracle): `G_K = 2^26.06`, `D_K = 2^14.43` (Amy) and `G_K = 2^21.29`, `D_K = 2^11.98` (SJS). The translation (GateCostDesign's layer): `q ≤ G/G_K`, `d ≤ MD/D_K`. One QROM query is one Keccak-f for single-block inputs (conservative for the multi-block leaf and FORS-root inputs); one QRPM query is one Keccak-f or its inverse.

Method: the smallest `G` with `bound(q = G/G_K, d = min(q, MD/D_K)) ≥ 1/2`, compared with `K/MD`. Results (log2 margins, positive = harder than AES; full table in §0):

| MD | d ≤ (SJS / Amy) | XMSS QROM | SPHINCS QROM | XMSS QRPM | SPHINCS QRPM |
|---|---|---|---|---|---|
| 2^40 | 2^28.0 / 2^25.6 | q = 2^92.7: -3.0 / +2.8 | 2^93.9: -1.8 / +5.4 | 2^88.1: -7.6 / -1.9 | 2^76.2: -19.5 / -12.3 |
| 2^64 | 2^52.0 / 2^49.6 | 2^70.7: -1.0 / +6.2 | 2^69.9: -1.8 / +5.4 | 2^66.3: -5.4 / +1.8 | 2^52.2: -19.5 / -12.3 |
| 2^96 | unconstrained | G = 2^82.6 / 2^87.4 vs 2^82.4 | 2^82.2 / 2^87.0 | 2^80.4 / 2^85.2 | 2^73.4 / 2^78.2 |

(Margins against `2^157/MD`; subtract 13 for `2^170/MD`.) Breakdown at the XMSS QROM SJS MD = 2^40 point: `a√(qd) = 2^62.5`, `b√q = 2^62.4`, `e q = 2^57.2`, `c = 2^32.5`: the classical recorded-trial term is half of the amplitude; with `b = 0` the margin would be `-1.2` instead of `-3.0`. With the sequential pinned theorems the MD = 2^40 margin is `-34.4` (they ignore depth); the parallel layer is what makes the comparison meaningful at small MAXDEPTH.

Reading: the QROM theorems meet NIST's 2022 category 1 threshold with the in-place Keccak circuit at every MAXDEPTH and fall 1-3 bits short with the low-depth circuit, the gap being the compressed-oracle constant (`4.45² = 19.8` against Grover's `4`) and the classical `b√q` term; an ideal Grover attack on one 128-bit Keccak target clears `2^157/MD` by only 1.3 bits (SJS), so no 128-bit-digest scheme can do much better under this cost model. The QRPM rows lose the simulation factor; SPHINCS QRPM additionally the Half-event price `2^16`. All rows miss the 2016 figure `2^170/MD`, as does ideal Grover on a 128-bit Keccak target (by 11.7 bits).

## 7. Numerical checks

Script `parlemma.py` (numpy 2.5.5, exact dense linear algebra; deleted afterwards). Commands: `python parlemma.py cell full` (156 s), in parallel `python parlemma.py scaling|sub|hybrid|collision`, and the long parts split per `N` with unbuffered output: `NS=<N> python -u parlemma2.py targets` (N ∈ {2,3,4,5,7,8,11,16}) and `NS=<N> python -u parlemma3.py influence` (`parlemma3` samples 40 character tuples when there are more). Worst case over states = operator norm (largest singular value), maximized over characters and target sets.

* (0) One cell: unitarity, `V_0 = 1`, CFHL Figure 1 magnitudes for `N ∈ {2,3,4,5,8,16,32}` and all `ψ`; `max_β ‖[Π_β, V_{χ_1}]‖² / (|β|/N)` = `1.50, 2.67, 3.75, 3.97, 4.88, 5.44, 5.72` for `N = 2, 3, 4, 5, 8, 16, 32` (`β` over all subsets for `N ≤ 8`, structured and random ones above): Lemma A's `6` holds for every character and is approached as `N` grows (worst ratio to `6` over all characters: `0.953`, at `N = 32`).
* (A) Full register from scratch (query registers in the computational basis, XOR oracle extended by the identity on `⊥` cells, `cO^k = Comp O^k Comp`), `(N, |X|, k) ∈ {(2,2,2), (3,2,2), (2,3,2), (2,2,3), (3,3,2), (4,2,2)}`, random cell targets: `‖[Q, cO^k]‖` equals the block maximum of §2.1 to `1e-9` in all 18 instances, and is at most the parallel bound `6 Σ ε` (worst ratio `0.278`).
* (B) Cell-target events on blocks (Corollary C), `N ∈ {2,3,4,5,7,8,11,16}`, `k ≤ 5` with `(N+1)^k ≤ 2500` (completed: all `(N,k)` with `N ≤ 4`, `N = 5, 7, 8` up to `k = 3`, `N = 11, 16` up to `k = 2`), six target families per `(N,k)` (one target `{0}`, the sharp `{1}` with `ψ = χ_{N/2}`, random sets up to `N/2`), up to 64 character tuples each (all when fewer): every ratio `‖[Q,U]‖² / (6 Σ_j ε_j)` is at most `0.906` (worst at `N = 16`, `k = 1`; `k = 2`: `0.752` at `N = 16`). Against the sequential bound `(Σ_j √(6 ε_j))²` the ratio falls like `1/k` (e.g. `N = 8`: `0.81, 0.28, 0.14` for `k = 1, 2, 3`), which is the factor the parallel lemma removes.
* Scaling (one target `{1}` per cell, `ψ = χ_{N/2}`), `‖[Q,U]‖²/ε`: N=16: `5.44, 9.03, 11.40` for `k = 1, 2, 3`; N=32: `5.72, 10.42` for `k = 1, 2`. Linear in `k` and approaching `6k` as `N` grows, so the parallel lemma is tight up to `O(1/N)`, while the sequential bound `6k²` is off by the factor `k`.
* (C) Lemma B with influence, random path-type events (`β_j = base_j ∪ ⋃_{i: r_i ∈ λ_ij} extra_ij`, upward closure and `D₀ ∉ S` asserted on every instance), 40 random events per `(N,k)`: `N ∈ {3,4,5}`, `k ∈ {2,3}`, all characters; `N = 7`, `k ∈ {2,3}` (40 sampled character tuples at `k = 3`); `N = 8`, `k = 2`, all characters: worst ratio `‖[Q,U]‖² / Σ_j (√(6 ε_j) + κ_j)²` = `0.158, 0.208, 0.221, 0.257, 0.283` for `N = 3, 4, 5, 7, 8`. Sub-lemma `‖[G_j, V^{(i)}]‖² ≤ 12 α`: worst ratio `0.453` (`N ∈ {3,4,5,8,16}`, 60 random instances each, all characters). Not completed (stopped, machine shared): `N = 8, k = 3` influence, `N = 5, k = 4` and `N = 11, k = 3` cell targets.
* (D) Round hybrid `‖(U¹ - U²)ψ‖² ≤ 4 Σ_i m_i` (standard oracles for `H`, `H'` differing on a hidden set; random states): worst ratio `0.540`.
* (E) Collision event among the round's cells (not covered): the norm saturates at `1` for small `N` (e.g. `N = 8`, `k = 3`: `1.0` against `6kε = 4.5`); uninformative at these sizes, reported to document that §2.8's exclusion is a proof limitation, not a measured violation.
* Closed forms and NIST table: local Python (`math` only), the formulas of §5 and §6; QRPM capacity terms modelled from `EncPorts.lean` (`capKJ`, `capKJ'`, `epsLev`, `kapS`, `kapR6`), `EncRefined.lean` (`encE0`, `encBeta`, `encGamma`), `Security.lean` (`clsBound`, `flipMassCap`): `√clsBound·2^64` = `2^50.32` at `q = 2^64` (pinned closed form `2^50.4`, consistent), `2^63.34` at `2^90`, `2^66.54` at `2^96`, `2^69.11` at `2^100`; the `kapS·6q` part reaches `2^58.5` at `2^96` and `2^65.5` at `2^100` (hence the `q ≤ 2^96` range).

## 8. Slice table

Line counts are estimates. Every sequential cost lemma is reused unchanged on the serialized adversary `(A pk).subst toSeq` with `q` = total width; only the event bound and the hybrid are redone on the round runtime.

| Slice | File(s) | Statements | Depends on | Lines |
|---|---|---|---|---|
| D1 | `Quantum/Par/Spec.lean` | `ParPort`, `parSpec`, `widthCharge`, `roundCharge`, `parToSeq`, `QuantumRuntime.par`, `run_subst_parToSeq`, `isChargeBound_subst_parToSeq`, `totalWeight_subst_parToSeq` | VCVio `QuantumRuntime`, PolyFun substitutions | 700 |
| D2 | `Quantum/Par/Subst.lean` | commutation `(x.subst parToSeq).subst σ = (x.subst σ.parLift).subst parToSeq` for substitutions passing a quantum port through as one call; lockstep commutation for basis-map programs on disjoint registers (`RunsAs`) | D1, `Sponge/Simulate` (`RunsAs`) | 600 |
| D3 | `Quantum/Sponge/Oracle/Parallel.lean` | `parCell` (product of cell oracles, merged characters), Lemma 0, Lemma A (from VCVio's six-constant bound), Lemma B (`LocalCover` structure: `β`, `ε`, `λ`, `α`; `commutator_parCell_sq_le`), Corollary C (`cellTargets_parCommutator_sq_le`), Corollary D split (`U_h`, `U_kk'`), block reduction to the hardwired register (`posSemidef_parPort_certificate`, as `posSemidef_port_certificate`) | `Sponge/Oracle/Event`, VCVio `CommutatorBound`, `Instability` | 1100 |
| D4 | `Quantum/Sponge/Oracle/Hardwired/EventPar.lean` | `eventWeight_spongeHardwiredRuntime_par_le`: `(Σ_r √(6 ε w_r) + residual + √classical)²`, grades `n + K + w`, Cauchy-Schwarz over rounds (`≤ (√(6 ε d q) + …)²`) | D1, D3, `Hardwired/Event`, `Potential` | 700 |
| D5 | `Quantum/Xmss/Hybrid/GradedPar.lean` | `krausWeight_par_le_hidden` (union bound), graded hybrid on `R1.par`/`R2.par`, `uavg_win_runtime1R_par_le_graded_total` (`√(4 d q κ)`), masked variant for the QRPM | D1, `Hybrid/{Graded, GradedMasked, Kraus}` | 600 |
| D6 | `Quantum/Qrom/SufCma/GamePar.lean` | `AdvPortPar`, `advSpecPar`, `toSeq`, `winProbPar`, `QuantumStronglyUnforgeablePar`, `run_toSeq_eq_parOracle` (fidelity per function) | Qrom/SufCma/Game, D1 | 500 |
| D7 | `Quantum/SufCma/GamePar.lean` | QRPM analogue with `permPar w dir` | SufCma/Game, D1 | 500 |
| XD | `Quantum/Qrom/Xmss/Depth.lean`, `DepthBoundValue.lean` | bridge `prefixQ (toSeq A) θ = (prefixQPar A θ).subst parToSeq`; `ewPrefixQD_le` (D4 with Corollary C at `CellTargetBad`); `uavg_p1QD_le` (D5); `xmssQromDepthBound`, `leanXmss_qrom_depth_security`, `xmssQromDepthBound_le` (`q ≤ 2^100`, the `aR` re-derivation with the `q²` term), consistency at `d = q`, corollaries | D2, D4, D5, D6, all Qrom/Xmss | 1800 |
| SD | `Quantum/Qrom/Sphincs/Depth.lean`, `DepthBoundValue.lean` | as XD; the regrouped register (F8) is per call, so a round of `H` calls is a round of `F` calls; averaged `epsBarQ` over `S★` | D2, D4, D5, D6, Qrom/Sphincs | 1800 |
| XPD | `Quantum/Xmss/Assembly/Depth/{Sim,Event,Hybrid,Security,BoundValue}.lean` | `simulatePar` (lockstep, 6 sub-rounds) and `run_simulatePar_eq` via fixed functions; Corollary D on `xmssBad` (TargetBad: `h` cells one-cell, `k`, `k'` sequential, `Good` independent of `h`); `qrpmDepthBound`, `leanXmss_qrpm_depth_security`, closed form `q ≤ 2^96` (re-derive `advEps`, `kapS`, `kapR6`, `epsQ`, `recCap`, `potCap` caps for large `q`) | D2-D5, D7, Xmss/Assembly | 3500 |
| SPD | `Quantum/Sphincs/Assembly/Depth/*.lean` | as XPD with the Cov Half event on `h` cells (`freshK + covPS`), SPHINCS caps, range `q ≤ 2^84` or better | XPD's generic parts, Sphincs/Assembly | 2800 |
| ND | (GateCostDesign's `Quantum/Cost/*`) | NIST corollaries from the four depth theorems | GateCost slices | owned there |

Order: wave 1 D1, D3 (independent math), D6, D7; wave 2 D2, D4, D5; wave 3 XD, SD (QROM first: no capacity terms, Corollary C only); wave 4 XPD, SPD.

## 9. Risks

* Bridge lemmas (D2, XD, SD): the template games are built by several substitutions and `realizeT`; each must pass the hash port through as one call for the commutation `subst parToSeq` to hold. If a stage rewrites hash calls (e.g. `liftH`, record ports), state its commutation separately. Kernel traps of [qrpm-plan.md](qrpm-plan.md) apply (write realized programs inline, `attribute [local irreducible]` on schemes).
* Round registers `QReg.of (Fin w → …)` for unbounded `w`: `Fintype` of the pi type at the concrete `HashDomain` (named instances, never evaluate cards). Width is a port index, so every `w` is a different port; charges and bounds are uniform in `w`.
* Lemma B Step 4's block-norm inequality (`‖[X_{ab}]‖ ≤ ‖[‖X_{ab}‖]‖`) and the Frobenius step are not in Mathlib in this form [INFERENCE: about 200 lines]. Not on the critical path (Corollaries C, D need only Lemma A, Lemma 0 and Step 1).
* QRPM (XPD, SPD): the claim that tails, `IP` and `Good` ignore `D.h` is stated in `Database.lean`'s docstring; Corollary D's one-tail-per-capacity step must be read off `Good`'s first clause and `IsHeadTail`. The QRPM closed forms' `b`, `e` and ranges are from a numerical model of the definitions (`recCap` growth beyond `2^64` inferred); the slices must re-derive the caps. Fallback if a cap blows up: state the QRPM depth theorems for `q ≤ 2^90` (enough for NIST at MD = 2^40: `q_half ≤ 2^89.1`).
* Lockstep simulation (XPD): equality with the serialized simulation rests on per-function basis maps on disjoint registers plus Runtime exactness for arbitrary programs; if exactness is stated only for programs of a special shape, prove the lockstep equality in the fixed-function runtime first and transport.
* Interpretation: the gate translation assumes every Keccak-f evaluation costs `G_K` gates and `D_K` depth (no theorem can lower-bound circuit size); the margins move bit for bit with `log2(G_K D_K)` (7.2 bits between the two circuits). Owned by GateCostDesign; the depth theorems themselves are statements about oracle calls and rounds only.
* The `b√q` term dominates near the NIST point at MD = 2^40 (half the XMSS QROM amplitude). Reducing it (survival-weighted or reveal-time accounting of the recorded trial mass) is a separate cost-layer project, not part of this plan.
