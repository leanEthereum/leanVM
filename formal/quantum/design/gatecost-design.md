# Gate and depth costs for the leanXMSS and leanSPHINCS quantum theorems: design

Scope: turn the four pinned query-count theorems (`Quantum.Xmss.Assembly.leanXmss_qrpm_security`, `Quantum.Sphincs.Assembly.leanSphincs_qrpm_security`, `Quantum.Qrom.Xmss.leanXmss_qrom_security`, `Quantum.Qrom.Sphincs.leanSphincs_qrom_security`) and the parallel-query theorems of [depth-design.md](depth-design.md) into statements about quantum gate count `G` and circuit depth `MD`, and state NIST's category-1 comparison (AES-128 key search at `K/MAXDEPTH` quantum gates) as an inequality. Design only: no Lean was edited or built. Numbers were computed in Python (scripts reproduced in §6), not proved. [INFERENCE] marks claims not checked against sources or Lean.

## 0. Result

Formal layer (all new math is elementary): a gate-set adversary is a VCVio program over a named signature `L` with interpretation `I` (`Quantum.LocalSig`, `Quantum.LocalSig.Interp`); its local operations are charged `gates o`, each oracle call `G_K` gates (`G_K · w` for a parallel round of width `w`) and each oracle round depth `D_K`. If every path costs at most `G` gates then every path makes at most `⌊G / G_K⌋` oracle calls; if every path has depth charge at most `MD` then it has at most `⌊MD / D_K⌋` rounds. Interpreting the gates (`interpret I`) gives an adversary of the existing games with the same calls, so each pinned theorem yields `winProb ≤ bound ⌊G / G_K⌋` and each parallel theorem yields `winProbPar ≤ bound ⌊G / G_K⌋ ⌊MD / D_K⌋`, for every gate set, every gate cost function and every `G_K, D_K > 0`.

NIST comparison (the inequality, new and proved in §3.3): with `q ≤ G/G_K`, `d ≤ MD/D_K` and DepthDesign's final parallel bound `((a√(q·d') + e·q + b√q + c)/2^64)²`, `d' = min(d, q)` ([depth-design.md](depth-design.md) §0), `Pr[forge] ≤ (μ · √(G·MD/K) + e·G/(G_K·2^64) + c·2^-64)²` with `μ(MD) = a·√(K/(G_K·D_K·2^128)) + b·√(K/(G_K·2^128·MD))`. Here `G·MD/K` is the success probability of AES-128 key search with `G` gates in depth `MD` (inner-parallel Grover with fewer machines than needed; `K = 2^157` in NIST's 2022 call, `2^170` in the 2016 call). Category 1 in NIST's gate metric holds up to the factor `μ²` (the `e` term is at least 5 bits below the main term at every point used here); the loss in bits is about `2·log2 μ`. Final constants `(a, e, b, c, q range)`: XMSS QROM `(4.45, 2^-35.5, 0.523·2^17, 0.709·2^33, q ≤ 2^100)`, SPHINCS QROM `(5.86, 2^-55, 257.3, 1.818·2^32, 2^100)`, XMSS QRPM `(20.5, 2^-32.1, 22.2·2^14, 75·2^30, 2^96)`, SPHINCS QRPM `(2666, 2^-48, 2^11, 2^36, 2^84)`; every NIST point below has `q` inside its range (largest: SPHINCS QROM Amy x2 `2^96.3`, SPHINCS QRPM `2^78.7`).

Literature instance (documented, not a theorem; §1): Keccak-f[1600] costs 34,974,805 Clifford+T gates (2^25.06) at depth 11,040 in place (Amy et al. 2016), or 1,282,646 gates (2^20.29, 38,400 Toffoli at 16 gates) at depth 2,020 out of place (Song-Jang-Seo 2023). A clean oracle query (compute, copy out, uncompute) costs twice that, which is how JNRV count the AES-128 oracle (434,259 gates, 2^18.73, depth 2,086). Like-for-like (low-depth Keccak query `G_K = 2^21.29`, `D_K = 2^11.98` against JNRV AES, `K = 2^157`):

| theorem | `μ` at MD = 2^40 / 2^64 | `G·MD` for Pr = 1/2 at MD = 2^40 / 2^64 (margin vs 2^157) | same, in-place Amy x2 query | sequential: `G` for Pr = 1/2 |
|---|---|---|---|---|
| XMSS QROM | 1.96 / 1.01 | 2^154.0 / 2^156.0 (-3.0 / -1.0) | 2^159.8 / 2^163.2 (+2.8 / +6.2) | 2^82.6 |
| SPHINCS QROM | 1.34 / 1.33 | 2^155.2 / 2^155.2 (-1.8) | 2^162.4 (+5.4) | 2^82.2 |
| XMSS QRPM | 9.68 / 4.66 | 2^149.4 / 2^151.6 (-7.6 / -5.4) | 2^155.1 / 2^158.8 (-1.9 / +1.8) | 2^80.0 |
| SPHINCS QRPM | 606 | 2^137.5 (-19.5) | 2^144.7 (-12.3) | 2^72.6 |
| ideal 128-bit Grover (`a = 2`, rest 0) | 0.455 | 2^158.3 (+1.3) | 2^165.5 | |

With Amy et al.'s in-place circuit (`G_K = 2^26.06`, `D_K = 2^14.43` per clean query) both QROM rows clear `2^157/MD` at every MAXDEPTH (XMSS QROM `G·MD ≥ 2^159.8`, SPHINCS QROM `2^162.4`) and XMSS QRPM is 1.9 bits short at MD = 2^40 and 1.8 bits ahead from 2^64. With the low-depth circuit the QROM rows are 1 to 3 bits short. At MD = 2^96 the parallel bound caps `d' = min(d, q)` and every row clears NIST's formula (by 11 to 26 bits; 8 at the floor instance), but there NIST's footnote 5 applies (AES needs no parallelism; compare with the sequential column instead). Against the 2016 benchmark `2^170/MD` every row falls short for MD ≤ 2^64 (XMSS QROM by 6.8 to 17.5 bits across the circuit instances); so does an ideal Grover search for one 128-bit Keccak target (by 11.7 bits with the low-depth query), so this gap is a property of 128-bit hash targets under the 2016 estimate, not of the proofs. AES-128 sequential Grover (JNRV oracle) costs `G = 2^82.4`; the sequential theorems give `G ≥ 2^82.6` (XMSS QROM) and `2^82.2` (SPHINCS QROM) for success 1/2 at the low-depth Keccak cost, i.e. parity in the regime `MD ≥ 2^74.7` where AES needs no parallelism.

What the pinned theorems give today, without the depth layer: `Pr ≤ closed(G/G_K)`, which beats NIST's `K/MD` threshold only for `MD ≥ K/G_half`: `MD ≥ 2^74.4` (XMSS QROM, `K = 2^157`, low-depth query). For smaller MAXDEPTH the depth-aware theorems of [depth-design.md](depth-design.md) are needed; §3 states both.

## 1. Literature: quantum circuit costs

NIST's thresholds. Call for Proposals (Dec 2016), §4.A.5, https://csrc.nist.gov/csrc/media/projects/post-quantum-cryptography/documents/call-for-proposals-final-dec-2016.pdf: categories 1, 3, 5 by AES-128/192/256 key search, 2 and 4 by SHA3-256/384 collision; "AES 128: 2^170/MAXDEPTH quantum gates or 2^143 classical gates", SHA3-256 2^146 classical gates; MAXDEPTH from 2^40 (gates serially performed in a year by envisioned architectures) through 2^64 to at most 2^96; signatures: at most 2^64 chosen messages (§4.A.4); multi-key resistance desirable (§4.A.6). The 2016 figures derive from Grassl, Langenberg, Roetteler, Steinwandt, "Applying Grover's algorithm to AES: quantum resource estimates", PQCrypto 2016 (AES-128 with r = 3 pairs: 1.55·2^86 Clifford, 1.19·2^86 T, T-depth 1.06·2^80, full depth 1.16·2^81, 2,953 qubits, G-cost 1.37·2^87, as reproduced in JNRV Table 10). Call for Additional Digital Signature Schemes (Sept 2022), §4.B.3 and footnote 4, https://csrc.nist.gov/csrc/media/Projects/pqc-dig-sig/documents/call-for-proposals-dig-sig-sept-2022.pdf: "AES-128: 2^157/MAXDEPTH quantum gates or 2^143 classical gates" from Jaques-Naehrig-Roetteler-Virdia; footnote 5: the estimate may understate AES's quantum security for very large MAXDEPTH (no parallelism is needed there).

AES-128 (Jaques, Naehrig, Roetteler, Virdia, "Implementing Grover oracles for quantum key search on AES and LowMC", EUROCRYPT 2020, https://eprint.iacr.org/2019/1146; numbers read from arXiv:1910.01700v1, Tables 9, 12, 13). Grover oracle, Maximov MixColumns, r = 1: 294,863 CNOT, 84,488 single-qubit Clifford, 54,908 T, 13,727 measurements, T-depth 121, full depth 2,086, width 2,817; G-cost (all gates) 434,259 = 2^18.73, `g·d = 2^29.75`. Full key search: 1.34·2^83 gates without depth limit; 1.07·2^117 gates at MAXDEPTH 2^40, 1.07·2^93 at 2^64; approximation 2^157/MAXDEPTH. The eprint revision corrects the AES estimates for a Q# resource-estimator issue (microsoft/qsharp-runtime#192); I could not fetch the revised PDF (Cloudflare), so the oracle numbers are v1's, and the threshold is the one NIST adopted in 2022 citing the published paper. Sanity: `(π/4 · 2^64)² · g · d = 2^157.06`, matching 2^157.

Keccak-f[1600] / SHA3-256, in place (Amy, Di Matteo, Gheorghiu, Mosca, Parent, Schanck, "Estimating the cost of generic quantum pre-image attacks on SHA-2 and SHA-3", SAC 2016, https://arxiv.org/abs/1603.09383, Table 2). Each round in place (θ into an ancilla, θ⁻¹ to clean, χ and χ⁻¹ by Toffolis), 3,200 logical qubits; one Keccak-p[1600,24], T-par optimized: 85 X, 46,080 P, 499,200 T, 168,960 H, 34,260,480 CNOT (dominated by θ⁻¹, 1,360,000 CNOT per round), T-depth 432, depth 11,040. Total 34,974,805 gates = 2^25.06. Their Grover iteration applies it twice (compute and uncompute); full SHA3-256 preimage ≈ 2^166.5 logical-qubit-cycles at the surface-code layer.

Keccak-f[1600], low depth (Song, Jang, Seo, "Improved Low-Depth SHA3 Quantum Circuit for Fault-Tolerant Quantum Computers", Appl. Sci. 13(6):3558, 2023, https://www.mdpi.com/2076-3417/13/6/3558, Tables 3, 4). Out of place (θ into fresh qubits, no θ⁻¹), per round 3,202 single-qubit Clifford, 24,640 CNOT, 1,600 Toffoli, full depth 88; 24 rounds: 76,886 single-qubit Clifford, 591,360 CNOT, 38,400 Toffoli, T-depth 552, full depth 2,020. With the 16-gate Toffoli (7 T, 7 CNOT, 2 H, T-depth 3, as Amy et al. use) the total is 1,282,646 = 2^20.29. [INFERENCE] the reported full depth counts a Toffoli as one layer; decomposing it raises `D`, which only helps the defender. Further work not used for numbers: Jang et al., "Quantum Implementation and Analysis of SHA-2 and SHA-3", ePrint 2024/513 (IEEE TETC 2025), and minimal-T-depth constructions (ePrint 2025/212); both claim fewer qubits or lower Toffoli depth than the above, so the low-depth row may move by a few bits [INFERENCE, PDFs not retrieved].

A floor (heuristic, not a lower bound anyone proved): χ has 5 ANDs per 5-bit row, so 38,400 ANDs per Keccak-f; a logical AND costs 4 T (Jones 2013; Gidney 2018, measurement-based uncompute free). Counting only these T gates and one non-Clifford layer per round: `G_f ≥ 153,600 = 2^17.23`, `D_f ≥ 24`. The floor instance shows how much a hypothetical much cheaper Keccak circuit would cost the comparison (§0 numbers: XMSS QROM loses 11.7 bits).

From evaluations to oracle calls. Three charging conventions, all instances of the parameters `G_K, D_K`: (x2) a clean query `|x, y⟩ ↦ |x, y ⊕ f(x)⟩` computes, copies out (256 or 1600 CNOT) and uncomputes: `G_K = 2·G_f + 3200`, `D_K = 2·D_f + 2`; this is like-for-like with JNRV's AES oracle, which includes the uncompute. (x1) one evaluation per query, the QROM default (every `H` call on a single-block input needs at least one Keccak-f; multi-block inputs up to `maxLen = 1088` bytes need up to 9, which is not charged). (x1/2) QRPM box-soundness: an in-place `P` or `P⁻¹` box is two xor-queries (`|x⟩|0⟩ ↦ |x⟩|π x⟩` by the forward port, then `|x ⊕ π⁻¹(π x)⟩ = |0⟩` by the inverse port on `(π x, x)`, then a free swap), so a circuit with `N` in-place boxes is a QRPM adversary with `2N` calls; `G_K = G_f/2`, `D_K = D_f/2`. This direction is the rigorous one for in-place circuits (optional slice C9 formalizes it); the QROM has no in-place form (H is not a permutation). Values: Amy x2 `2^26.06 / 2^14.43`, Amy x1 `2^25.06 / 2^13.43`, Amy x1/2 `2^24.06 / 2^12.43`, SJS x2 `2^21.29 / 2^11.98`, SJS x1 `2^20.29 / 2^10.98`, floor `2^17.23 / 2^4.58`.

Modelling caveat (the heuristic step, unavoidable): in the QRPM and QROM the oracle is ideal and the adversary's gates cannot compute it; charging `G_K` per call asserts that no real attacker evaluates Keccak-f more cheaply than `G_K`. Literature circuit costs are upper bounds on what Keccak-f needs, so plugging them in is optimistic for the defender by however much better circuits exist; NIST makes the same assumption for AES (its thresholds use the best known AES circuits).

## 2. Lean design

Directory `formal/quantum/Quantum/Cost/`. Conventions of [qrpm-plan.md](qrpm-plan.md) apply (no evaluation of cards or large powers in the kernel, `set_option exponentiation.threshold` only in numeric corollaries, named instances).

### 2.1 Charge algebra (C1, `Quantum/Cost/Charge.lean`)

```lean
namespace IPFunctor.IFreeM
variable {I : Type*} {P : IPFunctor.Endo I} {X : I → Type*} {s : I}
/-- A pointwise smaller charge keeps every bound. -/
theorem IsChargeBound.mono_charge {c c' : (s : I) → P.A s → ℕ} (hc : ∀ s a, c s a ≤ c' s a)
    {x : IFreeM P X s} {n : ℕ} (h : x.IsChargeBound c' n) : x.IsChargeBound c n
/-- **Dividing a scaled charge.** `k · c` within `n` gives `c` within `n / k`. -/
theorem IsChargeBound.div {c : (s : I) → P.A s → ℕ} {k : ℕ} (hk : 0 < k) {x : IFreeM P X s} {n : ℕ}
    (h : x.IsChargeBound (fun s a ↦ k * c s a) n) : x.IsChargeBound c (n / k)
/-- **A charge dominated by a scaled cost.** If `k · c ≤ κ` pointwise and `κ` is within `n`, `c` is within `n / k`. -/
theorem IsChargeBound.of_scaled_le (hk : 0 < k) (hc : ∀ s a, k * c s a ≤ κ s a)
    (h : x.IsChargeBound κ n) : x.IsChargeBound c (n / k)
end IPFunctor.IFreeM
```
Proofs: induction with `IFreeM.inductionOn` and `isChargeBound_liftBind_iff`, as `IsChargeBound.mul` (PolyFun `IPFunctor/Free/Bound.lean:188`). `mono_charge`: at a node `c ≤ c' ≤ n` and `n - c' ≤ n - c`, then `IsChargeBound.mono`. `div`: at a node `k·c₀ ≤ n` gives `c₀ ≤ n / k` (`Nat.le_div_iff_mul_le hk`), and the continuations are within `n - k·c₀`, whose quotient is `n / k - c₀` (`Nat.sub_mul_div n k c₀` under `k * c₀ ≤ n`). `of_scaled_le` = `div ∘ mono_charge`. About 90 lines.

### 2.2 Gate sets and interpretation (C2, `Quantum/Cost/GateSet.lean`)

```lean
namespace Quantum.Cost
/-- A gate set: named local operations, their meaning, and a gate count and depth per operation
(1 and 1 for an elementary gate; a layer of `m` parallel gates has count `m`, depth 1). -/
structure GateSet where
  L : LocalSig.{0, 0}
  interp : L.Interp
  gates : ∀ ⦃A : QReg⦄, L.Op A → ℕ
  depth : ∀ ⦃A : QReg⦄, L.Op A → ℕ
variable {spec : QuantumOracleSpec.{0, 0}} (Γ : GateSet)
/-- Each local operation becomes the instrument it means; calls are unchanged. -/
noncomputable def interpretCmd : CommandSubstitution (QuantumComp.toIPFunctor Γ.L spec)
    (QuantumComp.toIPFunctor LocalSig.instruments.{0} spec)
  | _, .prim o => QuantumComp.primBind ⟨Γ.L.Outcome o, Γ.L.next o, Γ.interp o⟩ fun b ↦ QuantumComp.pure ⟨ULift.up b, rfl⟩
  | _, .query i E ℓ => QuantumComp.queryBind i E ℓ fun r ↦ QuantumComp.pure ⟨ULift.up r, rfl⟩
noncomputable def interpret (x : QuantumComp Γ.L spec X A) : QuantumComp LocalSig.instruments.{0} spec X A :=
  IFreeM.substitute (interpretCmd Γ) x
noncomputable def interpret₂ (x : QuantumComp₂ Γ.L spec A B α) : QComp spec A B α
/-- **Fidelity**: running the interpreted program is running the gate program under `Γ.interp`. -/
theorem run_interpret (R : QuantumRuntime spec) (x : QuantumComp Γ.L spec X A) :
    R.run LocalSig.Interp.instruments (interpret Γ x) = R.run Γ.interp x
theorem lossless_interpret (hI : Γ.interp.Lossless) (x) : (interpret Γ x).Lossless .instruments
/-- Port charges: a call of `i` costs `p i`, a local operation `0` (generic `cmdCharge`). -/
def portCharge (p : spec.Port → ℕ) (A : QReg) : QuantumComp.Cmd L spec A → ℕ
theorem isChargeBound_interpret_iff (p) (x) (n) :
    IFreeM.IsChargeBound (interpret Γ x) (portCharge p) n ↔ IFreeM.IsChargeBound x (portCharge p) n
/-- **The cost model**: `Γ.gates o` per local operation, `gk i` per call of port `i`. -/
def gateCharge (gk : spec.Port → ℕ) (A : QReg) : QuantumComp.Cmd Γ.L spec A → ℕ
  | .prim o => Γ.gates o | .query i _ _ => gk i
/-- `δ o` per local operation, `dk i` per call (a parallel round is one call). -/
def depthCharge (δ : ∀ ⦃A⦄, Γ.L.Op A → ℕ) (dk : spec.Port → ℕ) (A : QReg) : QuantumComp.Cmd Γ.L spec A → ℕ
/-- **Calls from gates**: if each call of `i` costs at least `GK · p i` gates, a program within `G` gates
makes calls of total `p`-charge at most `G / GK`. -/
theorem calls_le_of_gates (hGK : 0 < GK) (hp : ∀ i, GK * p i ≤ gk i)
    (h : IFreeM.IsChargeBound x (gateCharge Γ gk) G) : IFreeM.IsChargeBound x (portCharge p) (G / GK)
/-- **Rounds from depth**, the same with `DK`; holds for every `δ`, in particular `δ = 0`. -/
theorem rounds_le_of_depth (hDK : 0 < DK) (hp : ∀ i, DK * p i ≤ dk i)
    (h : IFreeM.IsChargeBound x (depthCharge Γ δ dk) MD) : IFreeM.IsChargeBound x (portCharge p) (MD / DK)
```
`portCharge` coincides with `Quantum.SufCma.cmdCharge c` and `Quantum.Qrom.SufCma.cmdCharge c` by `rfl` up to the port type (both are `prim ↦ 0`, `query i ↦ c i`; state `cmdCharge_eq_portCharge` in C3/C4 and use it to rewrite). `isChargeBound_interpret_iff`: `→` by `IFreeM.IsChargeBound.substitute` (PolyFun `Bound/Substitution.lean:32`) with each substituted command costing exactly its own charge (prim: `0` both sides, query: `p i`); `←` by induction (the substituted tree has the same query nodes and one extra prim node per prim). `run_interpret`: induction with `run_bind` and the fold equations, the prim case being `((Γ.interp o).frame D).bind (ret ∘ ...) |>.bind next = ((Γ.interp o).frame D).bind next` (`DSubInstrument` bind associativity and `bind_ret`); this is a fidelity lemma (the cost corollaries define the gate adversary's success as the interpreted adversary's, so they do not depend on it). `lossless_interpret` mirrors `lossless_substitute_challenge` (`Qrom/SufCma/Game.lean:238`). About 320 lines.

Why the corollaries hold for every gate set and every cost function: only `gk` enters `calls_le_of_gates`; the local operations' costs are nonnegative and are dropped. In particular `Γ.gates ≡ 0` is allowed, measurements and classical control (free in VCVio) are allowed, and the bound is a statement about oracle calls only. That is the correct reading: the proofs bound the forging probability by oracle calls with unbounded local computation, and gates enter only through `G ≥ G_K · calls`.

### 2.3 Sequential corollaries of the four pinned theorems (C3, C4)

C3 `Quantum/Cost/Qrom.lean`:
```lean
namespace Quantum.Cost.Qrom
open Quantum.Qrom.SufCma
abbrev GateAdversary (Γ : GateSet) (PK Req Resp F : Type) :=
  PK → QuantumComp₂ Γ.L (advSpec Req Resp) (QReg.of Unit) (QReg.of Unit) F
noncomputable def GateAdversary.toAdversary (A : GateAdversary Γ PK Req Resp F) : Adversary PK Req Resp F :=
  fun pk ↦ interpret₂ Γ (A pk)
/-- `GK` gates per call of `H`; a signing request costs the adversary nothing (the signer is the challenger). -/
def hashGates (GK : ℕ) : AdvPort Req → ℕ | .hash => GK | .sign _ => 0
/-- **Gate-count security**: every adversary within `G` gates (local gates plus `GK` per `H` call) and `limit`
signing requests forges with probability at most `bound (G / GK)`. -/
def GateSecure [Fintype Seed] (sch : SchemeOver RomOracles Seed PK SK Req Resp F) (limit GK : ℕ)
    (bound : ℕ → ℝ≥0∞) : Prop :=
  ∀ (Γ : GateSet) (G : ℕ) (A : GateAdversary Γ PK Req Resp F),
    (∀ pk, IFreeM.IsChargeBound (A pk) (gateCharge Γ (hashGates GK)) G) →
    (∀ pk, IFreeM.IsChargeBound (A pk) (cmdCharge signCharge) limit) →
    winProb sch A.toAdversary ≤ bound (G / GK)
theorem gateSecure_of (hGK : 0 < GK) (h : QuantumStronglyUnforgeable sch limit bound) : GateSecure sch limit GK bound
theorem winProb_le_one [Fintype Seed] (A : Adversary PK Req Resp F) : winProb sch A ≤ 1
theorem leanXmss_qrom_gates (hGK : 0 < GK) : GateSecure xmssRom lifetime GK xmssQromBound
theorem leanSphincs_qrom_gates (hGK : 0 < GK) : GateSecure sphincsRom signatureLimit GK sphincsQromBound
/-- **Closed form in gates**, for every `G` (above `2^64 · GK` the right side exceeds 1). -/
theorem leanXmss_qrom_gates_closed (hGK : 0 < GK) (Γ) (A : GateAdversary Γ ..) (hG : ∀ pk, … ≤ G) (hS : ∀ pk, … lifetime) :
    winProb xmssRom A.toAdversary ≤ ENNReal.ofReal (((4.45 * (G / GK : ℝ) + 0.523 * 2 ^ 17 * √(G / GK : ℝ) + 0.709 * 2 ^ 33) / 2 ^ 64) ^ 2)
theorem leanSphincs_qrom_gates_closed … ≤ ENNReal.ofReal (((5.86 * x + 257.3 * √x + 1.818 * 2 ^ 32) / 2 ^ 64) ^ 2)   -- x = G / GK
```
Proof of `gateSecure_of`: `calls_le_of_gates hGK` with `p = hashCharge` (`GK * hashCharge i ≤ hashGates GK i` by cases), transport both charge bounds through `isChargeBound_interpret_iff`, apply `h (G / GK)`. Closed forms: if `G / GK ≤ 2^64` use `xmssQromBound_le` at `q = G / GK` and monotonicity of the closed polynomial in `q` from `((G / GK : ℕ) : ℝ) ≤ (G : ℝ) / GK` (`Nat.cast_div_le`); else `winProb_le_one` and `1 ≤ (4.45 · 2^64 / 2^64)²`. `winProb_le_one`: as the QRPM `Quantum.Xmss.Assembly.winProb_le_one` (`Xmss/Assembly/Security.lean:797`): each `qromEvalDistMap … {true} ≤ 1` (`outcomeLawWith_le_one` or the measure's `prob_le_one`) and `∑ S0, Pr[s = S0] = 1` (`tsum`/`sum_probOutput` of a `ProbComp`). About 300 lines.

C4 `Quantum/Cost/Qrpm.lean`: the same over `Quantum.SufCma.advSpec Req Resp S` with `permGates GK : AdvPort Req → ℕ | .perm _ => GK | .sign _ => 0` (one `GK` for both directions: Amy et al.'s in-place circuit run backwards is `P⁻¹` at the same cost; charging `π⁻¹` no more than `π` is conservative since χ⁻¹ has degree 3), `GateSecure sch e limit GK bound`, `leanXmss_qrpm_gates : GateSecure sufCmaScheme keccakStateEquiv lifetime GK qrpmBound`, `leanSphincs_qrpm_gates : GateSecure Sphincs.RandomPermutationModel.sufCmaScheme keccakStateEquiv signatureLimit GK sphincsQrpmBound`, closed forms `((28x + 21·2^14 √x + 75·2^30)/2^64)²` and `((4611x + 2^11 √x + 2^36)/2^64)²` with `x = G/GK`, using the existing `winProb_le_one` and `winProb_le_one_sph`. About 250 lines.

### 2.4 Depth: what "depth ≤ MAXDEPTH" means formally (C5, `Quantum/Cost/Parallel.lean`)

VCVio programs are trees of sequential commands, so circuit depth is not a path sum of gate depths (gates on disjoint wires run in parallel). Only the number of sequential oracle rounds enters the parallel bound, so the formal depth hypothesis is the round-depth charge: `depthCharge Γ δ dk` with `dk (hashPar w) = DK` (one round of any width costs depth `DK`) and any `δ` on local operations; the corollary holds for all `δ`, the intended instance being `δ = 0`. Bridge to circuits (standard, documented, not formalized): in a circuit of depth at most `MD` in which each oracle box has depth `D_K`, every wire path meets at most `⌊MD/D_K⌋` boxes; levelling each box by the number of boxes on the longest path ending at it and commuting gates on disjoint wires turns the circuit into alternating blocks of gates and rounds of parallel boxes, with `⌊MD/D_K⌋` rounds, the same gates and the same boxes (the parallel query model of Zalka, "Grover's quantum searching algorithm is optimal", PRA 60:2746, 1999, which NIST cites in footnote 6; also Jaques-Schanck, CRYPTO 2019). Gate blocks become local operations of the program. The re-layering would need a circuit-DAG formalism (optional C8, not planned).

The parallel ports are DepthDesign's (agreed interface): QROM `Quantum.Qrom.SufCma.AdvPortPar Req | hashPar (w : ℕ) | sign (r : Req)`, `In (hashPar w) = QReg.of (Fin w → HashDomain × HashOutput)`; QRPM `Quantum.SufCma.AdvPortPar | permPar (w : ℕ) (dir : Fin w → Bool) | sign r`; charges `roundCharge _ = 1`, `widthCharge (hashPar w) = w`, sign ports 0; predicate `QuantumStronglyUnforgeablePar sch limit bound := ∀ q d A, (∀ pk, IsChargeBound (A pk) widthCharge q) → (∀ pk, IsChargeBound (A pk) roundCharge d) → signs ≤ limit → winProbPar sch A ≤ bound q d`, `bound q d = ((a√(q · min d q) + e·q + b√q + c)/2^64)²` for `q ≤ qMax` (constants and `qMax` in §0 and [depth-design.md](depth-design.md) §0; the `e·q` term collects `q²`-type products, e.g. Enc times recorded mass, that the sequential files absorbed under `q ≤ 2^64`). The `GateDepthSecure` corollary carries the hypothesis `G / GK ≤ qMax` (or uses `winProbPar ≤ 1` above it, where the bound exceeds 1 for XMSS QROM from `q ≈ 2^94`; for the other schemes C5 states the range hypothesis explicitly). Width-indexed rather than padded to a fixed width: padding a circuit with rounds of widths `w_1..w_d` to `p = max w_r` turns `Σ w_r · d` into `p·d²` (one round of width 2^80 then 2^40 of width 1: 2^120 versus 2^160); DepthDesign's per-round increments `√(6 w_r ε)` close by Cauchy-Schwarz `Σ_r √w_r ≤ √(d · Σ_r w_r)` with unchanged constants.

```lean
namespace Quantum.Cost.Qrom
abbrev ParGateAdversary (Γ : GateSet) … := PK → QuantumComp₂ Γ.L (advSpecPar Req Resp) (QReg.of Unit) (QReg.of Unit) F
def hashGatesPar (GK : ℕ) : AdvPortPar Req → ℕ | .hashPar w => GK * w | .sign _ => 0
def hashDepthPar (DK : ℕ) : AdvPortPar Req → ℕ | .hashPar _ => DK | .sign _ => 0
/-- **Gate-and-depth security**: within `G` gates and depth charge `MD`, the forging probability is at most
`bound (G / GK) (MD / DK)`. -/
def GateDepthSecure (sch) (limit GK DK : ℕ) (bound : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (Γ : GateSet) (δ : ∀ ⦃A⦄, Γ.L.Op A → ℕ) (G MD : ℕ) (A : ParGateAdversary Γ …),
    (∀ pk, IFreeM.IsChargeBound (A pk) (gateCharge Γ (hashGatesPar GK)) G) →
    (∀ pk, IFreeM.IsChargeBound (A pk) (depthCharge Γ δ (hashDepthPar DK)) MD) →
    (∀ pk, IFreeM.IsChargeBound (A pk) (cmdCharge signChargePar) limit) →
    winProbPar sch A.toAdversary ≤ bound (G / GK) (MD / DK)
theorem gateDepthSecure_of (hGK : 0 < GK) (hDK : 0 < DK) (h : QuantumStronglyUnforgeablePar sch limit bound) :
    GateDepthSecure sch limit GK DK bound
theorem leanXmss_qrom_gateDepth (hGK hDK) : GateDepthSecure xmssRom lifetime GK DK xmssQromParBound
theorem leanSphincs_qrom_gateDepth …   -- and the QRPM pair in namespace Quantum.Cost.Qrpm
```
Proof: two applications of `calls_le_of_gates` (`p = widthCharge`, `GK * w ≤ GK * w`) and `rounds_le_of_depth` (`p = roundCharge`, `DK * 1 ≤ DK`). About 300 lines (both models, four theorems).

### 2.5 NIST category 1 (C6, `Quantum/Cost/Nist.lean`)

```lean
namespace Quantum.Cost.Nist
/-- NIST Call for Proposals (2016) §4.A.5, from Grassl et al. 2016: AES-128 key search costs `2^170 / MAXDEPTH` quantum gates. -/
noncomputable def aesK2016 : ℝ := 2 ^ 170
/-- NIST Call for Additional Signatures (2022) §4.B.3, from Jaques et al. 2020: `2^157 / MAXDEPTH`. -/
noncomputable def aesK2022 : ℝ := 2 ^ 157
def MaxDepthRange (MD : ℝ) : Prop := 2 ^ 40 ≤ MD ∧ MD ≤ 2 ^ 96
/-- **The AES-128 reference success**: inner-parallel Grover key search with `G` gates in depth `MD`
succeeds with probability about `G · MD / K` (it reaches 1 at NIST's threshold `G = K / MD`). -/
noncomputable def aesCurve (K G MD : ℝ) : ℝ := G * MD / K
/-- **The comparison factor** of a parallel bound `((a√(q·min d q) + e·q + b√q + c)/2^64)²`. -/
noncomputable def mu (a b K GK DK MD : ℝ) : ℝ :=
  a * √(K / (GK * DK * 2 ^ 128)) + b * √(K / (GK * 2 ^ 128 * MD))
/-- **The comparison inequality** (real algebra). -/
theorem parBound_le_aesCurve {a e b c K GK DK G MD q d : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hK : 0 < K) (hGK : 0 < GK) (hDK : 0 < DK) (hMD : 0 < MD) (hq0 : 0 ≤ q) (hd0 : 0 ≤ d)
    (hq : q ≤ G / GK) (hd : d ≤ MD / DK) :
    ((a * √(q * min d q) + e * q + b * √q + c) / 2 ^ 64) ^ 2 ≤
      (mu a b K GK DK MD * √(aesCurve K G MD) + e * (G / GK) / 2 ^ 64 + c / 2 ^ 64) ^ 2
/-- Literature per-call costs (documentation instances, §1): clean query = 2 evaluations + copy-out. -/
def keccakQueryGatesLowDepth : ℕ := 2568492   -- 2 · 1,282,646 + 3200, Song-Jang-Seo 2023
def keccakQueryDepthLowDepth : ℕ := 4042      -- 2 · 2020 + 2
def keccakQueryGatesInPlace : ℕ := 69952810   -- 2 · 34,974,805 + 3200, Amy et al. 2016
def keccakQueryDepthInPlace : ℕ := 22082      -- 2 · 11040 + 2
/-- **leanXMSS (QROM) against AES-128** in NIST's gate metric, for any `GK`, `DK`. -/
theorem leanXmss_qrom_nist (Γ δ) (G MD : ℕ) (A : ParGateAdversary Γ …) (hG …) (hD …) (hS …) (K : ℝ) (hK : 0 < K) :
    winProbPar xmssRom A.toAdversary ≤ ENNReal.ofReal ((mu aX bX K GK DK MD * √(aesCurve K G MD) + eX * (G / GK) / 2 ^ 64 + cX / 2 ^ 64) ^ 2)
/-- **Instance**: at the low-depth Keccak query cost, `K = 2^157` and any MAXDEPTH in `[2^40, 2^96]`,
the factor is at most `2`: forging is at most `(2 √(G·MD/2^157) + eX·G/(GK·2^64) + 2^-31)²`. -/
theorem mu_xmss_lowDepth_le (hMD : MaxDepthRange MD) : mu aX bX aesK2022 keccakQueryGatesLowDepth keccakQueryDepthLowDepth MD ≤ 2
/-- **Category-1 form**: with `G · MD ≤ 2^153` (AES-128 succeeds with probability `2^-4` there), forging
succeeds with probability at most `1/4` (computed: `2^-2.04` at MD = 2^40, `2^-3.97` at 2^64). -/
theorem leanXmss_qrom_cat1_lowDepth (hMD : MaxDepthRange MD) (hGM : (G : ℝ) * MD ≤ 2 ^ 153) … : winProbPar … ≤ 1 / 4
```
and the same three theorems for SPHINCS QROM and the two QRPM schemes with DepthDesign's final `(a, e, b, c, qMax)` (§0). `mu_*_le` are numeric (squares of both sides, `Real.sqrt_le_sqrt`, `Real.sqrt_le'`; the worst MD is `2^40` because the `b` term decreases in MD); the `e` term is bounded separately from `G ≤ 2^153/MD ≤ 2^113` (XMSS QROM: `eX·G/(GK·2^64) ≤ 2^-35.5·2^113/2^21.29/2^64 = 2^-7.8`, against `2·2^-2 = 2^-1` for the main term). The `1/4` instance is tight at MD = 2^40 (`2^-2.04`), so Lean states `μ ≤ 1.97` with the exact `e` and `c` terms rather than the rounded `2`, or weakens the conclusion to `≤ 0.26`. About 450 lines.

## 3. The math

### 3.1 Calls and rounds from gates and depth
Let `κ` be the gate charge and `h` the port charge with `G_K · h ≤ κ` pointwise. Along any path the charges add: `G_K · Σ h ≤ Σ κ ≤ G`, so `Σ h ≤ ⌊G/G_K⌋`. The tree-level statement is the induction of §2.1. Same for rounds: `D_K · #rounds ≤ Σ depth charge ≤ MD`. For the width charge: `G_K · Σ_r w_r ≤ G`, so total calls `q ≤ ⌊G/G_K⌋`.

### 3.2 Sequential corollaries
`winProb(interpret A) ≤ bound(⌊G/G_K⌋)`, immediately. Gate count needed for success `p`: `G ≥ G_K · q_p` with `q_p` the root of `a q + b √q + c = √p · 2^64`: `√q_p = (-b + √(b² + 4a(√p·2^64 - c)))/(2a)`. At `p = 1/2`: `q_half = 2^61.35` (XMSS QROM), `2^60.95` (SPHINCS QROM), `2^58.69` (XMSS QRPM), `2^51.33` (SPHINCS QRPM). These ignore depth, so they compare with AES only where AES needs no parallelism (`MD ≥ 2^74.7`, the full sequential AES-128 Grover depth with JNRV's oracle) or against NIST's formula for `MD ≥ K/(G_K q_half)`.

### 3.3 Parallel corollaries and the AES comparison (new)
Claim: for `a, e, b, c ≥ 0`, `0 ≤ q ≤ G/G_K`, `0 ≤ d ≤ MD/D_K`: `(a√(q·min(d,q)) + e·q + b√q + c)/2^64 ≤ μ · √(G·MD/K) + e·G/(G_K 2^64) + c/2^64`. Proof: `√(q·min(d,q)) ≤ √(qd) ≤ √(G·MD/(G_K D_K)) = √(K/(G_K D_K)) · √(G·MD/K)`, so `a√(q·min(d,q))/2^64 ≤ a √(K/(G_K D_K 2^128)) · √(G·MD/K)`; `√q ≤ √(G/G_K) = √(K/(G_K MD)) · √(G·MD/K)`, so `b√q/2^64 ≤ b √(K/(G_K 2^128 MD)) · √(G·MD/K)`; `e·q ≤ e·G/G_K`; add and square (both sides nonnegative). ∎ The `min(d, q)` is only dropped here; the numeric checks keep it (it matters at MD = 2^96, where `MD/D_K > G/G_K`). Consequences: success `p` needs, up to the `e` term, `G · MD ≥ K · ((√p - c·2^-64)/μ)²`; AES-128 needs `G·MD ≈ p·K`; the loss is about `2·log2 μ` bits plus the floor `c²/2^128` (XMSS QROM `2^-63`). At the NIST points the `e` term is at least 5 bits below the main term (DepthDesign's check; consistent with the margins in §4, which include it). The leading part of `μ²` is `a² K / (G_K D_K 2^128)`: category 1 holds at leading order iff `G_K · D_K ≥ a² · K / 2^128`, i.e. `G_K D_K ≥ 2^33.3` for XMSS QROM at `K = 2^157` (low-depth Keccak query: `2^33.27`; JNRV AES oracle: `2^29.75`; an ideal Grover attack on one 128-bit target has `a = 2`, threshold `2^31`).

### 3.4 AES reference curve
Inner-parallel Grover (JNRV §2.3): `S` machines, each searching `N/S` keys with `t = MD/d_AES` iterations, succeed when `N/S ≈ (4t/π)²`; then `G = S t g_AES = (π²/16) N g_AES d_AES / MD`, which is NIST's `K/MD` with `K = (π²/16)·2^128·g·d = 2^157.06` for JNRV's oracle. Running only `S' < S` machines costs `G' = G S'/S` and succeeds with probability `S'/S = G'·MD/K` [INFERENCE: standard; fewer iterations per machine is worse, since success per machine is `∝ t²` while cost is `∝ t`]. Hence `aesCurve K G MD = G·MD/K` on `G ≤ K/MD`. For `MD` above the sequential depth (`2^74.7`) AES success is `(G/2^82.4)²` instead (NIST footnote 5), which §3.2 covers.

## 4. Numeric sanity checks (python3)

Commands: `python3 nist.py`, `python3 nist2.py`, `python3 mu.py` (provisional constants), then `python3 gc_final.py` with DepthDesign's final constants (bisection on `log2 G` for bound = 1/2 at MD = 2^40, 2^64, 2^96, keeping `min(d, q)` and the `e·q` term); all scratch deleted after the runs. Inputs: per-evaluation Keccak-f costs from §1, AES oracle `g = 294,863 + 84,488 + 54,908`, `d = 2,086`; sequential closed forms from `Quantum/{Xmss,Sphincs}/Assembly/BoundValue.lean` and `Quantum/Qrom/{Xmss,Sphincs}/BoundValue.lean`: XMSS QROM `(4.45, 0.523·2^17, 0.709·2^33)`, SPHINCS QROM `(5.86, 257.3, 1.818·2^32)`, XMSS QRPM `(28, 21·2^14, 75·2^30)`, SPHINCS QRPM `(4611, 2^11, 2^36)` as `(a, b, c)`; parallel constants `(a, e, b, c)` from §0.

Results. AES-128 oracle: `g = 2^18.73`, `d = 2^11.03`, `g·d = 2^29.75`; sequential full search `G = 2^82.38`, `D = 2^74.68`, `G·D = 2^157.06`. Keccak per call (`G_K / D_K / G_K·D_K`): Amy x2 `2^26.06 / 2^14.43 / 2^40.49`; Amy x1 `2^25.06 / 2^13.43`; Amy x1/2 `2^24.06 / 2^12.43`; SJS x2 `2^21.29 / 2^11.98 / 2^33.27`; SJS x1 `2^20.29 / 2^10.98 / 2^31.27`; floor `2^17.23 / 2^4.58 / 2^21.81`.

Final run, `log2(G·MD)` needed for Pr = 1/2 at MD = 2^40 / 2^64 / 2^96 (margin versus 157), with `log2 q` at MD = 2^40 (all inside DepthDesign's `qMax`): XMSS QROM: Amy x1/2 157.0 / 159.2 / 181.4 (+0.0 / +2.2 / +24.4), Amy x2 159.8 / 163.2 / 183.4 (+2.8 / +6.2 / +26.4, `q = 2^93.7`), SJS x1 152.5 / 154.0 / 177.6 (-4.5 / -3.0), SJS x2 154.0 / 156.0 / 178.6 (-3.0 / -1.0 / +21.6, `q = 2^92.7`), floor 144.3 / 144.5 / 174.6 (-12.7 / -12.5). SPHINCS QROM: Amy x1/2 158.4 (+1.4 at 2^40 and 2^64), Amy x2 162.4 (+5.4, `q = 2^96.3`), SJS x1 153.2 (-3.8), SJS x2 155.2 (-1.8, `q = 2^93.9`), floor 143.7 (-13.3). XMSS QRPM: Amy x1/2 152.4 / 154.8 (-4.6 / -2.2), Amy x2 155.1 / 158.8 (-1.9 / +1.8, `q = 2^89.1`), SJS x1 147.9 / 149.6, SJS x2 149.4 / 151.6 (-7.6 / -5.4), floor 139.9 / 140.4. SPHINCS QRPM: Amy x1/2 140.7 (-16.3), Amy x2 144.7 (-12.3, `q = 2^78.7`), SJS x1 135.5 / 136.4, SJS x2 137.5 (-19.5), floor 126.1 / 133.3. At MD = 2^96 every row clears 157 (by 8.3 to 26.4 bits) because `d' = min(d, q)` caps the depth; against 170 every row falls short at MD ≤ 2^64 (subtract 13). These agree with DepthDesign's independent margins (SJS x2, MD 2^40 / 2^64: -3.0 / -1.0, -1.8 / -1.8, -7.6 / -5.4, -19.5 / -19.5; Amy x2: +2.8 / +6.2, +5.4 / +5.4, -1.9 / +1.8, -12.3 / -12.3). At MD = 2^40 the `b√q` term is as large as the `a√(qd)` term (both about `2^62.5` at XMSS QROM SJS x2), which is why 2^40 is the worst MAXDEPTH.

`μ` (K = 2^157, MD = 2^40 / 2^64, final constants): XMSS QROM SJS x2 1.96 / 1.01, Amy x2 0.264 / 0.083, Amy x1/2 0.694 / 0.332; SPHINCS QROM SJS x2 1.34 / 1.33, Amy x2 0.110; XMSS QRPM SJS x2 9.68 / 4.66, Amy x2 1.34 / 0.382, Amy x1/2 3.45 / 1.53; SPHINCS QRPM SJS x2 606, Amy x2 49.7; ideal Grover SJS x2 0.455, Amy x2 0.0373. At `K = 2^170` multiply by `2^6.5 = 90.5`.

Spot checks of the category form (XMSS QROM, SJS x2, `G·MD = 2^153`, AES curve `2^-4`): final parallel bound `2^-2.04` at MD = 2^40, `2^-3.97` at 2^64 (provisional run without `e`: `2^-2.06`, `2^-3.97`, and `2^-52.0` at 2^96 where `d` is capped by `q`). Sequential bound at `G = 2^82` with SJS x2 (`q = 2^60.71`): XMSS QROM `2^-2.28`, SPHINCS QROM `2^-1.48`, XMSS QRPM `2^3.03` (trivial), SPHINCS QRPM `2^17.8` (trivial).

## 5. Slice table

| Slice | File | Statements | Depends on | Lines | Reuses |
|---|---|---|---|---|---|
| C1 | `Quantum/Cost/Charge.lean` | `IsChargeBound.mono_charge`, `.div`, `.of_scaled_le` | PolyFun `IPFunctor/Free/Bound` | 90 | `IsChargeBound.mul` proof pattern |
| C2 | `Quantum/Cost/GateSet.lean` | `GateSet`, `interpretCmd`, `interpret`, `interpret₂`, `run_interpret`, `lossless_interpret`, `portCharge`, `isChargeBound_interpret_iff`, `gateCharge`, `depthCharge`, `calls_le_of_gates`, `rounds_le_of_depth` | C1, VCVio `Comp/{Basic,Runtime,QueryBound,LocalSig}`, PolyFun `Bound/Substitution` | 320 | `challenge` substitution pattern (`Qrom/SufCma/Game.lean`) |
| C3 | `Quantum/Cost/Qrom.lean` | `GateAdversary`, `toAdversary`, `hashGates`, `GateSecure`, `gateSecure_of`, `Qrom.SufCma.winProb_le_one`, `leanXmss_qrom_gates(_closed)`, `leanSphincs_qrom_gates(_closed)` | C2, `Qrom/Xmss/BoundValue`, `Qrom/Sphincs/BoundValue` | 300 | pinned QROM theorems, closed forms |
| C4 | `Quantum/Cost/Qrpm.lean` | same over `SufCma.advSpec`, `permGates`, `leanXmss_qrpm_gates(_closed)`, `leanSphincs_qrpm_gates(_closed)` | C2, `Xmss/Assembly/BoundValue`, `Sphincs/Assembly/BoundValue` | 250 | `winProb_le_one`, `winProb_le_one_sph` |
| C5 | `Quantum/Cost/Parallel.lean` | `ParGateAdversary`, `hashGatesPar`, `hashDepthPar`, `permGatesPar`, `permDepthPar`, `GateDepthSecure`, `gateDepthSecure_of`, four `*_gateDepth` theorems | C2, DepthDesign's parallel games and `QuantumStronglyUnforgeablePar` theorems | 300 | DepthDesign slices |
| C6 | `Quantum/Cost/Nist.lean` | `aesK2016`, `aesK2022`, `MaxDepthRange`, `aesCurve`, `mu`, `parBound_le_aesCurve`, literature constants, four `*_nist`, `mu_*_le` instances, `*_cat1_*` corollaries | C3, C4, C5 | 450 | `rpow_inv_two_le_ofReal` style numerics |
| C7 (optional) | `Quantum/Cost/CliffordT.lean` | `cliffordT : GateSet` on qubit factors (`ℓ : A ≃ (Fin k → Bool) × E`): H, S, T, T†, X, Z, CNOT, measure, alloc/free; unit costs | C2, QuantumFoundations `SubInstrument.relabel`, `frame` | 400 | none (illustration; the theorems quantify over all gate sets) |
| C8 (not planned) | `Quantum/Cost/Circuit.lean` | circuit DAG of depth `MD` with oracle boxes of depth `D_K` re-layered into a round program with `⌊MD/D_K⌋` rounds | C5 | 2000+ | |
| C9 (optional) | `Quantum/Cost/InPlace.lean` | an in-place `π`/`π⁻¹` box as two xor-queries (`|x⟩|0⟩ ↦ |0⟩|π x⟩` up to a free swap), per fixed `π` then averaged; `GateSecure` with box cost `G_f` gives `bound (2 G / G_f)` | C4, QRPM runtime per permutation | 500 | QRPM `permImpl` |

Order: C1, then C2; C3 and C4 in parallel (they need only the pinned theorems and can land now); C5 after DepthDesign's end theorems; C6 last. Register the new modules in the `Quantum` root import file as the other directories are. Total planned (C1 to C6): about 1,700 lines.

## 6. Risks

Large `q` in the parallel closed forms: at NIST's thresholds the gate translation gives `q = G/G_K` up to about `2^96` (MD = 2^40, `G = 2^117`; the largest point used is SPHINCS QROM Amy x2 at `q = 2^96.3`) with `d ≤ 2^28`; the sequential closed forms assume `q ≤ 2^64`. DepthDesign states its closed forms with `d ≤ q` and `qMax = 2^100` (QROM), `2^96` (XMSS QRPM), `2^84` (SPHINCS QRPM) (QROM fresh fractions are `2^-128` per cell whatever the database size; QRPM capacity terms are negligible in that range; classical caps do not involve `q`), and every computed point is inside its range (XMSS QRPM max `2^89.1`, SPHINCS QRPM max `2^78.7`). C6 therefore adds the hypothesis `G / GK ≤ qMax` to the instance theorems, discharged from `G·MD ≤ 2^157` and `MD ≥ 2^40` (`G ≤ 2^117`) and the instance's `GK`; above `q = 2^94` the XMSS QROM bound is vacuous anyway (`b² q/2^128 = 2^-93.9 q`). The QRPM `e` and `b` constants are taken from definitions by DepthDesign, not re-proved.

The `b√q` term: `b² q/2^128` is linear in `q` and gets no depth discount (DepthDesign: it is the honest expected adversary-recorded mass on trial cells revealed later, `q·2^34/2^128` for XMSS, plus Enc `q·2^-105`; depth cannot amplify it since the cells are hidden until revealed), so at a fixed AES budget it grows as MAXDEPTH shrinks and costs about 2 bits at MD = 2^40 (XMSS QROM, low-depth query). A smaller `b` needs a tighter accounting of those trial cells, not a depth argument.

Literature uncertainty: the comparison moves bit for bit with `log2(G_K·D_K)`: the in-place and low-depth Keccak circuits differ by 7.2 bits, and newer circuits (ePrint 2024/513, 2025/212) were not read. JNRV's AES numbers are from v1 (pre-correction); NIST 2022 adopts `2^157` regardless. Which convention (x1/2, x1, x2) is "the" cost of a query is a modelling choice; §1 gives the rigorous one (x1/2 for in-place QRPM boxes) and the like-for-like one (x2, matching JNRV's oracle with uncompute).

The modelling heuristic (§1 caveat) is not removable: no theorem can lower-bound Keccak circuit size; NIST's AES thresholds rest on the same assumption.

Depth bridge: formal depth is round depth (`δ` arbitrary); the circuit re-layering (C8) is a documented standard argument, not proved. NIST's MAXDEPTH metric also ignores width and qubit movement (DW-cost not addressed).

QRPM rows are much weaker: SPHINCS QRPM loses 19.5 bits (final `a = 2666`, dominated by the event term `√(72·(freshK + covPS)·2^128) = 2636`, i.e. the Half-event coverage price `2^16`); XMSS QRPM loses 5 to 8 bits with the low-depth query (`a = 20.5`). Only the QROM rows are near category 1.

Universe/type plumbing: `GateSet.L : LocalSig.{0, 0}` matches the games' `LocalSig.instruments.{0}`; operations of the instruments signature live in `Type 1`, so `interpretCmd` packs `⟨Γ.L.Outcome o, Γ.L.next o, Γ.interp o⟩ : InstrumentOp A` (outcomes in `Type 0`), which typechecks [INFERENCE]. `isChargeBound_interpret_iff` relies on `IsChargeBound.substitute`'s exact form (PolyFun `Bound/Substitution.lean:32`); if it only gives `→` with a scaling, prove `←` (not needed for the corollaries) or drop it.
