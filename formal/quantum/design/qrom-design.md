# leanXMSS and leanSPHINCS in the QROM (Keccak-256 as one random oracle): design

Scope: SUF-CMA of the statement's leanXMSS and leanSPHINCS when every Keccak-256 call (tweakable hash, chain step, leaf and node compression, message digest `H_msg`, PRFs, key and seed derivation) is one call of a single uniform random function `H` to 256 bits, which the adversary calls on superpositions and the signer calls classically. Design only: no Lean was edited or built. [INFERENCE] marks claims not checked in Lean; numbers were computed (Python), not proved. Reading prerequisites: [xmss-qrpm-design.md](xmss-qrpm-design.md) (§§1-9), [sphincs-qrpm-design.md](sphincs-qrpm-design.md), [qrpm-plan.md](qrpm-plan.md) (kernel traps apply unchanged).

## 0. Result

XMSS (`q` adversary `H` calls, `2^32` signing requests, `v = 172` verification calls):

```
√Pr ≤ √6·q·2^-64            (event bound: one 128-bit target per cell, Struct ∪ Enc)
     + 2·q·2^-64             (hidden-cell hybrid: hidden honest inputs carry a uniform 128-bit value)
     + √(q·2^-94 + q·2^-105) (recorded trial cells at the randomizer reveal, Enc costs of the grinding reads)
     + 2^-31                 (floor: worst-case re-grind conversion, 2·2^-128 per classical read, 2^65 reads)
     + (√6 + 2)·v·2^-64 + √(v·2^-128)   (verification reads, √-type; < 2^-54)
Pr ≤ ((4.5·q + 2^17.1·√q + 2^33.1) / 2^64)²  ≈  19.8·q²/2^128 = q²/2^123.7 for large q
```

SPHINCS (`q` adversary `H` calls, `N = 1,182,000,000` requests, `v ≈ 491`), with the `H_msg` pair regrouped into one cell (§3.4, "route B", free in the QROM):

```
√Pr ≤ √6·√(1 + ρ̄)·q·2^-64  (event bound: Struct, Enc 2^-128; Cov: full-digest price of the static stream, E price ≤ ρ̄·2^-128, ρ̄ = 1.4726)
     + 2·q·2^-64             (hidden-cell hybrid)
     + 2^8.7·√q·2^-64        (Enc and recorded trial costs, from the QRPM terms divided by √6)
     + 2^-31.6               (floor, as XMSS, 2^63.7 worst-case classical reads)
Pr ≤ ((5.86·q + 2^9·√q + 2^32.5) / 2^64)²  ≈  34.2·q²/2^128 = q²/2^122.9 for large q
```

| q | XMSS QROM | SPHINCS QROM | XMSS QRPM (pinned) | SPHINCS QRPM (pinned) | classical RPM (XMSS / SPHINCS) |
|---|---|---|---|---|---|
| 2^30 | 2^-59.8 (2^-63.7 without floor) | 2^-60.9 (2^-62.9 without floor) | 2^-54.3 | 2^-43.6 | 2^-97.0 / 2^-97.0 |
| 2^40 | 2^-43.6 | 2^-42.9 | 2^-38.3 | 2^-23.7 | 2^-87.0 / 2^-87.0 |
| 2^50 | 2^-23.7 | 2^-22.9 | 2^-18.4 | 2^-3.7 | 2^-77.0 / 2^-77.0 |
| `Pr ≤ 1/2` at | q = 2^61.3 | q = 2^61.0 | q = 2^58.7 | q = 2^51.4 | |

Reference: Grover on one 128-bit target succeeds with about `q²/2^128`, so `Pr ≤ 1/2` near `q = 2^63.5`. XMSS QROM is within 2.2 bits of it and SPHINCS QROM within 2.6 bits; the residual factors are the commutator constant `6` (Grover-optimal would be `4`) and the additive hybrid `2q`. The QROM `q` counts hash evaluations; a QRPM adversary with `q` permutation calls computes at most `q` hashes, so comparing at equal `q` is conservative for the QROM. Refinements, not planned: price concentration (`max(1, X)` with `X` concentrated at `ρ̄`) gives SPHINCS `(√6·√ρ̄ + 2)² = 24.7`, `q²/2^123.4`; expected instead of worst-case trial counts removes both floors.

Relation to route (1): these QROM theorems are exactly the second half of the indifferentiability route (Thm 7.22 gives a random oracle on padded byte strings; the SUF-CMA game is single-stage, so a QRPM adversary plus the simulator is a QROM adversary of this statement). The interface in §1 is the target of that composition.

## 1. The statement (slices F1, F2, X1, S1)

### 1.1 The random oracle's domain and the scheme instantiation

`H` must be a function on a finite type for VCVio's `qromSpec`/`qromEvalDistMap`, and the statement's `HashInput = List UInt8` is infinite. Every hash input of both schemes (keygen, signing, verification of any well-typed forgery) has at most 1072 bytes (WOTS leaf of leanSPHINCS; leanXMSS leaf 960; FORS roots 432; messages are 32 bytes). So the oracle is a random function on byte strings of length at most `maxLen = 1088` (eight Keccak blocks), encoded injectively into a finite additive group (needed by §4.1's embedding: the unused `k`, `k'` ports of the sponge framework take answers in it):

```lean
namespace Quantum.Qrom
def maxLen : ℕ := 1088
/-- Byte strings of at most `maxLen` bytes: the length and the bytes, zero-padded. A finite
additive group; the non-canonical points (nonzero padding) are never hashed by the schemes. -/
abbrev HashDomain := Fin (maxLen + 1) × (Fin maxLen → UInt8)
def encodeInput (l : HashInput) : Option HashDomain           -- `some` iff `l.length ≤ maxLen`
theorem encodeInput_injective : Function.Injective encodeInput  -- on `some` values
/-- The model's classical oracles: coins and the hash. -/
abbrev RomOracles := unifSpec + (HashDomain →ₒ HashOutput)
abbrev romSpec := qromSpec HashDomain HashOutput               -- one port, register `HashDomain × HashOutput`
/-- The hash as the schemes call it: one oracle query; longer inputs, never made, hash to `0`. -/
def hashQ (l : HashInput) : OracleComp RomOracles HashOutput :=
  match encodeInput l with | some x => query (Sum.inr x) | none => pure 0
```
`HashOutput = BitVec 256` with its `AddCommGroup` (the oracle adds `H x` mod 2^256; any finite abelian group is a valid QROM). If `Fintype (BitVec 256)` or kernel behaviour at `BitVec` is a problem, use `Fin 256 → ZMod 2` with an `Equiv` to `HashOutput` (same as the sponge's `X`).

Both statement schemes use `π` only through `keccakHash π` (leanXMSS: `th`, `thPair`, `schemeSeedOf`; leanSPHINCS: `addressedHash`, `messageDigestCall`, key derivation, `PRF_msg`), so a hash-parametric copy is faithful:

```lean
/-- leanXMSS over any hash `hash : HashInput → m HashOutput`: the statement's definitions that
mention `keccakHash π`, with `keccakHash π` replaced by `hash`; the shared `HashSig` combinators
(`walkChain`, `foldPath`, `buildTree`, `sequenceFin`) are reused unchanged. -/
def LeanXmssOver.sign (hash) … ; def LeanXmssOver.verify (hash) … ; def LeanXmssOver.keygenFromSeed (hash) …
structure SchemeOver (O : OracleSpec ι) (Seed PK SK Req Resp F : Type) where
  sampleSeed : ProbComp Seed
  generateKeys : Seed → OracleComp O (PK × SK)
  sign : SK → Req → OracleComp O Resp
  verify : PK → F → OracleComp O Bool
  winningCondition : QueryLog (Req →ₒ Resp) → F → Bool
def xmssOver (hash : HashInput → OracleComp O HashOutput) : SchemeOver O MasterSeed PublicKey SecretKey SigningRequest (Option Signature) Forgery
/-- **Fidelity**: with Keccak-256 over the statement's `π`, the copy is the statement's scheme. -/
theorem xmssOver_keccakHash : (xmssOver (keccakHash queryPermutation)).toScheme = LeanXmss.RandomPermutationModel.sufCmaScheme
theorem xmss_hashInputs_le_maxLen : every input `hashQ` receives from `xmssOver` has length ≤ maxLen
noncomputable def xmssRom := xmssOver hashQ        -- leanXMSS in the ROM
```
The fidelity theorem is `rfl` after unfolding (the bodies are syntactically the statement's with `keccakHash π` abstracted, `π` stays a variable, nothing is evaluated) [INFERENCE: if a definitional unfolding is slow, prove it by `simp only` on each definition and `funext`]. SPHINCS: `sphincsOver`, `sphincsOver_keccakHash`, `sphincs_hashInputs_le_maxLen`, `sphincsRom`. A forgery whose verification would hash an input longer than `maxLen` cannot exist (fixed-size types); the lemma is per call site.

Rejected alternative: a stateful fake permutation `π'` in a state monad with `keccakHash π' = H` (track absorbed blocks by tags in the capacity). It avoids the copy but the reader must audit the trick; the copy plus fidelity lemma is the auditable form.

### 1.2 The game (F2), the theorems, the classical sanity theorem (F4)

A generic quantum SUF-CMA game over the QROM, mirroring `Quantum.SufCma.Game` (same structure and names, namespace `Quantum.Qrom.SufCma`; the QRPM game is not migrated, since its chain is pinned on its exact definitional form; a later pure refactor can make both instances of one `GameOver`):

```lean
namespace Quantum.Qrom.SufCma
inductive AdvPort (Req : Type) | hash | sign (r : Req)
@[reducible] def advSpec : QuantumOracleSpec.{0, 0} where
  Port := AdvPort Req
  In | .hash => QReg.of (HashDomain × HashOutput) | .sign _ => QReg.of Unit
  Out | .hash => QReg.of (HashDomain × HashOutput) | .sign _ => QReg.of Unit
  Result | .hash => Unit | .sign _ => Resp
abbrev Adversary := PK → QComp (advSpec Req Resp) (QReg.of Unit) (QReg.of Unit) F
def hashCharge : AdvPort Req → ℕ | .hash => 1 | .sign _ => 0
def signCharge : AdvPort Req → ℕ | .hash => 0 | .sign _ => 1
/-- Coins by uniform coins, a hash query `x` by a basis call of the oracle port at `(x, 0)`. -/
noncomputable def romImpl (B : QReg) : QueryImpl RomOracles (QComp romSpec B B)
noncomputable def challenge (sch : SchemeOver RomOracles …) (sk : SK) : CommandSubstitution …  -- `.hash` ↦ same call; `.sign r` ↦ `(sch.sign sk r).toQuantumAt (romImpl _)`
noncomputable def game (sch) (S0 : Seed) (A : Adversary …) : QComp romSpec (QReg.of Unit) (QReg.of Unit) Bool
noncomputable def winProb [Fintype Seed] (sch) (A) : ℝ≥0∞ :=
  ∑ S0, Pr{let s ← sch.sampleSeed}[s = S0] * qromEvalDistMap .instruments (game sch S0 A) (SubState.basis ()) (fun _ p ↦ p.2.2) {true}
def QuantumStronglyUnforgeable [Fintype Seed] (sch) (limit : ℕ) (bound : ℕ → ℝ≥0∞) : Prop :=
  ∀ q A, (∀ pk, IFreeM.IsChargeBound (A pk) (cmdCharge hashCharge) q) →
    (∀ pk, IFreeM.IsChargeBound (A pk) (cmdCharge signCharge) limit) → winProb sch A ≤ bound q
```
End theorems (S11 of each scheme fixes the rational constants):
```lean
theorem Quantum.Qrom.Xmss.leanXmss_qrom_security : Qrom.SufCma.QuantumStronglyUnforgeable xmssRom lifetime xmssQromBound
theorem xmssQromBound_le (hq : q ≤ 2^64) : xmssQromBound q ≤ ENNReal.ofReal (((4.5 * q + 2^17.1 * √q + 2^33.1) / 2^64)^2)
theorem Quantum.Qrom.Sphincs.leanSphincs_qrom_security : Qrom.SufCma.QuantumStronglyUnforgeable sphincsRom signatureLimit sphincsQromBound
theorem sphincsQromBound_le (hq : q ≤ 2^64) : sphincsQromBound q ≤ ENNReal.ofReal (((5.86 * q + 2^9 * √q + 2^32.5) / 2^64)^2)
```
plus numeric corollaries at `q ≤ 2^30, 2^40, 2^50` as in the QRPM `BoundValue` files.

Classical sanity theorem. The statement has no ROM game, so F1 defines `forgeryGameOver O sch A`, the statement's `forgeryGame` body verbatim over `O`, with `forgeryGame scheme A = forgeryGameOver RandomPermutationOracles scheme.toOver A` by `rfl` (so the QROM game's classical counterpart is visibly the statement's game with `keccakHash π` replaced by a random oracle), and `runWithRandomOracle`: coins pass through, the `HashDomain` queries go to VCVio's lazily sampled `randomOracle`. Then (F4, mirroring `Quantum/SufCma/Classical.lean`):
```lean
theorem winProb_classicalAdversary (A : PK → OracleComp (RomOracles + (Req →ₒ Resp)) F) :
    winProb sch (classicalAdversary A) = Pr{let b ← runWithRandomOracle (forgeryGameOver RomOracles sch A)}[b = true]
```
`classicalAdversary` answers coins by `QComp.coinImpl`, hash queries by `QComp.callBasis .hash`, signing requests by their ports. Proof: `classicalOn_challenged`/`classicalOn_game` copied from `SufCma/Classical.lean` with `romImpl`; the model fact (F3) is "lazy random function with coins equals the uniform function": VCVio's `qromEvalDist₂_toQuantum_eq_randomOracle` does not cover coins ("Private randomness" in `Oracle/Classical.lean`), so F3 proves the eager/lazy lemma for `unifSpec + (HashDomain →ₒ HashOutput)` (induction on the algorithm from a cache, as `Quantum/Classical.lean`'s `evalDist_lazy_eq` for permutations, simpler: a fresh answer is uniform on all of `HashOutput`), and `classicalOn_romImpl` from `run_classicalQuery_branch_of_basis`.

## 2. Proof route

Literature routes (Hülsing-Rijneveld-Song PKC 2016; Bernstein et al., SPHINCS+, CCS 2019; Hülsing-Kudinov, Asiacrypt 2022) reduce to named tweakable-hash properties (PRF, SM-TCR, SM-PRE, SM-UD or SM-DSPR, ITSR) and bound each in the QROM by Grover-type arguments; multi-target attacks are defused by tweaks (one target per tweak). The direct route below covers the same ground in the existing framework's terms, which is what the code base already proves for the QRPM:

| Property | Here |
|---|---|
| SM-TCR / SM-PRE with distinct tweaks (chains, leaves, nodes, FORS) | Struct: one 128-bit target per cell's slot, fresh fraction `2^-128` whatever the number of targets (the tweak is in the cell's input) |
| target-sum / WOTS+C encoding collision | Enc: after selection, one 128-bit target per key's `msg`/`enc` slot |
| PRF, SM-UD / SM-DSPR (hidden chain values, `R0`, `R(M)`, `S`) | the runtime 1/2 hybrid: an adversary call costs 4 times its mass on hidden honest inputs, `≤ 2^-128` per call since the honest table is i.i.d. uniform (no DSPR needed) |
| ITSR (FORS) | Cov: a fresh `H_msg` cell whose full digest is covered by the static stream disclosures `S★` |

The tight multi-target compressed-oracle bounds (Chung-Fehr-Huang-Liao) appear as VCVio's commutator bound `‖[P, O]‖² ≤ 6·I`: the square root of the event weight grows by `√(6 ε)` per call, `ε` the instability (worst fresh flip fraction), which is `2^-128` for every cell here.

### 2.1 Chain of games (XMSS; SPHINCS identical in shape)

* G0: the game of §1.2, averaged over `H` (`qromEvalDistMap`).
* G1 (exact): leaf-reuse normalization (`Xmss/NoReuse` pattern, reuse requests answered `none`), top-layer and SPHINCS caches as in the QRPM designs.
* G2 (exact, F5): the adversary's program over `romSpec` relabelled to port `h` of `spongeSpec X Z` with `X := HashOutput`, `Z := HashDomain` (`liftH`), `qromEvalDistMap_eq_spongeEvalDistMap_liftH` (`k`, `k'` are never called, their average is trivial). From here the whole hardwired-runtime framework applies with no change.
* G3 = runtime 1 (exact, F7 + X3): lazy table. Positions `Pos` (XMSS: seed, parameter, PRF secrets, chain steps, leaves, nodes, `R0(l, e, M)`; SPHINCS: key derivation, PRF, `R(M)`, honest digest cells, chains, leaves, nodes, FORS secrets/leaves/nodes/roots), values `v : Pos → Y` i.i.d. uniform, cells `cell s v` (the honest input of `s`, a function of the values of `s`'s predecessors). Since `s ↦ cell s v` is injective for every `v` (domain separation by address, prefix and length, a deterministic lemma), averaging over uniform `H` equals averaging over uniform `v` of the run with the cells hardwired: `evalDistMap_hardwired_eq_avg_consistent` plus the fiber count `#{H consistent} = |Y|^(|HashDomain| - |Pos|)`. No bad set, no reparametrization stages: the QRPM's SchemeSplit, SeedStage, R0Stage, CoinStage, CoinPath, ReparamR0, PathBad, SrcBad, PathsDisjoint, TrialsOff and masked hybrids existed only because honest sponge paths can share capacity cells.
* G4 = runtime 2 (hybrid, X7/X8): only public cells hardwired, by program ports at disclosure; hidden values enter only through program ports (`realizeT` of a template program, `ViewBy`), reused from `Xmss/Hybrid/{Kraus, ViewBy, Disclose, Graded}` by instantiation.
* End (X10): event bound over runtime 2 including the verification reads (as `EventSqrt`), classification (X6), reads lemma (cell reads, `2v/|Y|`).

### 2.2 The events (X5, S7, F6)

QROM databases are partial functions `HashDomain → Option Y`; the hash of `x` in the run is the union view `(W x).getD (D x)`. No tails, no `Good`, no `Reaches`. Framework (F6):
```lean
/-- Cell targets: some recorded or hardwired cell `x` has its value in `tgt c x`, `c` the classical data. -/
def CellTargetBad (tgt : Hw × M → HashDomain → Set Y) : Set (HwReg Y HashDomain M) :=
  {s | ∃ x y, unionH s x = some y ∧ y ∈ tgt (s.2) x}
theorem upClosed_cellTargetBad ; theorem not_mem_cellTargetBad_empty (h : ∀ x, ¬ … hardwired at start)
theorem freshBound_cellTargetBad : fresh `h` fraction ≤ ⨆ x, |tgt c x| / |Y|; `k`, `k'` fractions 0
theorem programCost_cellTargetBad_eq_zero (hex : programming `x` with `v` puts `v ∉ tgt c' x`)  -- the exemption
```
XMSS target (`xmssTgtQ L Ex M x`), by `slotOf x` (X2, unique slot per input):
* Struct (chain, leaf, node slot `s`): `{y | trunc128 y = target L s}` unless `x = cell s v` and `s ∈ Ex` (hardwired honest input), `∅` then. Fraction `2^-128`.
* Enc (`msg l e` after selection `(cSel, ySel)`): `{y | trunc128 y = ySel}` unless `x = cSel`. Fraction `2^-128`.
SPHINCS adds FORS Struct slots and Cov (§3.4). Programming an honest cell flips nothing (the exemption covers exactly that cell and its value; every other cell's target is unchanged): program cost `0`, replacing the QRPM's ProgView, ProgSafe and KeyLazy.

### 2.3 Classification (X6, S7)

`win_imp_bad`: valid transcript, accepted verification whose reads agree with the union view, forgery not returned ⇒ `(D, W, M) ∈ Bad`. Same first-divergence argument as `Xmss/Classify.lean` with "path" replaced by "cell": the forged walk meets the honest chain, leaf or tree at a first cell whose input differs from the honest one (Struct, second preimage) or equals a hidden honest input, which runtime 2 has not hardwired (Struct, recorded fresh value hits the target); equal codewords give Enc; incomparability of distinct codewords (`Codeword.Valid`, reused) handles the rest. The QRPM hypotheses `HeldIn`, `absorbTail_congr`, multi-block exemption subtleties disappear (one cell per hash).

### 2.4 Hybrid masses (X8)

Kraus weight of runtime 1 minus runtime 2 at an adversary call `≤ 4·mass(query on hidden cells)` (`krausWeight_le_hidden`, reused). A hidden cell's input contains a hidden value: a 128-bit chain value, secret, `R0`, `R(M)`, child digest (mass `≤ 2^-128` by `sum_queryWeight_view_le`, one source coordinate per input since the slot is unique) or `S`, `SK.seed`, `SK.prf` (`2^-256`). Graded hybrid: `√P₁ ≤ √P₂ + √(4·q·q·κ) + √(classical masses)`, `κ = 2^-128 + 2^-256`, so `2q·2^-64`. Classical masses: trial reads read `msg`/`enc` slots, never table cells (deterministic, by address type): mass `0`, replacing the QRPM's HTrial, TrialSource and the crude `readCap` floor (`41·2^-34`); program and record ports `0`; verification reads `≤ v·2^-128`.

### 2.5 Classical read costs (X9, S10)

As in the QRPM (`ReadCost` refined √ form, `CostJoint` potential, `EncCost` codeword fraction `ρ_c = 2^-20.0045`, Persistence for re-grinds), but at one `h` read per trial (the QRPM read `k`, `k'`, `h` per block), no capacity-scale terms (`epsQ`, `kapS`, `kapR6`, `kapRR`, `recOffTau` vanish), and `q` adversary entries instead of `6q`:
* recorded trial mass at the first reveal: `4·2^32/2^128` per adversary entry, `q·2^-94` (QRPM `6q·2^-94`);
* Enc: `≈ q·2^-105` (QRPM `6q·2^-105`);
* re-grind conversion (`recConv`): `2·2^-128` per classical read over the worst-case count: XMSS `2^65` trial reads (`2^32` signatures, two layers, cap `2^32`), so `2^-62`; SPHINCS `2^63.7`, so `2^-63.3`. This is the floor; with survival-weighted (expected) trial counts it drops below `2^-75`.

## 3. SPHINCS specifics

### 3.1 What transfers
Slots and parse (`Sphincs/Keccak.lean`'s `Slot`, `slotOfOneBlock` logic on bytes), symbolic disclosures (`Sphincs/HonestTable/Disclosure.lean`: `Known`, `Public`), codewords (`Sphincs/Codeword.lean`), the coverage combinatorics and the certified expected price (`Sphincs/Coverage.lean`: `E price ≤ 1.4726·2^-128`, `halfCov_frac_hashOutput_le` no longer needed), Enc costs (`Sphincs/EncCost.lean`).

### 3.2 Hidden values and the stream
`R(M)` is a table position for every message (the inputs `SK.prf ‖ … ‖ M` are pairwise distinct, so the table stays i.i.d.; the QRPM's 2^288-inputs problem was capacity collisions). Honest digest cells (prefix `p = (R(M), PK.seed, PK.root, M)`) are hidden table positions programmed at the first signature of `M`. Their values are i.i.d. uniform, so the reindexing by first-request order is exact: the static stream `d_1, …, d_N` and `S★ := revealedSet (d_1..d_N)`, a superset of the real disclosures at every time, fixed from the start. This replaces `Sphincs/Assembly/Stream.lean` (2935 lines), `DigestStage`, `RStage`, `HiFix`, `HConflict` by one ViewBy instance plus the reindexing lemma [INFERENCE: ~1200 lines].

### 3.3 Verification and FORS
FORS Struct slots `forsLeaf`, `forsNode`, `forsRoots` (one honest input each), targets `2^-128`; the FORS key is the bottom WOTS+C message. `v = 2 + 24·11 + 1 + 3·66 + 26 = 491` hash calls.

### 3.4 Route B for free: regrouping `H_msg` (F8)
`D_i = H(p ‖ BE32(i))`, `i ∈ {0, 1}`, 84-byte inputs. In the QRPM the two calls are unrelated `h` cells, so Cov had to be the Half event (loss `2^16`). In the QROM regroup: `F : HashDomain → Y × Y` uniform, `H(x) = (F x).1` for `x` not of the form `p ‖ BE32(1)` with length 84, and `H(p ‖ BE32(1)) = (F (p ‖ BE32(0))).2`. Uniform `F` pushes forward to uniform `H` (equal fibers). One `H` call is one `F` call: a local relabelling `HashDomain × Bool ≃ HashDomain × Bool` routes `p ‖ 1` to `p ‖ 0` with a flag qubit, the unused answer component is prepared in the uniform superposition (invariant under addition, so the oracle acts on it as the identity), then unprepared. Per function the runs are equal (`run_regroup_eq`), so the laws are equal (`qromEvalDistMap_regroup`). With `F`, Cov is a one-cell event on the prefix cell: fresh fraction exactly `price(S★)`. With `ε = 2^-128 + price(S★)` (max ≤ sum, per-call instability) and Minkowski in `L²` over `S★` (`E[(A + B√ε)²] ≤ (A + B√(E ε))²`), the coefficient is `√6·√(1 + 1.4726) = 3.85`. Route A in the QROM, without F8, would give `√6·√(1 + 2^16·1.4726) + 2 = 763`, `q²/2^108.8`.

## 4. What carries over, simplifies, disappears

### 4.1 Reuse by instantiation (`X := HashOutput` or `HashOutput × HashOutput`, `Z := HashDomain`, port `h` only)
`Sponge/Oracle/Runtime` (compressed oracles, exactness), `Sponge/Oracle/Hardwired/*` (Runtime, Average, Event, Mixed, Potential, Read, ReadCost, Persistence, DecUniform, Classical, Reads where cell-level), `Sponge/Oracle/Event` (commutator certificate), `Xmss/Hybrid/{Kraus, ViewBy, Graded}` and the generic half of `Disclose` (`sum_queryWeight_view_le`, `avg_le_of_sum_le`), `Xmss/EncCost` and `Sphincs/{Codeword, Coverage, EncCost}` (pure codeword/coverage math), the symbolic `Known`/`Public` of both honest tables, `Xmss/NoReuse` (pattern), the template machinery (`realizeT`, record ports) as a pattern. Every one is stated for abstract `X`, `Z`; the `k`, `k'` databases stay empty and their fresh fractions are `0`.

### 4.2 Simplifies
Events (`TargetBad` over sponge tails ⇒ `CellTargetBad`), classification (no tails), honest table (slot values, exact lazy law), hybrid masses (`2^-128` per call, no `k'`/`h`/next-block cells, no mask, no bad fraction), costs (one read per trial, program cost 0, trial hybrid mass 0, no capacity terms), simulation factor `T = q` instead of `6q` (36 in probability on every `q²` term).

### 4.3 Disappears
`Decomposition`, `Sponge/{Database, Combinatorics, PermTail, Outputs, Bound, Target, Simulate, Keccak, Reads (path form)}`, `Xmss/Keccak`'s sponge view, all reparametrization stages and their bad fractions (SchemeSeed, SchemeSplit, Seed, SeedStage, R0Stage, CoinStage, CoinPath, Coins, CoinsHiding, Mismatch, GradedMasked masks, Reparam, ReparamR0, KeysReparam, MassSources, Masses(R0), PathBad, SrcBad, PathsDisjoint, TrialsOff, GoodTables, GameCongr), ProgView/ProgSafe/KeyLazy, HTrial/TrialSource, RecOffDecHit, CoinsEvent, and SPHINCS's DigestStage, RStage, ReparamFull/*, HConflict, HStaticFrac, CovBad's Half event, HmsgCovers*, ChgRev*, CandCharge.

## 5. Slice table

Directory `formal/quantum/Quantum/Qrom/`. Line counts are estimates; the QRPM chain is about 80k (XMSS) + 64k (SPHINCS) + 14k (sponge) lines, this plan about 49k.

| Slice | File(s) | Statements | Depends on | Lines |
|---|---|---|---|---|
| F1 | `Qrom/Model.lean` | `maxLen`, `HashDomain` (instances named), `encodeInput(_injective)`, `RomOracles`, `romSpec`, `hashQ`, `SchemeOver`, `Scheme.toOver`, `forgeryGameOver`, `forgeryGame_eq_over` (rfl), `runWithRandomOracle` | Statement, VCVio | 300 |
| F2 | `Qrom/SufCma/Game.lean` | §1.2 game, `lossless_game`, `isTotalQueryBound_game` (honest costs as hypotheses), `winProb_eq_uniform` | F1 | 380 |
| F3 | `Qrom/Classical.lean` | lazy = eager random function with coins, `ClassicalOn` for `romImpl`, `qromEvalDistMap_of_classicalOn` | F1, `Quantum/Classical` (generic part) | 450 |
| F4 | `Qrom/SufCma/Classical.lean` | `classicalAdversary`, `classicalOn_game`, `winProb_classicalAdversary` | F2, F3 | 300 |
| F5 | `Qrom/Embed.lean` | `liftH`, `qromEvalDistMap_eq_spongeEvalDistMap_liftH`, charge transfer, abbreviations for the hardwired register at `(Y, HashDomain)` | F1, Sponge/Oracle | 350 |
| F6 | `Qrom/CellEvent.lean` | `CellTargetBad`, up-closed, empty start, fresh bound, read/program flip counts per cell | F5, Hardwired | 350 |
| F7 | `Qrom/TableLaw.lean` | generic lazy table (`Pos`, `cell`, injectivity hypothesis), `qromEvalDistMap_eq_tableAvg` | F5, Hardwired/Average | 450 |
| F8 | `Qrom/Regroup.lean` | §3.4: `regroup`, uniform pushforward, `run_regroup_eq`, `qromEvalDistMap_regroup` | F1 | 650 |
| X1 | `Qrom/Xmss/Scheme.lean` | `xmssOver`, `xmssOver_keccakHash`, `xmss_hashInputs_le_maxLen`, `xmssRom` | F1 | 450 |
| X2 | `Qrom/Xmss/Slots.lean` | `slotOf : HashDomain → Option Slot` (reuse `Xmss.Slot`, address decoding), `cell`, `slotOf_cell`, `cell_injective` | X1 | 500 |
| X3 | `Qrom/Xmss/HonestTable.lean` | `Pos`, `QTable := Pos → HashOutput`, honest values, `honestEval` as cell reads, `disclosedBy` (reuse symbolic `Public`), table law instance | X2, F7 | 800 |
| X4 | `Qrom/Xmss/GameReads.lean`, `Runtime1.lean`, `NoReuse.lean` | game as read program, runtime 1, reuse refusal | X3, F2, F5 | 2000 |
| X5 | `Qrom/Xmss/Events.lean` | `xmssTgtQ`, `BadQ`, fresh `2^-128`, program cost 0, codeword read flips (reuse `EncCost`) | X2, F6 | 900 |
| X6 | `Qrom/Xmss/Classify.lean` | `win_imp_badQ` | X5, X3 | 800 |
| X7 | `Qrom/Xmss/Template.lean`, `GameT.lean` | runtime 2 template game, reveal/record ports, call invariants, `realizeT` congruence | X4 | 4500 |
| X8 | `Qrom/Xmss/Hybrid.lean` | ViewBy instance, masses `2^-128`, trial reads 0, verification `v·2^-128`, `sqrt_win_runtime1_le_qrom` | X7, Xmss/Hybrid | 1200 |
| X9 | `Qrom/Xmss/Costs/*.lean` | Enc per key, recorded trial mass `q·2^-94`, re-grind persistence, joint potential | X5, X7, Hardwired/ReadCost | 8000 |
| X10 | `Qrom/Xmss/End.lean` | event bound over gameR with verification reads (√ form), win decomposition, reads error | X6, X7, X9 | 2500 |
| X11 | `Qrom/Xmss/Security.lean`, `BoundValue.lean` | `xmssQromBound`, `leanXmss_qrom_security`, closed form, corollaries; pin axioms | all X | 1500 |
| S1 | `Qrom/Sphincs/Scheme.lean` | `sphincsOver`, fidelity, length lemma, `sphincsRom` | F1 | 800 |
| S2 | `Qrom/Sphincs/Slots.lean` | byte-level `slotOf` (reuse `Sphincs.Slot`), `cell`, injectivity, `H_msg` prefix parse | S1 | 700 |
| S3 | `Qrom/Sphincs/HonestTable.lean` | `Pos` (incl. `R(M)`, digest cells), values, `honestEval`, disclosures (reuse `Disclosure`) | S2, F7 | 1500 |
| S4 | `Qrom/Sphincs/Cov.lean` | regrouped register (`X := Y × Y`), `Cov` on prefix cells, fraction `= price`, Minkowski over `S★` | F8, F6, Sphincs/Coverage | 1200 |
| S5 | `Qrom/Sphincs/Stream.lean` | exact reindexing, `S★`, `revealed_subset_streamCover` | S3, X8 pattern | 1200 |
| S6 | `Qrom/Sphincs/GameReads.lean`, `Runtime1.lean` | as X4 (stateless signer, caches) | S3, F2 | 1800 |
| S7 | `Qrom/Sphincs/Events.lean`, `Classify.lean` | Struct (WOTS+C, FORS), Enc, Cov; `win_imp_badQ` | S2, S4, F6 | 1800 |
| S8 | `Qrom/Sphincs/Template.lean`, `GameT.lean` | runtime 2 template | S6 | 4000 |
| S9 | `Qrom/Sphincs/Hybrid.lean` | masses, ViewBy instance | S8, S5 | 1000 |
| S10 | `Qrom/Sphincs/Costs/*.lean` | Enc, counters, re-grinds (three layers) | S7, S8 | 6000 |
| S11 | `Qrom/Sphincs/End.lean`, `Security.lean`, `BoundValue.lean` | end theorem, closed form, corollaries | all S | 3000 |

Order: wave 1: F1 (small, first), then F3, F5, F6, F7, F8, X1, S1 in parallel; wave 2: F2, F4, X2, S2, S4 (math part); wave 3: X3, X5, S3, S5; wave 4: X4, X6, S6, S7; wave 5: X7, S8; wave 6: X8, X9, S9, S10; wave 7: X10, X11, S11. XMSS first end to end is the cheaper validation; SPHINCS slices S4/S5 can start early since they are mostly independent math.

## 6. Risks

* Embedding (F5): `HashDomain` as the sponge's `Z` needs `AddCommGroup` and `Fintype` instances on `Fin (maxLen + 1) × (Fin maxLen → UInt8)` and makes `Database HashOutput HashDomain` (unused `k` database) part of the register type; kernel traps as in qrpm-plan (never evaluate cards, named instances). Fallback: a single-function copy of the hardwired runtime (3-5k lines), which forfeits reuse of ReadCost/Persistence.
* Fidelity copies (X1, S1): definitional equality with the statement may need per-definition `funext`/`simp only` proofs; no evaluation risk since `π` stays abstract. Any future statement change must be mirrored (the fidelity theorem breaks loudly, which is the point).
* Costs (X9, S10) are the largest and least mechanical part, as in the QRPM: recorded trial cells, re-grinds under Persistence's decompressed-basis argument, codeword-recorded mass for unselected keys. The QROM removes the capacity and `k`/`k'` cases but not the core argument. The worst-case floor (`2^-62`) stays unless the trial count is survival-weighted.
* Regrouping (F8): routing with a flag qubit and preparing/unpreparing the uniform answer component inside `QComp` (local subinstruments); the per-function run equality must hold for adaptive programs with workspaces (state it per call like `additiveOracleRuntime_step_frame_congr`). Without F8 SPHINCS falls back to route A (`q²/2^108.8`).
* Stream exactness (S5): the reindexing must hold under adaptive requests; it rests on ViewBy (each honest digest coordinate untouched until its program call) and is the same argument as the QRPM's, minus capacity sharing.
* Minkowski over `S★` with `max(2^-128, price)`: the sum bound is rigorous; the concentration refinement (24.7 instead of 34.2) is optional.
* Domain cap: the statement models Keccak-256 as a random oracle on inputs of at most `maxLen = 1088` bytes; this is a modelling choice to make explicit in the docstring (the schemes never hash longer inputs). The indifferentiability route's random oracle must be restricted to the same domain for the composition.
* Query accounting: `hashCharge` charges one per `H` call regardless of input length; the comparison with the QRPM is conservative for the QROM, but the two `q` are different units and the report must say so.
