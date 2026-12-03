# leanSPHINCS against quantum adversaries, directly in the QRPM: design

Scope: SUF-CMA of leanSPHINCS (`formal/Statement/LeanSphincs.lean`, `Sphincs.RandomPermutationModel.sufCmaScheme`) for an adversary making `q` quantum forward/inverse calls to a uniform permutation of the Keccak state and at most `N = 1,182,000,000` classical signing requests, on the leanXMSS framework ([xmss-qrpm-design.md](xmss-qrpm-design.md), including §9). No Lean was edited. [INFERENCE] marks design claims not checked in Lean; numbers were computed (exact binomial sums), not proved.

## 0. Result and shape

```
√Pr[win] ≤ √6·T·√ε_slot            (event bound; ε_slot = max(2^-128, ε_cov))
         + 4q·2^-64 + 2√(N·T)·2^-64 (hidden-cell hybrid, N disclosure events)
         + √(3T)·2^-64              (selected WOTS+C grinding reads)
         + ν                        (reads, PermGood, capacity events: < 2^-200)
T = 6q,  ε_cov = 2^16·ρ·2^-128 (route A, provable now)  or  ρ·2^-128 (route B),  ρ = 1.859
```

| | coefficient of `q·2^-64` in `√Pr` | `Pr ≈` | `Pr ≤ 1/2` at |
|---|---|---|---|
| leanXMSS (design §0) | 18.7 | `350·q²/2^128` | `q = 2^59.7` |
| leanSPHINCS, route A (Half event) | `14.70·√ρ·2^8 + 4 = 5134` | `q²/2^103.3` | `q = 2^51.2` |
| leanSPHINCS, route B (joint digest) | `14.70·√ρ + 4 = 24.0` | `578·q²/2^128 = q²/2^118.8` | `q = 2^58.9` |

The dominant term is FORS coverage, a genuine attack (Grover over `(R*, M*)` for a digest whose 24 selected leaves are already disclosed, `≈ 2^63.7` iterations). All other events are 128-bit targets, as in leanXMSS. Route A loses `2^16` in probability (8 quantum bits) because the digest is two hash calls and the tree index's low 16 bits come from the second one (§2.4); route B removes it but needs a joint-oracle lemma that the per-cell QRPM database does not provide (§2.5). The classical bound is `(q + 2^19)·2^-127`.

## 1. What transfers from leanXMSS

### 1.1 Unchanged or small generalization

| leanXMSS module | leanSPHINCS use | Change |
|---|---|---|
| `Xmss/Game.lean` (S1) | same game; the signing port is indexed by `Message` instead of `SigningRequest`; winning condition from `sufCmaScheme` | Generalize over `Common.SufCma.Scheme Seed PK SK Req Resp Forgery` (both statements already are such instances): `AdvPort Req`, `challenge`, `game`, `winProb`, `QuantumStronglyUnforgeable` take the scheme; XMSS becomes one instance. Same for `Xmss/Classical.lean` (`classicalAdversary`, `winProb_classicalAdversary`). |
| `Xmss/Keccak.lean` (S2), lines 40-470 | `X`, `Z`, `bitsEquiv`, `keccakStateEquiv`, `spongeView`, `blocks`, `out256`, `keccakHash_eq_spongeHash`, `simulateQ_keccakHash`, `trunc128`, `card_fiber_trunc128`, `firstBlock`, `head?_absorbTail` | Scheme-free: move to a shared `Quantum/Sponge/KeccakView.lean`; the XMSS `Slot`/`slotOf` stay. |
| `Sponge/Target.lean` (S4) | Struct and Enc targets (one per slot) | Generalize to set-valued targets (`TargetSetBad`, §2.3); coverage needs a target *set* per tail. `TargetBad` becomes the singleton case. |
| `Sponge/Oracle/Hardwired/*` (S5) | runtime 1/2, `HwRead` (grinding), `HwProg` (disclosures), `eventWeight_spongeHardwiredRuntime_le`, `potential_hwReadKraus_le`, `potential_hwProgKraus_le`, `withReads_hardwired_le`, `evalDistMap_hardwired_eq_avg` | Unchanged; memory type `M` is the SPHINCS `Memory`. All program calls precede the final reads, so the fixed-`W` reads lemma applies. |
| `Xmss/Hybrid.lean` (S6) | runtime 1 vs 2; adversary `k`-calls at hidden blocks (`2^-128` mass), program calls (Cauchy-Schwarz over events), view lemma | Its Kraus-weight lemmas should be stated for an abstract hidden set and disclosure schedule; SPHINCS supplies its hidden positions, `Public`, and its own view lemma instance. |
| `Xmss/Classify.lean` (S7) | first-divergence classification | Generic pieces (`viewPerm`, `viewOut`, `OnPath`, `viewHash`, `reaches_of_onPath`, `absorbTail_congr`, `last_divergence`, payload injectivity) move to a shared `Quantum/Sig/View.lean`; `Codeword.*` restated for `Sphincs.TargetSum` (v = 64, w = 4 positions, T = 128). |
| `Xmss/HonestTable.lean` (S3) | pattern only | New table (FORS, three layers, per-message cells), same API names: `HonestTable`, `honestEval`, `honestEval_congr`, `honestInput`, `honestTail`, `target`, `Known`, `Public`, `disclosedBy`, `disclosures`. |

### 1.2 SPHINCS-specific

* **Stateless deterministic signer.** A request is a message; `R = PRF_msg(SK.prf, PK.seed, M')` makes the whole signature a function of `M`, so a repeated message repeats its signature and discloses nothing new (G1 cache). Each WOTS+C key signs one fixed message (bottom key at `idx`: the FORS key of instance `idx`; middle/top: the root below), selected once at the first request reaching it. Hence Enc is exactly leanXMSS's (one selected digest per key) and the "top cache" generalizes to all three layers.
* **Hypertree layers.** 3 layers of heights 8, 8, 10; keys `2^26 + 2^18 + 2^10 = 2^26.006`. Struct slots `chain l τ e i j` (step in the ADRS, payload 16 bytes), `leaf l τ e` (1072 bytes, 8 blocks), `node l τ z j`, `enc l τ e`. Fresh index (never-used key) and top layer as in leanXMSS §3.4, now for three layers.
* **WOTS+C counter grinding.** Counter `c = 0, 1, …` (public, unlike leanXMSS's hidden `R0` offset). Codeword probability `Pr[sum = 128] = 6.82·10^-5 = 2^-13.84`: expected `2^13.84` trials per key, `2^39.85` reads in all, worst case `2^58`. Trial inputs `PK.seed ‖ ADRS_enc ‖ M ‖ BE32(c)` are hidden until `M` (a hidden 128-bit FORS key or root) is disclosed, so the selected read has `p_c ≤ n_key(D)·2^-128` (no `2^32` factor). Non-selected trials are non-codewords: capacity-scale flips.
* **FORS.** `2^26` instances × 24 trees × (1024 secrets, 1024 leaves, 1023 nodes) + one `T_k` per instance (432 bytes, 4 blocks). Struct slots `forsLeaf idx κ s`, `forsNode idx κ z j`, `forsRoots idx`; one honest input each. Secrets are disclosed piecemeal: on average 17.6 signatures per instance, each opening one leaf per tree.
* **Two-call `H_msg`.** `D_i = H(R ‖ PK.seed ‖ PK.root ‖ M ‖ BE32(i))`, 84 bytes, one block each, untruncated. Digest bytes 0-31 are call 0, bytes 32-33 are call 1's bytes 0-1. Hence call 0 fixes the 240 FORS-leaf bits and the top 10 index bits (`hi`: low 2 bits of byte 30, byte 31; 6 bits ignored); call 1 fixes the low 16 index bits (`lo`: byte 32 = low tree-index byte, byte 33 = bottom leaf; 240 bits ignored). New slot `hmsg p i`, `p = (R, M)` with the key's `PK.seed`, `PK.root`. Length 84 is unique among scheme inputs (addressed: 64, 68, 80, 432, 1072; `PRF_msg` 93; expansion 44), so `slotOf` parses single-block tails by padding position; this also removes the classical "randomizer equals `PK.seed`" parse ambiguity.
* **`PRF_msg` and key expansion.** `SK.prf` (256-bit) and `SK.seed` are never public: S-cells, hidden mass `2^-256`. Each `R(M)` is a hidden 128-bit value until `M` is signed; the adversary's `H_msg` entries at `(R(M), M)` before that are hidden-cell guesses, which the hybrid charges (`2^-128` per entry).
* **Multi-block compressions.** WOTS leaf 8 blocks, FORS roots 4: `slotOf` reads the first block (`PK.seed ‖ ADRS` fits in it), `honestTail` is the Msponge tail, as leanXMSS's leaf.

## 2. FORS coverage as a database predicate

### 2.1 Classical objects

* `FORS.Concrete.Disclosures := Index → FTree → Finset FLeaf`; `Covered S (idx, s) := ∀ κ, s κ ∈ S idx κ` (`Scheme/DigestView.lean:472`), on `FullDigestView = Index × (FTree → FLeaf)`.
* `ForsPrice.CoverAll target disclosed` (`CoverPotential/Price.lean:29`): the same over a multiset of disclosed views; `CoverAll v ds ↔ Covered (revealedSet ds) v`. `price ds = landing · freshAvg witness` is the probability that a uniform fresh digest is covered (`landing = 1` at h26).
* `Classification/Win.lean:127`, `ForsCover`: a *cached, complete* digest of a non-signed `(M, R)` pair that is `Covered`. Classically a query of either call of a new pair presamples both (`Presample.lean`, `storeAll`), so a pair is one query.

### 2.2 Static coverage from a presampled digest stream

In runtime 2 the honest digest cells `H_msg(R(M_j), M_j)` are hidden table cells used only as coins of the program call at the first signature of `M_j`. Re-index these coins by fresh-request order: the challenger presamples `d_1, …, d_N` i.i.d. uniform `(call 0, call 1)` outputs and gives `d_j` to the `j`-th distinct message (exact: each coin is used once, at one program call, never read before) [INFERENCE, a corollary of the view lemma]. Let `S★ := revealedSet (fullDigestView ∘ d)`, the disclosures of all `N` presampled digests: a superset of the real disclosures at every time, fixed from the start, independent of the adversary.

So coverage becomes a **static** target set, like leanXMSS's Struct targets fixed by `L`; disclosures never add members, and the classical survival-weighted potentials (`LargeBudget/*`, `OneCoin*`) are not needed. Per fixed `S★` the adversary may even know `S★`; the event bound is uniform in the adversary. Averaging over `S★` uses Minkowski in `L²`: `E[(a + b√ε(S★))²] ≤ (a + b√(E ε(S★)))²`.

### 2.3 The predicate

```lean
/-- Framework (Sponge/Target.lean): a target set per tail. -/
def TargetSetBad (π) (out : X → Y) (tgt : List X → Set Y) : Set (Dbs X Z) :=
  {D | ¬ Good π D ∨ ∃ t y, y ∈ tgt t ∧ Reaches π D out t y}
theorem card_targetSetBad_updateH_le : … ≤ ⨆ t, card {x | out x ∈ tgt t}   -- one head-tail per fresh cell

/-- Half coverage of a call-0 output: some low index completes a covered digest. -/
def HalfCov (S : Disclosures) (y : HashOutput) : Prop :=
  ∃ lo : Fin (2^16), Covered S (joinIndex (hiOf y) lo, leavesOf y)

def sphincsTgt (L : HonestTable) (Ex : Set Slot) (M : Memory) (t : List X) : Set HashOutput :=
  match slotOf L.pk t with
  | some s@(.chain ..) | some s@(.leaf ..) | some s@(.node ..)
  | some s@(.forsLeaf ..) | some s@(.forsNode ..) | some s@(.forsRoots ..) =>
      if s ∈ Ex ∧ t = honestTail L s then ∅ else {y | some (truncateHash y) = target L s}  -- Struct
  | some (.enc l τ e) => match M.sel l τ e with                                                -- Enc
      | some (c, d) => if t = c then ∅ else {y | truncateHash y = d}
      | none => ∅
  | some (.hmsg p 0) => if p ∈ M.signedPairs then ∅ else {y | HalfCov M.stream.cover y}         -- Cov
  | _ => ∅

def sphincsBad L Ex M : Set (Dbs X Z) := TargetSetBad π out256 (sphincsTgt L Ex M) evaluated on `union W D`
```
`M.stream.cover = S★`. Up-closed (Struct/Enc as leanXMSS; Cov depends on one database path), misses the empty database. Honest pairs (hardwired at their signature) are excluded, as hardwired honest paths are in Struct.

### 2.4 Flip counts at leanSPHINCS parameters

Fresh `h` cell at a call-0 `H_msg` tail, rate `|X| = 2^1088`, `out256` fiber `2^832`, 6 ignored index bits:
```
#flips = 2^832 · 2^6 · #{(hi, s) | ∃ lo, Covered S (hi·2^16 + lo, s)} ≤ 2^838 · Σ_idx Π_κ |S idx κ|
ε_half(S) ≤ 2^-250 · Σ_idx Π_κ |S idx κ| = 2^16 · ε_full(S),   ε_full(S) := 2^-266 Σ_idx Π_κ |S idx κ| = price
```
With `m_idx ~ Bin(N, 2^-26)` (mean `λ = 17.61`) and uniform disclosed leaves:

| quantity | value |
|---|---|
| `E ε_full = E_m[(1 − (1 − 2^-10)^m)^24]` | `1.36·2^-128 = 2^-127.44` (computed; peak contribution at load `m = 34`) |
| certified classical baseline `ρ·2^-128` (`Certificates/H26.lean`, `rho_h26_b26 = 1.8586`) | `2^-127.11` [INFERENCE: `ρ` bounds `E price`; else certify anew] |
| `E ε_half` (route A, per call-0 query) | `≤ 2^16·ρ·2^-128 = 2^-111.1` (computed `2^-111.44`) |
| typical instance alone, `m = λ` | `(1 − (1 − 2^-10)^17.6)^24 = 2^-141` |
| max load over `2^26` instances | `≈ 47` (`2^26·Pr[m ≥ 45] = 2^1.2`, `2^26·Pr[m ≥ 50] = 2^-6.1`) |

Per fresh cell the slot is unique, so `ε_slot = max(2^-128, ε_cov)`, not the sum (this is also why the classical per-query cost `2^-127.44 + …` still fits in `2^-127`).

**Why `Half` and not the pair event.** The natural event, "both calls of a non-honest prefix are recorded and the digest is covered", is up-closed, but its flip fraction at the *second* call is not small: if call 0 is recorded second, the fraction is `2^-10 Σ_hi Π_κ |S_{(hi,lo)κ}|/2^10` maximized over `lo` (`≈ 2^-118.9`, a heavy-instance column); if call 1 is recorded second, it is `2^-16·#{lo | Covered}` for the already recorded call-0 value, which is `≥ 2^-16` on any database holding a half-covered call-0 entry. Such databases lie outside the pair event, so the supremum flip is `2^-16`, and the bound is vacuous. Adding "half-covered call-0 entry" to the event closes the hole and swallows the pair event (`Pair ⊆ Half`): `Bad_cov = Half`, flips only at call-0 cells, fraction `2^16·ε_full`. The alternative graded argument (amplitude into Pair `≤ Σ_j √(10·2^-16)·‖√N_half ψ_j‖`) gives `Pr ≲ q⁴ ε_full`, better only for `q < 2^9`.

Signing (program) steps flip nothing for Cov (`S★` is static; programming removes database content and adds excluded honest tails). Read ports touch only `enc` slots.

### 2.5 Route B: joint digest oracle

The true search cost is `q² ε_full`: nested amplitude amplification (Grover for a half-covered call 0 at `√(2^111)`, amplified `2^8` times for call 1) equals joint Grover at `√(2^127.4)`. A proof needs `G(p) = (D_0(p), D_1(p))` as one compressed cell, so that Cov is a one-cell predicate with fraction `ε_full`. In the QROM this is free: one `G` query implements one `H(p ‖ i)` query (XOR into component `i`, the other component's output register prepared in the uniform superposition, an XOR eigenstate), so the indifferentiability route (plan item 5, Thm 7.22) gives route B at `q' = q` plus the indifferentiability loss. In the direct QRPM, the two calls are `h` cells at capacities `z''_0 ≠ z''_1` determined by `k`, `k'` database values, with no structural link; a "paired single-block tail" lemma re-indexing `h` on the two `H_msg` tails of a prefix is open research [INFERENCE]. Recommendation: prove route A first; it reuses every leanXMSS module; record route B as the QROM-route comparison point, and as an optional framework lemma.

## 3. Bound and quantum bits

Terms (`T = 6q`, `N = 2^30.14`):

| term | source | value |
|---|---|---|
| `√6·T·√ε_slot` | Struct ∪ Enc ∪ Cov at `h`, `ε_slot = 2^16ρ·2^-128` (A) | `14.70·√ρ·2^8·q·2^-64 = 5130·q·2^-64` |
| same, route B | `ε_slot = ρ·2^-128` | `20.0·q·2^-64` |
| `k`, `k'`, `¬Good` | `freshBound_targetBad` counts, union `≤ 6q + 2^41` cells, honest hashing `≤ 2^64` permutations | `< 2^-150` relative |
| hybrid, adversary | `2q` `k`-calls, hidden 128-bit block mass | `4·q·2^-64` |
| hybrid, disclosures | `N` events, `Σ p_d ≤ T·2^-128` | `2√(6N)·√q·2^-64 = 2^17.36·√q·2^-64` |
| grinding reads | selected: `ε + p + 2√(εp)`, potential sums `≤ T·2^-128` each | `√(3T)·2^-64` |
| non-selected reads | `≤ 2^58` reads at `2^-219` | `< 2^-160` |
| reads, `PermGood` | as leanXMSS | `< 2^-200` |

Route A: `√Pr ≤ 5134·q·2^-64 + 2^17.4·√q·2^-64 + ν`, `Pr ≲ q²/2^103.3 + q^1.5/2^92.6 + q/2^93.3`; `Pr ≤ 1/2` at `q = 2^51.2`; at `q = 2^40`, `Pr ≈ 2^-23`. Route B: `Pr ≲ 578·q²/2^128`, `q = 2^58.9`, within one bit of leanXMSS's 59.7 (coverage costs `√ρ = 1.36` in the coefficient). The losses against an ideal `q² ε_full` are the simulation factor `(T/q)² = 36` and the `√6` of the commutator bound (shared with leanXMSS), plus `2^16` in route A.

## 4. Slice plan

Directory `formal/quantum/Quantum/Sphincs/`; lakefile `require lean-sphincs` (`../lean_sphincs`, for `FORS.Concrete.Covered`, `ForsPrice`, `TargetSum`-side lemmas, `Certificates/H26`, `FORS/Classification/*`). Framework generalizations P0 migrate leanXMSS callers (clean cutover), so they start after XMSS S6-S8 land; SP2, SP4a and SP6's FORS cases are new files and can start now. Order: P0 ∥ SP2 ∥ SP4a; then SP1, SP3, SP4b; then SP5, SP6; SP7 last.

**P0 framework (integrator-owned migrations).**
* `Quantum/SufCma/Game.lean`: Xmss/Game and Xmss/Classical generalized over `Common.SufCma.Scheme` with request type `Req`: `AdvPort Req`, `advSpec`, `Adversary`, `permCharge`, `signCharge`, `withSignLog`, `challenge sch sk`, `game sch S0 A`, `winProb`, `QuantumStronglyUnforgeable sch limit bound`, `isTotalQueryBound_game` (honest costs as hypotheses), `winProb_classicalAdversary`. XMSS keeps its names as instances.
* `Quantum/Sponge/KeccakView.lean`: the generic part of Xmss/Keccak (list in §1.1), moved verbatim.
* `Sponge/Target.lean`: `TargetSetBad`, `upClosed_targetSetBad`, `not_mem_targetSetBad_emptyDbs`, `card_targetSetBad_updateH_le` (`≤ ⨆ t, card (out⁻¹' tgt t)`), `…UpdateK_le`, `…UpdateK'_le` (unchanged counts: one target set per head-tail), `freshBound_targetSetBad`; `TargetBad π out tgt = TargetSetBad π out (fun t ↦ {y | tgt t = some y})`.
* `Quantum/Sig/View.lean`: the generic `Classify` pieces of §1.1.
* `Xmss/Hybrid.lean` lemmas stated over an abstract hidden-cell predicate and disclosure schedule (S6 owner, before SP5).

**SP1 `Sphincs/Game.lean`: statement.** `game := SufCma.game Sphincs.RandomPermutationModel.sufCmaScheme`, `Req = Message`, `signCharge` budget `signatureLimit`; `sphincsQrpmBound q`; `theorem leanSphincs_qrpm_security : QuantumStronglyUnforgeable … signatureLimit sphincsQrpmBound`. Honest costs `kc` (top tree `≈ 2^18.05`), `sc` (`≤ 2^33.6` with worst-case grinding), `vc = 879` permutation-level (re-derive from `Common/SphincsCost.lean`). Acceptance: builds, scheme functions unchanged.

**SP2 `Sphincs/Keccak.lean`: slots and digest bits.** `inductive Slot | chain l τ e i j | leaf l τ e | node l τ z j | enc l τ e | forsLeaf idx κ s | forsNode idx κ z j | forsRoots idx | hmsg (R : Randomizer) (M : Message) (i : DigestCall) | prf … | prfMsg | expand d`; `slotOf (pk : PublicKey) : List X → Option Slot` (single-block tails by padding position, multi-block by first block); `slotOf_addressedHashInput`, `slotOf_messageDigestCall`, per-slot injectivity of inputs. Digest bits: `hiOf : HashOutput → Fin 2^10`, `leavesOf : HashOutput → FTree → FLeaf`, `loOf : HashOutput → Fin 2^16`, `fullDigestView_truncate : fullDigestView (truncateMessageDigest d) = (joinIndex (hiOf (d 0)) (loOf (d 1)), leavesOf (d 0))` (from `DigestView.outputBit`, `digestSource`), `card_fiber_hiLeaves : card {y | (hiOf y, leavesOf y) = v} = 2^6`, `card_fiber_out256_trunc`. Acceptance: no `sorry`; `slotOf` total and parse lemmas proved for every honest input shape.

**SP3 `Sphincs/HonestTable.lean`: classical honest data.** `HonestTable` (keys, `π`, `SK.seed`); values as functions: `forsSecret`, `forsValue idx κ z j`, `forsKey idx`, `chainValue`, `treeValue`, `rootBelow`, `select l τ e` (least counter), `R M`, `digest M`, `signature M`; `honestEval` and `honestEval_congr` (as S3); `honestInput/honestTail/target : Slot → Option _` with `InTable`; `Pos`, `Known D`, `Public D` (FORS: a secret discloses its leaf cell; auth paths make the leaf-to-root cells public; all 24 roots make `forsRoots` public), `disclosedBy L M`, `disclosures_mono`. G1: `sign_eq_cached` (each WOTS key selected once; repeated message, same signature). Stream: `Memory.stream : Fin N → DigestCall → HashOutput`, `streamCover : Disclosures`, `revealed_subset_streamCover`.

**SP4 `Sphincs/Events.lean`: predicates and counts.**
* (a, start now, pure math) `HalfCov`, `card_halfCov_le : card {y | HalfCov S y} ≤ 2^6 · Σ_idx Π_κ (S idx κ).card`, `halfFrac_le : … / 2^256 ≤ 2^16 · price S`, `expected_price_le : E_{d ~ uniform^N} price (streamCover d) ≤ ρ / 2^128` (reuse `rho_h26_b26`, `Base/Poisson.lean`, `FairCoin`/`OneCoin` lemmas if they state it; else a new certificate).
* (b) `Memory` (`sel : Layer → TreeIndex → TreeLeafIndex → Option (HashInput × Digest)`, `signedPairs`, `stream`), `sphincsTgt`, `sphincsBad`, `upClosed_sphincsBad`, `bad_mono_program` (programming adds no member), `freshFrac_h_le : ≤ max (2^-128) (2^16·price S★)` with `(1 + 2^-150)`, read-port counts (`ε_c ≤ n_key·2^-128`, `p_c ≤ n_key·2^-128`), program-port counts (`¬Good` only).

**SP5 `Sphincs/Hybrid.lean`.** Instantiate P0's hybrid: hidden positions (FORS secrets/leaves/nodes/keys, chain values, leaves, nodes, roots, `R(M)`, honest `H_msg` cells, S-cells), `krausWeight_le_hidden` at `2^-128`, program events `≤ N`; the view lemma instance `hidden_uniform_given_public`; `stream_reindex` (§2.2, exact); `sqrt_win_runtime1_le : √P₁ ≤ √P₂ + 4q·2^-64 + 2√(N·6q·2^-128) + ν`.

**SP6 `Sphincs/Classify.lean`: deterministic core.** `win_imp_bad`: valid transcript, verification accepts, forgery not returned, verification values equal the union view, union good ⇒ `(D, W, M) ∈ sphincsBad`. Cases: (i) non-signed pair `(R*, M*)` whose digest is covered by the *real* disclosures ⇒ Cov (via `revealed_subset_streamCover`); (ii) uncovered tree `κ` ⇒ Struct at the first meeting `forsLeaf`/`forsNode` slot (hidden secret not hardwired, or different input); (iii) recovered FORS key ≠ honest ⇒ Struct at `forsRoots` or bottom WOTS; (iv) each layer: Enc at `enc l τ e` (equal codeword) or Struct on chains/leaf/nodes (codeword incomparability), XMSS-style; (v) honest pair reused with different signature ⇒ Struct. Reuse `Quantum/Sig/View`, `last_divergence`, classical `FORS/Classification/{Fors,RecoveredFors,Wots,Tree,Verifier}.lean` instantiated with the union view. No probability.

**SP7 `Sphincs/Security.lean`: assembly.** G0 → G1 (deterministic precomputation, caches) → G2 (`qrpmEvalDistMap_eq_simulate`, `honestEval`) → runtime 1 (`evalDistMap_hardwired_eq_avg`) → hybrid (SP5) → per-stream event bound (`eventWeight_spongeHardwiredRuntime_le` with SP4 counts, `potential_hwReadKraus_le`) → Minkowski average over the stream (`sqrt_expect_le`, new, small) → reads → `prob_not_permGood_le`; numeric `sphincsQrpmBound q = (5134·q·2^-64 + 2^17.4·√q·2^-64 + 2^-200)²` (final constants fixed here).

## 5. Risks

* **Stream re-indexing (SP5).** Exactness needs every honest `H_msg` coin used once and untouched before its program call, including when the adversary queried that cell (the program call discards the entry; the hybrid pays for it). It rests on the leanXMSS view lemma; the SPHINCS instance has `2^41`-scale disclosure schedules but the same structure.
* **Expectation certificate (SP4a).** `ρ` is the classical baseline for a fresh digest at full `N`; confirm it bounds `E price(S★)` for `N` i.i.d. uniform digests, not a survival-weighted variant. The exact value `1.36` would do (`Pr ≤ 1/2` moves by 0.2 bits).
* **Route B** stays open in the direct QRPM; without it leanSPHINCS is about 8 bits weaker than leanXMSS on the direct route, and the QROM route is the one expected to show `≈ 59` bits.
* **`slotOf` for 84-byte inputs.** Parsing must use the padding position; an `H_msg` input whose `R` equals `PK.seed` must not parse as an addressed input.

## Corrections from implemented slices

* SP2 (`Quantum/Sphincs/Keccak.lean`, committed): `Slot.prf` takes the statement's `KeygenDomain`; node and forsNode slots only for `DomainInRange` domains; digest maps `hiOf`, `loOf`, `leavesOf` stated against the statement's `digestIndex`/`digestForsLeaves` (no lean_sphincs `FullDigestView` lemma); `slotOf_messageDigestInput_self` closes the R = PK.seed risk. Never `rw [slotOfOneBlock]` (its equation lemma hits the recursion limit): `unfold` it.
* SP4a (`Quantum/Sphincs/Coverage.lean`, committed): the expected price is at most 1.4726 · 2^-128 (exact value 1.47256, not the design's 1.36); the classical certificate's ρ ≈ 1.8586 bounds it (`expectedPrice_le_rhoClassical`). Half-coverage flip fraction ≤ 2^16 · price with fibers 2^6 (`halfCov_frac_hashOutput_le`). `attribute [local irreducible] Fin.fintype` avoids the recursion limit on `mem_univ` over large `Fin` products. Route A's threshold therefore shifts by about +0.2 bits relative to the design's figure (`q ≈ 2^51` quantum bits stays).
