# Multi-user SUF-CMA for leanXMSS and leanSPHINCS (QROM first, then QRPM): design

Scope: define multi-user (multi-key) SUF-CMA games for the QROM and the QRPM, compare (a) the generic guessing reduction with (b) a tight bound from domain separation by the public parameter, rerun the QROM leanXMSS chain with `n` users with explicit constants, then leanSPHINCS and the QRPM analogue. Design only, no Lean edited. [INFERENCE] marks claims not checked against Lean code or by computation. Prerequisites: [qrom-design.md](qrom-design.md) (§1-§2), [qrpm-plan.md](qrpm-plan.md) (kernel traps apply unchanged). Notation: `n` users, `q` adversary calls of `H` (QROM) or of `φ`, `φ⁻¹` (QRPM), `Q_s` total signing requests, `L_u` per-user signing limit, `v` verification calls (XMSS `384`).

## 0. Result

leanXMSS in the QROM, `n ≤ 2^64` users, per-user limit `lifetime = 2^32`, total `Q_s ≤ 2^64` signing requests, `q ≤ 2^64` calls of `H` (route (b), with the top-layer memo of §3.5): `Pr_mu ≤ n²/2^128 + ((4.45·q + 0.61·2^17·√q + 2^9) / 2^64)²`. The `q`-coefficient `4.45 = √6 + 2` and the `√q`-coefficient are the single-user ones (the `√q` term grows from `0.523·2^17` to at most `0.6·2^17` at `Q_s = 2^64`); nothing depends on `n` or `Q_s` except the collision term `n²/2^128` (two public parameters equal; `2^-64` at `n = 2^32`, `2^-48` at `n = 2^40`). `Pr_mu ≤ 1/2` at `q = 2^61.35` for every `n ≤ 2^60` and `Q_s ≤ 2^64`, the single-user threshold (computed for the exact formula with `n ≤ 2^48`). For `n = 1` this improves the pinned single-user bound (constant `0.709·2^33` becomes `2^9`), because the memo removes the re-grind reads that set the single-user floor.

Without the memo the tight route still has no factor `n`, but the inherited per-read re-grind charge gives the floor `√Pr ≥ 0.71·2^17·√Q_s / 2^64`, that is `Pr ≈ Q_s·2^-95`: `2^-63` at `Q_s = 2^32`, `2^-43` at `2^52`, `2^-31` at `2^64`.

Route (a), the generic guessing reduction `Pr_mu ≤ n · Pr_su(q + (n-1)·kg + Q_s·sg)`, is vacuous for the parameters of interest: the reduction must hash for the other users, `kg = 2^23.87` calls per key generation and `sg = 2^33.0` worst-case calls per signature (`2^25.5` expected), so already `n = 16`, `Q_s = 2^32` gives `Pr_mu ≥ 1` in the worst-case count (`2^-4.7` with expected counts) where route (b) gives `2^-62.6` at `q = 2^30`.

leanSPHINCS in the QROM: same structure (domain separation by `PK.seed`), no factor `n`, with one genuine multi-user effect: the FORS coverage price of the worst user, `ρ̄_n = E max_{i<n} price_i` in units of `2^-128`, replaces the single-user mean `ρ̄ = 1.4726`; the adversary sees all public signatures and can grind against the worst-covered user, so this term matches an attack. Certified numerically (§6.3, soft-max Chernoff bound): `ρ̄_n ≤ 2.26` (`n = 2^10`), `10.7` (`2^20`), `115` (`2^32`), `486` (`2^40`), `1780` (`2^48`); an attack-side estimate (the worst user's largest index alone) gives `1.83`, `5.5`, `47.7`, `190`, `674`, so the certified values are within a factor `2.6`. The bound is `Pr_mu ≤ n²/2^128 + (((√6·√(1+ρ̄_n) + 2)·q + 257.3·√q + c_S) / 2^64)²`: `q`-coefficient `5.85` (`n = 1`), `6.42` (`2^10`), `10.4` (`2^20`), `28.4` (`2^32`), `56.1` (`2^40`); `Pr_mu ≤ 1/2` at `q = 2^60.95`, `2^60.82`, `2^60.13`, `2^58.67`, `2^57.69`. `c_S ≈ 2^11` after the two refinements of §4 (memo of the upper hypertree layers, reads of non-table cells at mass 0), and `c_S = 1.818·2^32·√(Q_s/signatureLimit)` without them (`Pr` floor `2^-30.4` at `Q_s = 2^62`).

QRPM: the per-call terms (`advTerm`, the sponge part of `hybTerm`) are unchanged under distinct public parameters, the bad fractions grow linearly in `n` (`n·2^-168` plus `n²/2^129`), but two families of pinned constants grow with the total classical work `T ≈ 2^34.7·Q_s`: the per-read trial charges (`readCap`, floors `∝ √Q_s`: `Pr` floor `≈ Q_s·2^-87.6`) and the capacity potentials (`kapS`, `kapR6 ∝ T^2.5/2^256`, valid as pinned only up to `T ≈ 2^69`, that is `Q_s ≲ 2^34`). A direct QRPM multi-user theorem at NIST's `Q_s = 2^64` therefore needs two re-proofs (§5); the recommended QRPM route is the QROM theorem composed with indifferentiability.

## 1. The games (slices M1, M2, M3)

New sibling files, the pinned single-user games stay untouched (the pinned chains depend on their definitional form). The challenger and the signer are the single-user ones (`romImpl`, `signTree`, `permImpl`); only the ports, the key vector, the per-user transcript and the forged user index are new.

```lean
namespace Quantum.Qrom.SufCma.Multi
open Quantum.Qrom.SufCma (romImpl signTree SignLog)

/-- The adversary's ports: the random function, and one signing port per user and request. -/
inductive MuPort (n : ℕ) (Req : Type) where
  | hash
  | sign (i : Fin n) (r : Req)

@[reducible] def muAdvSpec (n : ℕ) (Req Resp : Type) : QuantumOracleSpec.{0, 0} where
  Port := MuPort n Req
  In | .hash => QReg.of (HashDomain × HashOutput) | .sign .. => QReg.of Unit
  Out | .hash => QReg.of (HashDomain × HashOutput) | .sign .. => QReg.of Unit
  Result | .hash => Unit | .sign .. => Resp

/-- A multi-user adversary: from all public keys, a program returning a user and a forgery. -/
abbrev MuAdversary (n : ℕ) (PK Req Resp F : Type) :=
  (Fin n → PK) → QComp (muAdvSpec n Req Resp) (QReg.of Unit) (QReg.of Unit) (Fin n × F)

def hashCharge : MuPort n Req → ℕ | .hash => 1 | .sign .. => 0
def signCharge : MuPort n Req → ℕ | .hash => 0 | .sign .. => 1
def signChargeAt (i : Fin n) : MuPort n Req → ℕ | .sign j _ => if j = i then 1 else 0 | .hash => 0
def cmdCharge (c : MuPort n Req → ℕ) (A : QReg) : QuantumComp.Cmd L (muAdvSpec n Req Resp) A → ℕ

/-- The transcript of all users; `user log i` is user `i`'s requests and answers, in order. -/
abbrev MuSignLog (n : ℕ) (Req Resp : Type) := QueryLog ((Fin n × Req) →ₒ Resp)
def MuSignLog.user (log : MuSignLog n Req Resp) (i : Fin n) : SignLog Req Resp
def withMuSignLog (x : QuantumComp₂ L (muAdvSpec n Req Resp) A B α) :
    QuantumComp₂ L (muAdvSpec n Req Resp) A B (α × MuSignLog n Req Resp)   -- `logSigns` pattern

/-- Key generation of users `0, …, n-1` in index order. -/
def generateAll (sch : SchemeOver O Seed PK SK Req Resp F) :
    (n : ℕ) → (Fin n → Seed) → OracleComp O (Fin n → PK × SK)
  | 0, _ => pure Fin.elim0
  | n + 1, S0 => do let k ← sch.generateKeys (S0 0); let ks ← generateAll sch n (S0 ∘ Fin.succ); pure (Fin.cons k ks)

/-- `.hash` stays, `.sign i r` is answered by `signTree sch (sks i) r`. -/
noncomputable def muChallenge (sks : Fin n → SK) : CommandSubstitution … 
noncomputable def muChallenged (sks : Fin n → SK) (x : QComp (muAdvSpec n Req Resp) A B α) : QComp romSpec A B α

noncomputable def muGame (S0 : Fin n → Seed) (A : MuAdversary n PK Req Resp F) :
    QComp romSpec (QReg.of Unit) (QReg.of Unit) Bool :=
  ((generateAll sch n S0).toQuantumAt (romImpl _)).bind fun keys ↦
    (muChallenged sch (fun i ↦ (keys i).2) (withMuSignLog (A fun i ↦ (keys i).1))).bind fun run ↦
      ((sch.verify (keys run.1.1).1 run.1.2).toQuantumAt (romImpl _)).bind fun ok ↦
        QuantumComp₂.pure (sch.winningCondition (run.2.user run.1.1) run.1.2 && ok)

noncomputable def muWinProb [Fintype Seed] (n : ℕ) (A : MuAdversary n PK Req Resp F) : ℝ≥0∞ :=
  ∑ S0 : Fin n → Seed, (∏ i, Pr{let s ← sch.sampleSeed}[s = S0 i]) *
    qromEvalDistMap .instruments (muGame sch S0 A) (SubState.basis ()) (fun _ p ↦ p.2.2) {true}

/-- **Multi-user SUF-CMA in the QROM**: at most `q` calls of `H`, at most `perUser` requests to each
user and at most `total` requests overall on every path; the forgery may target any user. -/
def MuQuantumStronglyUnforgeable [Fintype Seed] (n perUser total : ℕ) (bound : ℕ → ℝ≥0∞) : Prop :=
  ∀ q (A : MuAdversary n PK Req Resp F),
    (∀ pks, IFreeM.IsChargeBound (A pks) (cmdCharge hashCharge) q) →
    (∀ pks i, IFreeM.IsChargeBound (A pks) (cmdCharge (signChargeAt i)) perUser) →
    (∀ pks, IFreeM.IsChargeBound (A pks) (cmdCharge signCharge) total) →
    muWinProb sch n A ≤ bound q
```

Accompanying lemmas (M1): `lossless_muGame`, `isTotalQueryBound_muChallenged` (`q + sc · total`), `muWinProb_eq_uniform` (seeds i.i.d. uniform: `muWinProb = c^n · ∑ S0, …`), `isChargeBound_withMuSignLog`. Sanity (M3): `muQuantumStronglyUnforgeable_one_iff : MuQuantumStronglyUnforgeable sch 1 limit limit bound ↔ QuantumStronglyUnforgeable sch limit bound` (relabel ports `.sign 0 r ↔ .sign r`, `generateAll sch 1 S0 = (fun k ↦ fun _ ↦ k) <$> sch.generateKeys (S0 0)`, the forged index is `0`). The QRPM game (M2, `Quantum/SufCma/MultiGame.lean`, namespace `Quantum.SufCma.Multi`) is the same with `.perm p` ports on `S × S`, `permImpl e`, `qrpmEvalDistMap`, over the statement's `Common.SufCma.Scheme`.

The per-user limit is part of the definition because leanSPHINCS needs it (its FORS coverage price depends on the signatures per key, §4); for leanXMSS it is `lifetime` and is implied by leaf-reuse refusal. The total limit `total` is NIST's bound on signing queries (`2^64`, Call for Proposals §4.A.4), here across all users.

## 2. Route (a): the generic guessing reduction

Statement (slice G, optional, not recommended): `muWinProb sch n A ≤ n * winProb sch (guessAdv sch A)` with `guessAdv` a single-user adversary that samples `i★ ← Fin n` by coins, generates the other `n - 1` keys from fresh seeds with classical calls of its hash port (`QComp.callBasis .hash`, as `classicalAdversary` in `Qrom/SufCma/Classical.lean`), embeds the challenge key at `i★`, answers `.sign j r` for `j ≠ i★` with the scheme's signer through classical hash calls, forwards `.sign i★ r`, and outputs the forgery when `run.1.1 = i★`. Budgets: `q_B = q + (n-1)·kg + total·sg` hash calls, `perUser` signing requests. Proof: the keys are i.i.d. and `i★` is independent of `A`'s view, so `Pr[B wins] = Pr_mu / n` [standard; formal effort about 1500 lines: an adversary-side simulation of the scheme by classical calls, `ClassicalOn` reasoning from F3/F4].

Costs for leanXMSS (computed from the statement, QROM call count): key generation is the top tree, `2^16·(58·4 + 1) + (2^16 - 1) + 2 = 2^23.87` calls (`kg`); a signature computes the bottom path, the bottom root and the top path (three trees, `3·2^23.87`), the chains, and two randomizer searches of at most `2^32` attempts each: `sg = 2^33.01` worst case, `2^25.52` with the expected search length `1/ρ_c = 2^20`. (The estimate `2^40` in the brief is the work of all `2^16` bottom trees of a key's lifetime, `2^16·2^23.87`; the conclusion is the same.) Since `IsChargeBound` is per path, the formal reduction must use the worst case.

Numbers (`Pr_a = min(1, n·xmssQromBound(q_B))`, pinned single-user formula): `n = 2`, `Q_s = 2^20`: `2^-16.7` worst case (`2^-31.6` expected) at any `q ≤ 2^40`, against `2^-62.6` (`q = 2^30`) and `2^-43.7` (`q = 2^40`) for route (b); `n = 2^4`, `Q_s = 2^32`: `≥ 1` worst case, `2^-4.7` expected; `n ≥ 2^20`: `≥ 1` in all cases. The loss has two sources: the factor `n`, and the honest work of the other users charged as adversary queries (squared in the bound). Route (a) is useful only as a sanity theorem; the design does not schedule it.

## 3. Route (b): the tight QROM leanXMSS chain with `n` users

### 3.1 Domain separation in leanXMSS (from `Qrom/Xmss/Slots.lean`)

Every input leanXMSS hashes is `slotInput P s d`: for the slots `chain`, `leaf`, `node`, `msg`, `prf`, `rnd` it is `thInput P fields payload`, whose bytes `0..15` are the public parameter `P : BitVec 128`; the exceptions are the scheme seed `.seed` (`seedTag ++ S0`, 40 bytes, `S0 : MasterSeed = BitVec 256`) and the parameter derivation `.param` (`thInput 0 (keygenDomainFields .parameter) S`, `S` the 256-bit scheme seed). `slotOf` reads the slot from the bytes, independent of `P`; `cell_injective P` gives injectivity under one `P`. Hence (new lemma `cellN_injective_of`, slice X-mu1): if the `P_i` are pairwise distinct, the `S0_i` pairwise distinct and the scheme seeds `S_i` pairwise distinct, then `cell P_i s d = cell P_j s' d'` implies `(i, s, d) = (j, s', d')`. Proof: equal cells have equal slots (`slotOf_cell`); for `.seed` the payloads are `S0_i = S0_j`, so `i = j`; for `.param` the payloads are `S_i = S_j`, so `i = j`; otherwise bytes `0..15` give `P_i = P_j` (`prefixOf_cell : sliceBits (decodeInput (cell P s d)) 0 128 = P`, from `inputBit_thInput_prefix`), so `i = j`, and `cell_injective P_i` finishes. No other cross-user collision is possible: distinct slots never share a cell.

### 3.2 The table law on a good set (slice M4, new math)

The single-user law (`Qrom/TableLaw.lean`, `qromEvalDistMap_eq_tableAvg`) needs `inj : ∀ v, Injective (cell · v)`, false for `n` users (two users may draw equal parameters). Generalization: `LazyTableOn Pos D Y` with a predicate `good : (Pos → Y) → Prop` and `inj : ∀ v, good v → Injective (cell · v)`; `cell`, `pre`, `wf`, `dep` as before, so `tab H` is still defined for every `H` (well-founded recursion, no injectivity).

Theorem (`tableAvg_good`): with `run H := (additiveOracleRuntime H).evalDistMap I x ρ` and `R1 v := (spongeHardwiredReadRuntime Y D (hwOf v) m₀).evalDistMap I (liftH x).liftOrdinary ρ`, for every `g : (Pos → Y) → (Σ u, W u) → β`, `∑ H, |D → Y|⁻¹ • (if good (tab H) then run H (g (tab H)) else 0) = ∑ v, |Pos → Y|⁻¹ • (if good v then R1 v (g v) else 0)`; and (`prob_not_good_tab`) `|D → Y|⁻¹ · #{H | ¬good (tab H)} = |Pos → Y|⁻¹ · #{v | ¬good v}`.

Proof. The single-user bijection `tableEquiv : (v, H) ↦ (fill v v H, H ∘ (cell · v))`, inverse `(H', u) ↦ (tab H', fill (tab H') u H')`, uses injectivity only at the table `v` it acts on: `tab (fill v v H) = v` needs `fill_cell` at `v` (injective cells of `v`), and `fill v (H ∘ cell · v) (fill v v H) = H` likewise. Restricted to `G × (D → Y)` and `{H' | good (tab H')} × (Pos → Y)` the two maps are inverse bijections. Counting: `|G| · |Y|^|D| = #{H' | tab H' ∈ G} · |Y|^|Pos|`, so `Pr_H[tab H ∈ G] = |G| / |Y|^|Pos| = Pr_v[v ∈ G]`, which is `prob_not_good_tab`. For the law: `R1 v (g v) = |D → Y|⁻¹ ∑ H, run (fill v v H) (g v)` (`evalDistMap_hardwired_liftH`, unchanged); summing over `v ∈ G` and reindexing by the restricted bijection, `∑_{v ∈ G} ∑_H run (fill v v H) (g v) = ∑_{(H', u), tab H' ∈ G} run H' (g (tab H')) = |Pos → Y| · ∑_{H', tab H' ∈ G} run H' (g (tab H'))`, the pinned `sum_sum_fill` algebra restricted to `G`. The win event splits as `win ≤ [good (tab H)] · win + [¬good (tab H)]`, the second term at most its mass since the game is lossless.

Consequence: `muWinProb ≤ Pr_{S0, v}[¬good] + E_{S0, v}[1_good(v) · p1(v)]`, `p1(v)` runtime 1's win with the cells of `v` hardwired, defined for every `v` (`hwOf v` exists for non-injective `v`; it is only not equal to the real game there). Numerically checked (§6.2) on toy tables with chained derivations (seed, parameter, chain, step per user): `Pr_H[¬good(tab H)] = Pr_v[¬good v]` and `E_H[1_good g(tab H)] = E_v[1_good g(v)]` hold exactly.

### 3.3 The collision term

`good := InjCells ∧ PDistinct`, `PDistinct v := Function.Injective (fun i ↦ trunc128 (v (i, .param)))`. By §3.1, `PDistinct ∧ SeedsDistinct S0 ∧ SchemeSeedsDistinct v → InjCells`. Union bound over pairs: `Pr[¬good] ≤ C(n,2)·(2^-128 + 2^-256 + 2^-256)` (`P` is the 128-bit truncation of a uniform 256-bit value, `S0` and `S` are uniform 256-bit values). In the real game the same bound holds for `Pr_H[¬good (tab H)]` by `prob_not_good_tab`. The downstream steps weight only by `1_PDistinct` (`1_good ≤ 1_PDistinct`), a function of public values.

### 3.4 Owners and multiplicity (slice M5)

`ownerOf (P : Fin n → PublicParameter) (x : HashDomain) : Option (Fin n)`: the user whose `P_i` is `x`'s bytes `0..15`, when `slotOf x` is a `P`-prefixed slot (under `PDistinct` at most one; defined in general as the least such `i`, `Fin.find`). `mult P := max_p #{i | P_i = p}`, `mult P = 1 ↔ PDistinct P`, `E_P[mult P] ≤ 1 + C(n,2)·2^-128` (`mult P ≤ 1 + #{i < j | P_i = P_j}`). Every per-cell argument of the single-user chain (fresh fractions, hidden sources, trial cells naming their search, Enc selections) becomes a per-owner argument; under `PDistinct` the constants are the single-user ones.

### 3.5 The top-layer memo (slice X-mu2, new game hop, exact)

The single-user floor `0.709·2^33·2^-64` (and its multi-user growth `∝ √Q_s`) comes from the re-grind charges `selPre ≤ 2^-128·K` (`RegrindSel.selPre_le_small`) and `recSPre ≤ 2^-128·K` (`Regrind.recSPre_le`): every classical trial read of an already selected key costs `2^-128` per unit of trace, and the Lean bound counts all `K = clsCapQ ≈ 2^65` classical calls. A selected key is read again only when a search is repeated: the signer (`signWithSchemeSeed`) re-runs the top key's randomizer search for the same bottom root at every signature in that bottom tree (`2^16` signatures per top key). Bottom keys are searched once (leaf-reuse refusal).

Game hop G0 → G0m: the challenger keeps a memo `topKey ↦ Option LayerSignature` per user and, at a request whose top key is already in the memo, computes only the bottom layer and reuses the memo's top layer (a top failure is memoized as `none`; a bottom failure computes nothing for the top, as the statement's signer). Exactness per `H`: for a fixed `H` the signer is a deterministic function of `(sk, request)` (`simulateQ` with `H`; leanXMSS signing uses no coins), the bottom root depends only on the top key (`treeNode π P bottomLayer seed layerHeight topKey`), so the memoized answer equals the recomputed one; and a classical algorithm run by `toQuantumAt (romImpl B)` in `additiveOracleRuntime H` returns its `simulateQ` value and leaves the other registers unchanged (Qrom/Classical's `ClassicalOn` for `romImpl`). Induction on the adversary's program with the invariant "the memo holds the true top signatures under `H`" gives `(additiveOracleRuntime H).evalDistMap (muChallengedMemo sks ∅ x) = (additiveOracleRuntime H).evalDistMap (muChallenged sks x)` for every `H`, hence equal `qromEvalDistMap`. The memo is threaded by recursion on the program (the `logSigns` pattern with a state instead of a log), not by `CommandSubstitution` (stateless). Budgets only drop.

After the memo every key `(i, layer, e)` is searched at most once, so no trial read meets a selected key: `selPreN = recSPreN = 0` (lemma `noSelectedRead`: the template's memory never holds a selection for the key of a trial read; it replaces the modules `Regrind*`, `RegrindSel`). The classical calls: `K_N ≤ n + (2^32 + 5 + 2·191)·Q_s + 2^32·min(Q_s, n·2^16) + 384 ≤ 2^98` for `Q_s ≤ 2^64` (`191 = layerProgCap`, one public-key reveal per user, at most one top search per top key).

### 3.6 The hybrid (slice X-mu6)

Runtime 1 hardwires all users' cells, runtime 2 only the disclosed ones (`realizeT`, `ViewBy`, `Xmss/Hybrid/{Kraus, ViewBy, Graded, GradedMasked}` reused). Sources of a hidden cell `z` (`cellSrcN`): for a `P`-prefixed slot, the single-user source of user `ownerOf P z` (one 128-bit coordinate, `2^-128`, or a 256-bit secret, `2^-256`); for `.seed`, the coordinates `S0_i` of all users (`n·2^-256`); for `.param`, the scheme seeds `S_i` of all users (`n·2^-256`). So `sum_cellSrcN_le : ∑ sources ≤ κ_N := 2^-128 + n·2^-256` on `PDistinct` tables. The weight `1_PDistinct` is handled by the masked graded hybrid (`uavg_win_runtime1R_le_graded_total_masked_pad`, mask `PDistinct`, its bad fraction `C(n,2)·2^-128` paid once more). Trial reads read message-digest cells, which are no table cells (`isMsgCell_of_mem_hidCells`): mass `0`. Result: `√E[1_P·p1] ≤ √E[1_P·p2] + 2q·√κ_N + √(v·κ_N)`, and for `n ≤ 2^64`, `2√κ_N ≤ 2·2^-64·(1 + 2^-65)`.

### 3.7 The event and the classification (slices X-mu4, X-mu5)

Targets by owner: `tgtDigestN hon P W m x := (ownerOf P x).bind fun i ↦ tgtDigest (hon i) W (m i) x`, with per-user honest digests `hon i` and per-user selection memory `m i` (template memory `Fin n → SelMem`). `BadQN := CellTargetBad` of `{y | truncateHash y = d}`. Each cell has at most one owner, hence at most one target: fresh fraction `2^-128` (`freshBound_slice_badQN`, from `card_fiber_truncateHash`), up-closed, empty at the start, program cost `0` for exempt cells, codeword read flips per user key (`card_flip_readCw_le` at the owner). Event bound per `PDistinct` table: `advTermQ q = q·√(6·2^-128)`, unchanged.

Classification: a winning run forges for user `i★`; its verification hashes only `P_{i★}`-prefixed cells, and the honest cells it can meet are user `i★`'s. The single-user `win_imp_badQ` is restated with the witness cell's prefix (`win_imp_badQ_prefix`: the witness is a verification read or an honest cell of the key, both `P`-prefixed) so that `ownerOf P x = some i★` and `BadQ (hon i★) ⊆ BadQN` on those cells. Other users' hardwired cells have other prefixes and cannot interfere.

### 3.8 The classical costs (slice X-mu7)

The pinned shape `twPQ ≤ (√aCap + √pCap)²` with, under the memo, `S = R = 0`: `aCap = 2^-127·encCap + (2/|Y|)·K_N`, `encCap = 2^22·(q + 4(q + K_N)τ + (q + K_N)K_N·2^-250)`, `pCap = τ = q·2^32·2^-128 + K_N·2^-1000`. Per adversary call the recorded unselected mass `2^32·2^-128` is per owner (a trial cell names `(i, layer, e, M)`, `RecUFirst`'s `isBlkQ_unique` with the owner), so `τ` is unchanged. The only growth: `(q + K_N)·q·2^-199 ≤ q·2^-100.9` in `aCap` (was `q·2^-134`), which moves the `√q` coefficient from `0.523·2^17` to at most `0.6·2^17`.

### 3.9 The assembly and the bound (slice X-mu8)

```lean
namespace Quantum.Qrom.Xmss.Multi
noncomputable def kappaN (n : ℕ) : ℝ≥0∞ := (2 ^ 128 : ℝ≥0∞)⁻¹ + n * (2 ^ 256 : ℝ≥0∞)⁻¹
def clsCapN (n total : ℕ) : ℕ :=
  n + (randomizerAttemptLimit + 5 + 2 * layerProgCap) * total +
    randomizerAttemptLimit * min total (n * 2 ^ 16) + verifyCalls
noncomputable def collTermN (n : ℕ) : ℝ≥0∞ :=
  n.choose 2 * ((2 ^ 128 : ℝ≥0∞)⁻¹ + 2 * (2 ^ 256 : ℝ≥0∞)⁻¹) + n.choose 2 * (2 ^ 128 : ℝ≥0∞)⁻¹
noncomputable def hybTermN (n q : ℕ) : ℝ≥0∞ :=
  (4 * (q * (q * kappaN n))) ^ (2⁻¹ : ℝ) + (verifyCalls * kappaN n) ^ (2⁻¹ : ℝ)
noncomputable def eventTermN (n total q : ℕ) : ℝ≥0∞ :=
  (advTermQ q + verTermQ + (twBoundQ q (clsCapN n total) 0 0 + verLinQ) ^ (2⁻¹ : ℝ)) ^ 2 + readErrQ
noncomputable def xmssQromMuBound (n total q : ℕ) : ℝ≥0∞ :=
  collTermN n + (eventTermN n total q ^ (2⁻¹ : ℝ) + hybTermN n q) ^ 2

theorem leanXmss_qrom_mu_security (n total : ℕ) :
    SufCma.Multi.MuQuantumStronglyUnforgeable xmssRom n lifetime total (xmssQromMuBound n total)
theorem xmssQromMuBound_le {n total q : ℕ} (hn : n ≤ 2 ^ 64) (ht : total ≤ 2 ^ 64) (hq : q ≤ 2 ^ 64) :
    xmssQromMuBound n total q ≤
      ENNReal.ofReal (n ^ 2 / 2 ^ 128 + ((4.45 * q + 0.61 * 2 ^ 17 * √q + 2 ^ 9) / 2 ^ 64) ^ 2)
```
plus corollaries at `(q, n, total) = (2^30, 2^32, 2^64)`: `≤ 2^-62`, `(2^40, 2^32, 2^64)`: `≤ 2^-43`, `(2^50, 2^40, 2^64)`: `≤ 2^-23`, and `n = 1`: `xmssQromMuBound 1 lifetime q ≤ ((4.45q + 0.61·2^17√q + 2^9)/2^64)²` (an improvement of the pinned `xmssQromBound`, through `muQuantumStronglyUnforgeable_one_iff`).

Chain: `muWinProb A ≤ muWinProb (refuseMu A)` (leaf reuse per user refused; `NoReuse` pattern) `= muWinProbMemo` (§3.5) `≤ collTerm(table) + E_v[1_P p1]` (§3.2-3.3) `≤ (√E[1_P p2] + hybTermN)² + C(n,2)2^-128` (§3.6) and `E[1_P p2] ≤ eventTermN` (§3.7-3.8, End's per-table bound with `uavg_ite_cost_le_add`, Jensen `E[1_P (a + √tw)²] ≤ (a + √E[1_P tw])²`). The derivation of the closed form: `√(eventTermN) ≤ √6 q 2^-64 + 384·2^-64 + √(twBoundQ + verLinQ) + 2^-120`, `√twBoundQ ≤ √aCap + √pCap ≤ √q (2^-48 + 2^-50.4) + 2^-78`, `hybTermN ≤ 2q 2^-64 (1 + 2^-65) + 19.6·2^-64`, `√verLinQ ≤ 19.6·2^-64`; constants `4.4495 q`, `0.595·2^17 √q`, `423.2`. Numerically the exact formula is at most `0.99977` times the closed form `(4.45, 0.6·2^17, 424)` over the grid `n ∈ {1, 2^32, 2^64}`, `Q_s ∈ {2^32, 2^64}`, `q ∈ {2^0, 2^4, …, 2^64}` (§6.1); the Lean statement takes `0.61·2^17` and `2^9` for slack.

## 4. leanSPHINCS in the QROM

Domain separation: tweakable hashes are `Trunc_16(H(PK.seed ‖ ADRS ‖ M))` (`PK.seed` 128 bits, bytes `0..15`); `H_msg` inputs (84 bytes) carry `PK.seed ‖ PK.root` at bytes `16..47`; `PRF_msg` (93 bytes) carries `PK.seed`; only the key expansion `leanSPHINCS ‖ SK.seed ‖ 0/1` (44 bytes) is not separated (hidden, `SK.seed` 256 bits: `n·2^-256` per call). Owner map by the `PK.seed` field of each input kind (`Qrom/Sphincs/Slots.lean`'s `slotOfInput` already parses all four kinds), collision term `C(n,2)·(2^-128 + 2^-256 + 2^-256)` (`PK.seed`, `SK.seed`, `SK.prf`), plus the mask's `C(n,2)·2^-128`. Struct, Enc, hidden masses: per owner, single-user constants. The `H_msg` regrouping (F8) and the stream reindexing (S5) are per user (each user's digest cells are its own positions; the static stream is `S★ = (S★_i)_i`, independent across users).

Cov is the one per-cell constant that is a supremum over cells: a fresh `H_msg` cell of user `i` flips with fraction `price_i = c(S★_i)`, the fraction of digests whose 24 FORS leaves at their index are all revealed by user `i`'s signatures. The commutator bound takes `ε = sup_x (2^-128 + price_owner(x)) = 2^-128 + max_i price_i`, and the Minkowski step over the stream gives `E[max_i price_i]`. This is not slack: the public signatures reveal every user's coverage, so a classical adversary grinding `H_msg` against the worst-covered user succeeds per call with `max_i price_i`. With per-user limit `L_u ≤ signatureLimit` each `price_i` has the single-user law (mean `ρ̄ = 1.4726·2^-128`); the worst of `n` users is bounded numerically in §6.3. (A state-dependent commutator bound `‖[P, O]ψ‖² ≤ 6 Σ_x ‖ψ_x‖² ε(x)` holds since `O` is controlled on the query `x` and `P` acts on the database only; it does not help against an adversary that queries the worst user only.)

Floors: the pinned SPHINCS bound charges every read `2^-128` of hidden mass (`uavg_readMass_le`, `clsCapQ·2^-128`) and every classical call a re-grind cost (`clsBoundQ`'s `0.909·2^32`), both `∝ √(classical calls) ∝ √Q_s`: `c_S = 1.818·2^32·√(Q_s/signatureLimit)`, `Pr` floor `2^-30.4` at `Q_s = 2^62`. Two refinements remove them: (R1) memo of the WOTS+C signatures of layers `1` and `2` per `(user, layer, tree, leaf)` (the signer re-signs the same subtree root with the same key at every signature below it; exact per `H` as §3.5), so no counter search meets a selected key; (R2) the read mass of a read whose cell is no table cell is `0` (as XMSS's `isMsgCell_of_mem_hidCells`; the counter-search inputs have address type `7` and are no table positions [INFERENCE: to confirm against `Qrom/Sphincs/HonestTable.lean`'s `Pos`]), leaving the verification's `491·2^-128`. Then `c_S ≈ 1383 + 47 + 2·√(491) ≈ 2^10.5` and the bound is `n²/2^128 + (((√6·√(1+ρ̄_n) + 2)q + 257.3√q + 2^11)/2^64)²` [INFERENCE: the `√q` coefficient `257.3` assumed unchanged, its `(q + K)τ`-type parts grow as in §3.8 and stay below `2^9`].

```lean
theorem Quantum.Qrom.Sphincs.Multi.leanSphincs_qrom_mu_security (n total : ℕ) :
    SufCma.Multi.MuQuantumStronglyUnforgeable sphincsRom n signatureLimit total (sphincsQromMuBound n total)
theorem sphincsQromMuBound_le (hn : n ≤ 2 ^ 64) (ht : total ≤ 2 ^ 64) (hq : q ≤ 2 ^ 64) :
    sphincsQromMuBound n total q ≤ ENNReal.ofReal (n ^ 2 / 2 ^ 128 +
      (((√6 * √(1 + rhoMax n) + 2) * q + 260 * √q + 2 ^ 11) / 2 ^ 64) ^ 2)
```
with `rhoMax n` the certified bound on `E max_{i<n} price_i · 2^128` (a new `Sphincs/Coverage` lemma, §6.3's soft-max argument: `rhoMax (2^20) = 10.7`, `rhoMax (2^32) = 115`, `rhoMax (2^40) = 486`).

## 5. The QRPM analogue

What carries over (per cell, given `PDistinct`): the adversary term `advTerm q ≤ 15q·2^-64` (`advEps n = preimageRateBound (progCap + n + clsCap + 1) 18 2^960`; the `h` part `2^960/2^1088 = 2^-128` is per input; the `k`, `k'` parts `≈ 18·T³/2^512` stay below `2^-128` while `T ≤ 2^125`); the sponge part of the hybrid `√(4·6q·6q·κ_S)` with `κ_S = 2^-128 + 2^-189·n` (the `2^-189` term counts hidden capacity values, linear in the honest table, so in `n`; still `≤ 2^-128(1 + 2^-61 n)`); first-block domain separation (every `P`-prefixed input's first rate block contains `P`, so distinct users' first blocks differ; later blocks are separated by hidden capacity values, pairwise collision `2^-512` per pair of honest paths).

What changes in the reparametrization and the bad fractions: the honest table `L` becomes `(π, (S0_i, keys_i)_{i<n})`; the reparametrization stages (SchemeSeed, Seed, SeedStage, R0Stage, CoinStage, KeysReparam) act on each user's coordinates, composed as a product of `n` equivalences; their bad fractions are per-user union bounds and add: `r0G` (`2^-174`, dominated by the randomizer-base read term `2^17·posReads·19|J|/|Z|`), `keyE` (`2^-170`), `TrialsOff` (`2^-173`), `PathsDisjoint` (`2^-173` own, plus cross-user path meetings `≈ (n·posReads)²·18/2^512`, negligible), `PermGood` (`2^-777`, once). Total `≈ n·2^-168.4 + C(n,2)·2^-129` (with `P` collisions) [INFERENCE: each pinned fraction is a sum over per-user events with no cross term other than `P` and capacity collisions].

What breaks at large `Q_s` (the total classical work `T ≈ clsCap_N + progCap_N`, `clsCap_N = 3(signBlocks·Q_s + verifyBlocks) + 2·1188·Q_s ≈ 2^34.67·Q_s`): (i) the per-read trial charge of the hybrid, `readCap = htrialTau(2·clsCap) + 2^-117`, `htrialTau R = clsCap·2^-462 + 8·2^-128·R`, gives `√readCap ≈ 41·2^-34·√(Q_s/2^32)`, and the classical-cost floors (`2^-60` parts of `flipMassCap`, `encIn`, linear in `clsCap`) give `2^-29·√(Q_s/2^32)`: total floor `≈ 73·2^30·√(Q_s/2^32)/2^64`, `Pr` floor `≈ Q_s·2^-87.6` (`2^-55.6` at `Q_s = 2^32`, `2^-23.6` at `2^64`); the memo halves the trial reads at most, since the QRPM charges every trial read, not only re-grinds; (ii) the capacity potentials `epsQ = epsLev(T, 18) ≈ 36·T³/2^512`, `kapS = potCap·(2√(6·epsQ) + 6·epsQ) ≈ 29.4·T^2.5/2^256` and `kapR6` are pinned at `≤ 2^-78`, `2^-79` for `T ≤ 2^68`; at `T = 2^74.7` (`Q_s = 2^40`) `kapS ≈ 2^-64.4`, at `T = 2^98.7` (`Q_s = 2^64`) `kapS ≈ 2^-4.4`, after which `encBeta`, `encGamma` (pinned `2^-36`, `2^-37`) are no longer small [INFERENCE: how far the final bound degrades between `T = 2^69` and `2^100` needs the EncRefined algebra redone]. So the direct QRPM multi-user theorem with pinned constants is meaningful only for `Q_s ≲ 2^34`; at `Q_s = 2^64` it needs (a) the QROM's per-adversary-call accounting of recorded trial cells (`RecUFirst`) transferred to the QRPM's `HTrial`, and (b) the capacity potentials re-proved with charges linear in `T` (level sets of the Enc potential counted per cell rather than per database size). Recommendation: obtain the QRPM multi-user statement from the QROM one by indifferentiability (the multi-user game is single-stage, so the composition of [qrom-design.md](qrom-design.md) §0 applies unchanged with `n` users), and schedule the direct QRPM rerun only if the indifferentiability simulator's cost is unacceptable.

Lean shape (slice P, deferred): `Quantum.Xmss.Assembly.Multi.leanXmss_qrpm_mu_security (n total) (htot : total ≤ 2^34) : SufCma.Multi.MuQuantumStronglyUnforgeable … (qrpmMuBound n total)` with `qrpmMuBound n total q ≤ ((28q + 21·2^14√q + 75·2^30·√(total/2^32))/2^64)² + n·2^-168 + n²/2^128`.

## 6. Numerical checks

### 6.1 Bounds from the pinned formulas (`mk_bound.py`, Python `decimal`, 90 digits)

The script implements the pinned single-user formulas term by term (`advTermQ`, `verTermQ`, `verLinQ`, `readErrQ`, `twBoundQ` with `aCap`, `pCap`, `encCap`, `tauU`, `hybTermQ`, `clsCapQ = 1 + (2·2^32 + 5)·2^32 + 2·191·2^32 + 384 = 2^65.000`) and the multi-user substitutions of §3.5-3.9. Command: `python3 mk_bound.py` (0.2 s). Single-user reproduction: `q = 2^30: 2^-61.2`, `2^40: 2^-43.7`, `2^50: 2^-23.7`, `2^60: 2^-3.7` (pinned closed form `2^-60`, `2^-43`, `2^-23`; the closed form is looser at small `q`).

| q | n=1, Q_s=2^32 | n=2^20, Q_s=2^52 | n=2^32, Q_s=2^64 | n=2^40, Q_s=2^64 | n=2^48, Q_s=2^64 |
|---|---|---|---|---|---|
| 0 (memo) | 2^-110.5 | 2^-89.0 | 2^-65.0 | 2^-49.0 | 2^-33.0 |
| 2^30 (memo) | 2^-62.6 | 2^-62.6 | 2^-62.3 | 2^-49.0 | 2^-33.0 |
| 2^40 (memo) | 2^-43.7 | 2^-43.7 | 2^-43.6 | 2^-43.6 | 2^-33.0 |
| 2^50 (memo) | 2^-23.7 | 2^-23.7 | 2^-23.7 | 2^-23.7 | 2^-23.7 |
| 0 (no memo) | 2^-63.0 | 2^-43.0 | 2^-31.0 | 2^-31.0 | 2^-30.7 |
| 2^30 (no memo) | 2^-61.2 | 2^-43.0 | 2^-31.0 | 2^-31.0 | 2^-30.7 |
| 2^40 (no memo) | 2^-43.7 | 2^-41.3 | 2^-31.0 | 2^-31.0 | 2^-30.6 |

`q` with `Pr ≤ 1/2`: `2^61.35` in all five columns, memo or not. With the memo the floor without collisions is `2^-110.5` in every column, the `q = 0` rows are the collision term `C(n,2)·2^-128` (single application; the table shows `eps_coll` once, the Lean bound pays it twice, `n²/2^128`). Fit of `√(B - eps)·2^64`: constant `423.2`, slope `4.4496` at `q = 2^60`, `√q`-coefficient from `0.52·2^17` (`n = 1`) to `0.6·2^17` (`n = 2^48`, `Q_s = 2^64`). Closed-form check: `max (exact / closed form) = 0.99977 ≤ 1` over the grid of §3.9.

Generic route (a), `n·B_su(q_B)`: `(n, Q_s) = (2, 2^20)`: `2^-16.7` (worst-case sign cost, `q_B = 2^53.0`), `2^-31.6` (expected, `q_B = 2^45.5`); `(2^4, 2^20)`: `2^-13.7` / `2^-28.6`; `(2^4, 2^32)`: `≥ 1` / `2^-4.7`; `(2^10, 2^20)`: `2^-7.7` / `2^-22.6`; `(2^20, 2^52)` and beyond: `≥ 1`. Route (b) at the same points: `2^-62.6` (`q = 2^30`), `2^-43.7` (`q = 2^40`).

### 6.2 The table law on a good set (`mk_toy.py`, exact `fractions`)

Toy scheme: `n` users, seeds `s0 ∈ range(k)`, `H : cells → range(m)`, per user `seed = H(('seed', s0))`, `P = H(('param', seed))`, `c0 = H(('chain', P))`, `c1 = H(('step', P, c0))`; `good` = injective cells and distinct `P`. Exact lazy sampling of `H` against exhaustive uniform `v` (claims (1) `Pr_H[¬good(tab H)] = Pr_v[¬good v]`, (2) `E_H[1_good g(tab H)] = E_v[1_good g(v)]` for three observables `g`, (3) the union bound `C(n,2)(1/k + 2/m)`): `(n, m, k) = (2, 3, 3)`: `19/27 = 19/27`; `(2, 4, 2)`: `23/32 = 23/32`; `(3, 3, 2)`: `1 = 1`; `(2, 5, 3)`: `43/75 = 43/75`, union bound `11/15`; `(2, 4, 4)`: `37/64 = 37/64`, union bound `3/4`; `(2, 6, 2)`: `47/72 = 47/72`, union bound `5/6`; (2) holds exactly in all six cases. Commands: `python3 mk_toy.py` (9.8 s for the first three, 62 s for the last three).

### 6.3 The worst user's FORS coverage price (`mk_cov.py`)

Model (reproduces `Sphincs/Coverage.lean`'s `ρ̄`: computed `1.47256`): a user signs `L = 1,182,000,000` messages at uniform indices `< 2^26` (`k ~ Poisson(17.613)` per index), revealing one leaf in each of 24 FORS trees of 1024 leaves; `price = 2^-26 Σ_idx X_idx`, `E[X | k] = (1 - (1 - 2^-10)^k)^24`, `X ≤ (k/1024)^24`; the mean is dominated by indices with `k ≈ 30..40` (contributions `2^-3.7`, `2^-3.0`, `2^-4.0` at `k = 30, 35, 40`).

Certified bound (soft-max): split each term at `k ≤ k0`; for the bounded part `E max_i A_i ≤ (1/λ)(log n + 2^26 · log E e^{λY/2^26})` (Chernoff over the `2^26` indices, negatively associated multinomial counts), with `E[e^{sX} | k] ≤ 1 + E[X|k](e^{s·u(k)} - 1)/u(k)` (`X ∈ [0, u(k)]`, convexity), `λ` and `k0` optimized; the rest by `E max_i B_i ≤ n·E B`. Results (units `2^-128`): `n = 1`: `1.473` (`= ρ̄`); `2^10`: `2.263` (`k0 = 52`); `2^20`: `10.67` (`58`); `2^32`: `115.3` (`65`); `2^40`: `486.1` (`69`); `2^48`: `1779.6` (`73`). A first Bernstein version gave `3.5`, `42.3`, `815`, `4367`, `19887` (looser). Attack-side estimate `ρ̄ + E[f(k_max)]/2^26`, `k_max` the largest of `n·2^26` Poisson counts: `1.83`, `5.53`, `47.7`, `189.9`, `674.2`. Command: `python3 mk_cov.py` (5.6 s).

Derived constants (`a_n = √6·√(1 + ρ̄_n) + 2`, `Pr ≤ 1/2` at `q ≈ 2^63.5/a_n`): `n = 1`: `5.85`, `2^60.95`; `2^10`: `6.42`, `2^60.82`; `2^20`: `10.37`, `2^60.13`; `2^32`: `28.41`, `2^58.67`; `2^40`: `56.06`, `2^57.69`; `2^48`: `105.4`, `2^56.78`.

### 6.4 SPHINCS and QRPM scalings (closed forms, Python)

SPHINCS QROM with the pinned per-read charges (`c_S = 1.818·2^32·√(Q_s/signatureLimit)`, `ρ̄` single-user): `(n, Q_s) = (1, 1.18·10^9)`: `2^-62.3` at `q = 0`, `2^-60.6` at `2^30`; `(2^20, 2^50)`: `2^-42.4`; `(2^32, 2^62)`: `2^-30.4`; `(2^34, 2^64)`: `2^-28.4` (floors, any `q ≤ 2^40`). With R1, R2 (`c_S = 1430`): `2^-62.9` at `q = 2^30` for all `n ≤ 2^32`, before the `ρ̄_n` correction. XMSS QRPM scaled per §5 (`((28q + 21·2^14√q + 73·2^30√(Q_s/2^32) + 2^31)/2^64)² + n²/2^129 + n·2^-169`, capacity potentials ignored, so valid only for `Q_s ≲ 2^34`): `(1, 2^32)`: `2^-54.3` at `q = 2^30`; `(2^20, 2^52)`: `2^-35.6`; `(2^32, 2^64)`: `2^-23.6`.

## 7. Slice table

Directory `formal/quantum/Quantum/`. Line counts are estimates. QROM leanXMSS first; every slice reuses the pinned single-user modules by instantiation where they are stated for abstract keys, and copies with an added user index where they are stated for one XMSS key (pinned files are not edited).

| Slice | File(s) | Statements | Depends on | Reuses | Lines |
|---|---|---|---|---|---|
| M1 | `Qrom/SufCma/MultiGame.lean` | `MuPort`, `muAdvSpec`, `MuAdversary`, charges, `MuSignLog.user`, `withMuSignLog`, `generateAll`, `muChallenge(d)`, `muGame`, `muWinProb`, `MuQuantumStronglyUnforgeable`, `lossless_muGame`, `isTotalQueryBound_muChallenged`, `muWinProb_eq_uniform` | `Qrom/SufCma/Game` | `romImpl`, `signTree`, `logSigns` pattern | 450 |
| M3 | `Qrom/SufCma/MultiOne.lean` | `muQuantumStronglyUnforgeable_one_iff` | M1 | `Qrom/SufCma/Game` | 300 |
| M4 | `Qrom/TableLawOn.lean` | `LazyTableOn`, `tab_fill_of_inj`, `tableEquivOn`, `tableAvg_good`, `prob_not_good_tab` | F7 | `Qrom/TableLaw` (`fill`, `tab`, `hwOf`, `evalDistMap_hardwired_liftH`) | 350 |
| M5 | `Qrom/MultiUser/Owner.lean` | `ownerOf`, `mult`, `mult_eq_one_iff`, `uavg_not_injective_le`, `uavg_mult_le` | none | none | 250 |
| X-mu1 | `Qrom/Xmss/Multi/Table.lean` | `PosN := Fin n × Pos`, `cellOfN`, `prefixOf_cell`, `cellN_injective_of`, `tableN S0 : LazyTableOn`, `eval_generateAll`, `eval_sign_at`, `prob_not_goodN_le` (`C(n,2)(2^-128 + 2^-255)`) | M4, M5, X2, X3 | `Qrom/Xmss/{Slots, HonestTable}` | 900 |
| X-mu2 | `Qrom/Xmss/Multi/Memo.lean`, `Multi/NoReuse.lean` | memo challenger by program recursion, `evalDistMap_muChallengedMemo_eq` (per `H`), budgets; `refuseMu`, `noLeafReuse_refuseMu`, `muWinProb_le_refuseMu` | M1, X1 | `Qrom/Classical` (`ClassicalOn` for `romImpl`), `Qrom/Xmss/NoReuse` pattern | 1400 |
| X-mu3 | `Qrom/Xmss/Multi/{GameReads, Runtime1, Template, GameT, GameTCalls}.lean` | `n`-user read program with memo, `muGame_eq_runtime1R` (via `tableAvg_good`), template with memory `Fin n → SelMem`, call invariants, `clsCapN` count, `noSelectedRead` | X-mu1, X-mu2 | `Qrom/Xmss/{GameReads, Template, GameT, GameTCalls, GameTFacts}` (copied with a user index), `realizeT` | 5000 |
| X-mu4 | `Qrom/Xmss/Multi/Events.lean` | `tgtDigestN`, `BadQN`, up-closed, start, `freshBound_slice_badQN` (`2^-128`), program cost `0`, read flips per owner | M5, X-mu1 | `Qrom/CellEvent`, `Qrom/Xmss/Events` (per-key lemmas at the owner), `Xmss/EncCost` | 700 |
| X-mu5 | `Qrom/Xmss/Multi/Classify.lean` | `win_imp_badQ_prefix` (strengthened single-user witness), `win_imp_badQN` | X-mu4 | `Qrom/Xmss/Classify` | 600 |
| X-mu6 | `Qrom/Xmss/Multi/Hybrid.lean` | `cellSrcN`, `sum_cellSrcN_le` (`κ_N`), masses at calls and reads, `sqrt_win_runtime1_le_qromN` (masked, mask `PDistinct`) | X-mu3 | `Xmss/Hybrid/{Kraus, ViewBy, Graded, GradedMasked}`, `Qrom/Xmss/Hybrid` | 1000 |
| X-mu7 | `Qrom/Xmss/Multi/Costs/*.lean` | Enc per owner key, `uavg_recUPreN_le` (`2^32 q/2^128 + K/2^1000`), `selPreN = recSPreN = 0`, `twPQN_le`, `uavg_twPQN_le` | X-mu3, X-mu4 | `Qrom/Xmss/Costs/{Defs, Ports, Enc, EncRead, PrefixInv, RecU*, Bound}` (the `Regrind*` modules are not needed) | 4000 |
| X-mu8 | `Qrom/Xmss/Multi/{End, Security, BoundValue}.lean` | `xmssQromMuBound`, `leanXmss_qrom_mu_security`, `xmssQromMuBound_le`, corollaries, `n = 1` improvement | all X-mu | `Qrom/Xmss/{End, BoundValue}` helpers, `uavg_ite_cost_le_add` | 1800 |
| S-mu1..8 | `Qrom/Sphincs/Multi/*.lean` | owner by `PK.seed` field, `cellN_injective_of`, memo of layers 1-2 (R1), read mass `0` off table cells (R2), per-user streams, `rhoMax n` (Bernstein bound on `E max price_i`), `leanSphincs_qrom_mu_security`, closed form | M1-M5, S1-S11 | `Qrom/Sphincs/*` (copied with a user index), `Sphincs/Coverage` | 13000 |
| M2 | `SufCma/MultiGame.lean` | QRPM multi-user game, as M1 with `permImpl e` | `SufCma/Game` | as M1 | 420 |
| P | `Xmss/Assembly/Multi/*` | QRPM rerun, `total ≤ 2^34` with pinned constants, or the two re-proofs of §5 | M2, the QRPM chain | the QRPM chain | deferred (≥ 20000) |
| G | `Qrom/SufCma/MultiGuess.lean` | route (a): `guessAdv`, `muWinProb_le_mul_winProb` | M1, F4 | `Qrom/SufCma/Classical` | 1500, not scheduled |

Waves: (1) M1, M4, M5 in parallel; (2) M3, X-mu1, X-mu2; (3) X-mu4, X-mu5 (math), X-mu3; (4) X-mu6, X-mu7; (5) X-mu8. QROM leanXMSS total about 16.7k lines (pinned single-user QROM XMSS: about 20k). SPHINCS after XMSS; M2 any time; P only if the indifferentiability route is not taken.

## 8. Risks

* Copy versus generalize (X-mu3, X-mu7): the pinned template, call-count and cost modules are stated for one key's `(layer, key)` labels and memory `SelMem`; adding a user index by copying costs about two thirds of the single-user lines. A generic "key family" refactor of the pinned files would be cheaper but touches pinned code; not proposed.
* Memo (X-mu2): the per-`H` exactness needs the classical-execution lemma for `toQuantumAt (romImpl B)` in `additiveOracleRuntime H` (no side effect on the adversary's registers); `Qrom/Classical.lean` proves the `ClassicalOn` form for `qromEvalDistMap` [INFERENCE: the per-`H` form may need restating]. Without the memo the result stands with the floor `Q_s·2^-95`.
* Classification witness (X-mu5): the strengthened `win_imp_badQ_prefix` must expose the witness cell's prefix; if the pinned proof's witness comes from an abstract view, the prefix follows from `slotOf` and the slot's input form, but this needs checking in `Qrom/Xmss/Classify.lean`.
* Masked hybrid fit (X-mu6): `GradedMasked` was written for the QRPM register; reuse at the QROM register `HwReg HashOutput HashDomain` is by instantiation [INFERENCE]; fallback: per-public-datum `κ` (the masses averaged over hidden coordinates for fixed `P`, where `mult P` enters), giving `κ̄_N = 2^-128 (1 + C(n,2) 2^-128) + n 2^-256`, the same numbers.
* Kernel traps: `Fin n → MasterSeed` sums with variable `n` are safe; never instantiate `n` concretely inside sums; `min total (n * 2^16)` with concrete arguments must stay abstract (`Fintype.card ^ N` trap of qrpm-plan); state `prefixOf_cell` through `inputBit` lemmas, never by evaluating `decodeInput`.
* SPHINCS Cov (S-mu): the worst-user price is a real multi-user effect; the certified `rhoMax n` needs a Bernstein (or Chernoff) inequality for negatively associated counts in Lean, or a cruder certified bound (`E max ≤ E A + t + n·E B` with a union bound on `Pr[A - EA ≥ t]` via a moment bound), which loses constants.
* QRPM (P): as §5, the pinned capacity potentials do not extend to NIST's `2^64` signatures; the direct route is a research item, the indifferentiability composition the practical one.
* Units: `q` counts `H` calls (QROM) and `φ`, `φ⁻¹` calls (QRPM); the generic reduction's simulation cost is counted in `H` calls. NIST counts quantum gates under MAXDEPTH; converting `q` to gates is outside this design.
* Integrator: accepted MuGame's fix: the multi-user game takes a transcript-validity predicate valid; a win needs every user's log valid (leanXMSS: NoLeafIndexReused), extending the statement's single-user convention; the n = 1 case is the single-user game.
