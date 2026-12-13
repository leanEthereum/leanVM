/-
  Guest.Functions.KeccakGkr.InterfaceP

  The function level of the Keccak GKR reduction: the guest's records of a claim and of a round, the meanings of
  `keccak_plain_rounds`, `keccak_layer` and `verify_keccak`, and the statements that their core
  IR computes them.
-/

module

public import Guest.Functions.Sumcheck.MeaningP
public import Zkvm.Facts.Verifier
import Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import Guest.Data.Consts
public import Guest.Data.NameStrings

/-!
# The Keccak GKR reduction: the interface

`verify_keccak` (`guests/lean_ethereum.py`, G below) runs the specification's `verifyKeccak` at
the `KECCAK` table's point and claims (`keccakClaims`, `keccak_claims`) and permutes the last four
slices waiting, which the specification permutes at its next absorb.
Its callees:

| function | meaning |
| --- | --- |
| `keccak_plain_rounds__L{n}` | `n` plain rounds of degree two (`sumcheck _ 3 (replicate n none)`) |
| `keccak_layer__L{first}` | `verifyKeccakLayer` on a claim record |
| `verify_keccak` | `verifyKeccak`, then the full queue permuted |

Its grinds are of `0` bits at the deployed parameters (`grindingBits` of `2` and of
`keccakSegmentBits`), plain permutations, but for the one before a layer's `s`, of
`grindingBits (productBits - 1) = 3` bits: its nonce is the stream word at the cursor and
`grind_check` reads the window table `tabs`.

A sponge travels as one word, a pointer to its last permutation's state (`PtrOf`). The meaning of
`keccak_plain_rounds` is its relation, its first permutation continuing the sponge of the five
words it loads (`CapAt`, `Fs.ofWords`), and `MeaningPlainRounds.sound` gives the specification's
rounds through a pointer naming the carried sponge. The meanings of `keccak_layer` and
`verify_keccak` are their soundness through such a pointer.

The pack rounds of a layer run in two loops (`keccak_layer__L1_loop0` .. `keccak_layer__L0_loop1`,
`PackLoop`): eight equality-mode rounds an iteration, then one an iteration. The inline helpers
(`carry_step`, `carry_wrap`, `keccak_shifts_eq`, `fold_node`, `fold_shifts`, `keccak_form`,
`slice_weight`, `keccak_slot_lanes`) have no core function of their
own: they are lemmas of `Functions/KeccakGkr/`.

**Records.** A round record (`KR_*`) holds a sponge's state, a cursor and a claim, its fields
`KR_CAP = 11` words apart (`RoundRec`). A claim record (`KC_*`) holds a `KeccakClaim` in the guest's
factored form (`ClaimRec`): its value, `κ = Σ μ`, a pointer to its point, its sixteen instance
weights `μ`, and its position weights as a word table times a slice table, `firstWeights words` for
the first claim (`keccakOutputWeights`: a word's bits, `x^z`, at its output window) and `laterWeights
lanes slices` after a layer (through the transpose of θ, ρ, π, `keccakLinearTranspose`), the slices
`eqKernel` of the claim's local point's six slice coordinates; after a layer also its weights at
the positions `ι` can flip, `2^i - 1` of lane `0` (`flipsOf`, `KC_FLIPS`).

Statements (`…_SpecP`):

* `keccak_plain_rounds_SpecP`: the relation is `MeaningPlainRounds`;
* `keccak_layer_SpecP`: from a claim record of the claim `c`, the two specializations run
  `verifyKeccakLayer (y + 3) step c` (`y` the point's length) on the carried sponge, the guest's
  `iota` being the specification's (`keccakIota`), and write the next claim's record;
* `verify_keccak_SpecP`: `verifyKeccak τ (chis.take τ) (keccakOutputWeights cs, out_value)
  (es, in_value)`, then the full queue permuted, on the carried sponge, `τ` the `KECCAK` table's
  log-height (`9 ≤ τ ≤ 28`), `chis` the table's point at `rho`, `cs` and `es` the output and input
  words' weights at `weights` (`keccak_claims`); the opening's point at `z_vals`, the slices at
  `slices`.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Iop
  Common.Parameters Common.Transcript
open Common

@[expose] public section

/-! ## The guest's constants -/

/-- `KR_CAP`: a round record's fields are `11` words apart. -/
abbrev krCap : ℕ := 11

/-! ## Round records -/

/-- The round record at `rec`, from offset `k` (record `rec·g^k`): the pointer `t`, the cursor `cur`
and the normalized claim, its fields `KR_CAP` words apart (`KR_FS = 0`, `KR_CURSOR = 1`,
`KR_CLAIM = 2`). -/
def RoundRec (rd : Reader) (rec : E) (k : ℕ) (t cur claim : E) : Prop :=
  LoadHolds rd rec k t ∧ LoadHolds rd rec (k + krCap) cur ∧ LoadHolds rd rec (k + 2 * krCap) claim

/-- One equality-mode round of degree two: after absorbing `g₁`, `g₂` and squeezing the challenge `c`, the normalized claim is `claim + (r + c)·g₁ + (r + c²)·g₂`, the evaluation of `sumcheckRoundPoly 3 claim (some r)`. Returns the challenge, claim and sponge. -/
def eqRound (s : Fs) (g1 g2 r claim : E) : E × E × Fs :=
  let q := (s.absorbAll [g1, g2] dsObserve).squeeze
  (q.1, claim + (r + q.1) * g1 + (r + q.1 * q.1) * g2, q.2)

/-! ## Plain rounds -/

/-- **Plain rounds of degree two** (`sumcheck claim 3 (replicate n none)`): per round
`c₀`, `c₂` absorbed, the challenge `c` squeezed, the claim `c₀ + c·((claim + c₂) + c·c₂)`
(`polyEval [c₀, claim + c₂, c₂] c`). The challenges, the final claim and the final
sponge. -/
def plainRun : List (E × E) → E → Fs → List E × E × Fs
  | [], v, s => ([], v, s)
  | (c0, c2) :: rest, v, s =>
    let q := ((s.absorb c0 dsObserve).absorb c2 dsObserve).squeeze
    let r := plainRun rest (c0 + q.1 * ((v + c2) + q.1 * c2)) q.2
    (q.1 :: r.1, r.2.1, r.2.2)

/-- The sponge `keccak_layer` starts from: the state `S`, and with `first = 1` one scalar `w`
waiting. -/
def plainStart (k0 : ℕ) (S : KeccakState) (w : E) : Fs :=
  ⟨S, if k0 = 1 then [(w, dsObserve)] else []⟩

theorem _root_.LeanVM.Guest.Functions.Fs.Sim.plainRun_eq {s t : Fs} (h : s.Sim t) :
    ∀ (rounds : List (E × E)) (v : E),
      (plainRun rounds v s).1 = (plainRun rounds v t).1 ∧
        (plainRun rounds v s).2.1 = (plainRun rounds v t).2.1 ∧
        (plainRun rounds v s).2.2.Sim (plainRun rounds v t).2.2
  | [], _ => ⟨rfl, rfl, h⟩
  | (c0, c2) :: rest, v => by
    simp only [plainRun, ((h.absorb c0 dsObserve).absorb c2 dsObserve).squeeze]
    exact ⟨trivial, trivial, Fs.Sim.refl _⟩

/-- At least one round, the final sponge is the same. -/
theorem _root_.LeanVM.Guest.Functions.Fs.Sim.plainRun_cons {s t : Fs} (h : s.Sim t) (c : E × E) (rest : List (E × E)) (v : E) :
    plainRun (c :: rest) v s = plainRun (c :: rest) v t := by
  obtain ⟨c0, c2⟩ := c
  simp only [plainRun, ((h.absorb c0 dsObserve).absorb c2 dsObserve).squeeze]

/-- A round's final sponge is the rest's, from the round's squeeze. -/
theorem plainRun_cons_sponge (c0 c2 : E) (rest : List (E × E)) (v : E) (s : Fs) :
    let q := ((s.absorb c0 dsObserve).absorb c2 dsObserve).squeeze
    (plainRun ((c0, c2) :: rest) v s).2.2 = (plainRun rest (c0 + q.1 * ((v + c2) + q.1 * c2)) q.2).2.2 := by
  rw [plainRun]

theorem plainRun_pend (c : E × E) (rest : List (E × E)) (v : E) (s : Fs) :
    (plainRun (c :: rest) v s).2.2.pend = [] := by
  induction rest generalizing c v s with
  | nil =>
    obtain ⟨c0, c2⟩ := c
    rw [plainRun_cons_sponge]
    exact Fs.squeeze_pend ((s.absorb c0 dsObserve).absorb c2 dsObserve)
  | cons d rest ih =>
    obtain ⟨c0, c2⟩ := c
    rw [plainRun_cons_sponge]
    exact ih d (c0 + ((s.absorb c0 dsObserve).absorb c2 dsObserve).squeeze.1 *
      ((v + c2) + ((s.absorb c0 dsObserve).absorb c2 dsObserve).squeeze.1 * c2))
      ((s.absorb c0 dsObserve).absorb c2 dsObserve).squeeze.2

/-- **`keccak_plain_rounds(fs0, cursor, value, point, tabs, n)`**, `n ≥ 1`: the `n` rounds'
words `c₀`, `c₂` at the cursor, from the sponge of the five words loaded through `fs0` and the
claim `value` (`plainRun`), the challenges stored at `point`; it returns a pointer to the final
state, the cursor `2n` words on and the final claim. -/
def MeaningPlainRounds (n : ℕ) (rd : Reader) : List E → List E → Prop
  | [fs0, cur, value, point, _tabs], rets =>
      ∃ rounds : List (E × E), rounds.length = n ∧
        ReadsAt rd cur (rounds.flatMap fun c ↦ [c.1, c.2]) ∧ ∃ ws, CapAt rd fs0 ws ∧
          ReadsAt rd point (plainRun rounds value (Fs.ofWords ws)).1 ∧ ∃ p,
            StateAt rd p (plainRun rounds value (Fs.ofWords ws)).2.2.state ∧
            rets = [p, cur * gen ^ (2 * n), (plainRun rounds value (Fs.ofWords ws)).2.1]
  | _, _ => False

/-- The two specializations: `n = 4` (the pack, `KECCAK_PACK_LOG`) and `n = 6` (the slot,
`QKECCAK_SLOT_LOG`). -/
def plainName : ℕ → FnId
  | 4 => fn_idx% «keccak_plain_rounds__L4»
  | _ => fn_idx% «keccak_plain_rounds__L6»

/-- `keccak_plain_rounds`' two specializations are their meanings. -/
def keccak_plain_rounds_SpecP (P : Program) : Prop :=
  ∀ n ∈ [4, 6], ∀ (rd : Reader) (args rets : List E),
    P.Rel rd (plainName n) args rets ↔ MeaningPlainRounds n rd args rets

theorem readsAt_gen_pow_iff {rd : K → Option E} {p : E} {a : ℕ} {xs : List E} :
    ReadsAt rd (p * gen ^ a) xs ↔ ∀ k (hk : k < xs.length), LoadHolds rd p (a + k) xs[k] := by
  simp only [ReadsAt, loadHolds_mul_gen_pow]

/-- **`keccak_plain_rounds` through a pointer naming `S`**: its `n > 0` rounds are `plainRun` of
the stream words at the cursor from `⟨S, []⟩`; the challenges are at `point`, and the function
returns a pointer to the final state, nothing waiting, the cursor `2n` words on and the final
claim. -/
theorem MeaningPlainRounds.sound {rd : Reader} {n : ℕ} (hn : 0 < n) {fs0 cur value point tabs : E}
    {rets : List E} {S : KeccakState} (h : MeaningPlainRounds n rd [fs0, cur, value, point, tabs] rets)
    (ht : PtrOf rd fs0 S) :
    ∃ rounds : List (E × E), rounds.length = n ∧
      ReadsAt rd cur (rounds.flatMap fun c ↦ [c.1, c.2]) ∧
      ReadsAt rd point (plainRun rounds value ⟨S, []⟩).1 ∧
      (plainRun rounds value ⟨S, []⟩).2.2.pend = [] ∧
      ∃ p, StateAt rd p (plainRun rounds value ⟨S, []⟩).2.2.state ∧
        rets = [p, cur * gen ^ (2 * n), (plainRun rounds value ⟨S, []⟩).2.1] := by
  obtain ⟨rounds, hl, hc, ws, hw, hp, p, hs, rfl⟩ := h
  obtain ⟨c, rest, rfl⟩ : ∃ c rest, rounds = c :: rest :=
    match rounds, hl with
    | c :: rest, _ => ⟨c, rest, rfl⟩
    | [], h => absurd h (by simp at h; omega)
  rw [hw.eq_capOf ht, (sim_ofWords S).plainRun_cons] at hp hs ⊢
  exact ⟨c :: rest, hl, hc, hp, plainRun_pend _ _ _ _, p, hs, rfl⟩

/-! ## Claim records -/

/-- The first claim's position weights from its word weights `words` (`keccakOutputWeights`): bit
`z` of an output word weighs its weight times `x^z`, at the bit of the output its window reads. -/
def firstWeights (words : List E) : List E := keccakOutputWeights words

/-- A later claim's position weights (factored): the transpose of θ, ρ, π applied to
the lane table times the slice table. -/
def laterWeights (lanes slices : List E) : List E :=
  keccakLinearTranspose
    ((List.range keccakBits).map fun j ↦ lanes.getD (j / 64) 0 * slices.getD (j % 64) 0)

/-- A later claim's weights at the positions `ι` can flip, `2^i - 1` of lane `0`, `i < 7`
(`KC_FLIPS`). -/
def flipsOf (ws : List E) : List E := (List.range 7).map fun i ↦ ws.getD (2 ^ i - 1) 0

/-- **The claim record at `rec`** (`KC_*`) of the claim `c` on `y`-coordinate points:
`KC_VALUE = 0` the value, `KC_KAPPA = 1` the sum of the instance weights, `KC_POINT = 2` a pointer
to the point, `KC_MU = 6..21` the sixteen instance weights, `KC_LANES = 3` a pointer to the
word weights: the first claim's `keccakOutputWords`, its position weights `firstWeights`; a later claim's
twenty-five lane weights, its position weights `laterWeights` of them and of its slices, `eqKernel`
of the first six coordinates of its local point (eleven words at `KC_LOCAL = 4`), and `KC_FLIPS = 5`
points to its weights at the positions `ι` can flip (`flipsOf`). -/
def ClaimRec (rd : Reader) (first : Bool) (rec : E) (c : KeccakClaim) (y : ℕ) : Prop :=
  c.mu.length = pack ∧ c.point.length = y ∧
  LoadHolds rd rec 0 c.value ∧ LoadHolds rd rec 1 (sumE c.mu) ∧
  (∀ i < pack, LoadHolds rd rec (6 + i) (c.mu.getD i 0)) ∧
  (∃ pp, LoadHolds rd rec 2 pp ∧ ReadsAt rd pp c.point) ∧
  ∃ (lp : E) (lanes : List E), LoadHolds rd rec 3 lp ∧ ReadsAt rd lp lanes ∧
    if first then lanes.length = keccakOutputWords ∧ c.weights = firstWeights lanes
    else lanes.length = 25 ∧ ∃ (lc fl : E) (loc : List E), LoadHolds rd rec 4 lc ∧
      loc.length = keccakLocalBits ∧ ReadsAt rd lc loc ∧ LoadHolds rd rec 5 fl ∧
      ReadsAt rd fl (flipsOf c.weights) ∧ c.weights = laterWeights lanes (eqKernel (loc.take 6))

/-- The `ι` term of `verifyKeccakLayer logSteps step c`: per segment, the claim's
weights where the segment's round constant has a bit, scaled by the segment's equality weight. -/
def keccakIota (logSteps step : ℕ) (c : KeccakClaim) : E :=
  let segments := eqKernel (c.point.drop (logSteps - 4))
  sumE ((List.range keccakSegments).map fun segment ↦
    let constant := keccakRC.getD (keccakDepth * (segment + 1) - step - 1) 0
    segments.getD segment 0 * sumE ((List.range 64).filterMap fun z ↦
      if constant.toNat.testBit z then some (c.weights.getD z 0) else none))

/-! ## A layer -/

/-- The specialization of `keccak_layer` at `first`. -/
def layerName : ℕ → FnId
  | 1 => fn_idx% «keccak_layer__L1»
  | _ => fn_idx% «keccak_layer__L0»

/-- `KR_STEP`: the pack rounds' first loop runs eight rounds an iteration. -/
abbrev krStep : ℕ := guest_const% KR_STEP

/-- **`keccak_layer(fs0, p0, p1, cursor, y_g, step_g, rem_g, claim, out, iota, tabs, stream,
first)`**: on the window table `tabs` (`WinTabs`, which `s`'s grind reads),
for every reading of its arguments as the claim `c` on points of `y = 8·⌊y/8⌋ + y % 8` coordinates
(`y_g = g^y`, `step_g = g^⌊y/8⌋`, `rem_g = g^(y % 8)`) whose record is at `claim`, the step
`step`'s `ι` term (`keccakIota`), and with `first = 1` the committed outputs' word `w` waiting in
the sponge (rate cells `p0`, `p1`): from any sponge `S` the pointer `fs0` names, the stream words
`xs` at the cursor run `verifyKeccakLayer (y + 3) step c` to the claim `c'`, whose record the
function writes at `out`, ending at a sponge `S'` with nothing waiting; it returns a pointer
naming `S'` and the cursor past `xs`. -/
def MeaningKeccakLayer (first : ℕ) (rd : Reader) : List E → List E → Prop
  | [fs0, p0, p1, cur, yg, sg, rg, claim, out, iota, tabs, _], rets =>
      ∀ S : KeccakState, PtrOf rd fs0 S →
      WinTabs rd tabs → ∀ (y step : ℕ) (c : KeccakClaim) (w : E), 1 ≤ y → y < 32 → yg = gen ^ y →
        sg = gen ^ (y / krStep) → rg = gen ^ (y % krStep) → ClaimRec rd (first = 1) claim c y →
        (first = 1 → (p0, p1) = Keccak.scalarCells w dsObserve) →
        iota = keccakIota (y + 3) step c →
        ∃ (xs : List E) (c' : KeccakClaim) (S' : KeccakState) (t' : E), ReadsAt rd cur xs ∧
          RunsTo (verifyKeccakLayer (y + 3) step c) (plainStart first S w) xs c' ⟨S', []⟩ ∧
          PtrOf rd t' S' ∧ ClaimRec rd false out c' y ∧ rets = [t', cur * gen ^ xs.length]
  | _, _ => False

/-- `keccak_layer`'s two specializations are sound on the reader `rd` (proved on a memory image,
where `grind_check` has its meaning). -/
def keccak_layer_SpecP (P : Program) (rd : Reader) : Prop :=
  ∀ first < 2, ∀ (args rets : List E),
    P.Rel rd (layerName first) args rets → MeaningKeccakLayer first rd args rets

/-! ## `verify_keccak` -/

/-- **`verify_keccak(fs0, cursor, tau_g, rho, weights, in_value, out_value, z_vals, slices, tabs,
stream)`**: on the window table `tabs` (`WinTabs`, which the layers' grinds read), for the `KECCAK`
table's log-height `τ` (`tau_g = g^τ`, `9 ≤ τ ≤ 28`, which `verify_tables` certifies), the table's
point `chis` at `rho` (at least `τ` coordinates), the output words' weights `cs` at `weights` and the
input words' `es` after them (`keccak_claims`): from any sponge `S` the pointer `fs0` names, nothing
waiting, the stream words `xs` at the cursor run `verifyKeccak τ (chis.take τ) (keccakOutputWeights
cs, out_value) (es, in_value)` to the opening's point and slices, leaving the sponge `s'` with a full
queue, the last four slices; the point is at `z_vals`, the slices at `slices`; the function returns
a pointer naming the state of that queue's permutation (which the next absorb makes) and the
cursor past `xs`. -/
def MeaningVerifyKeccak (rd : Reader) : List E → List E → Prop
  | [fs0, cur, tg, rho, wts, inv, outv, zv, sl, tabs, _], rets =>
      ∀ S : KeccakState, PtrOf rd fs0 S →
      WinTabs rd tabs → ∀ (τ : ℕ) (chis cs es : List E), 9 ≤ τ → τ ≤ 28 → tg = gen ^ τ →
        τ ≤ chis.length → ReadsAt rd rho chis → cs.length = keccakOutputWords →
        ReadsAt rd wts cs → es.length = keccakInputWords →
        ReadsAt rd (wts * gen ^ keccakOutputWords) es →
        ∃ (xs point slices : List E) (t' : E) (s' : Fs), ReadsAt rd cur xs ∧
          RunsTo (verifyKeccak τ (chis.take τ) (keccakOutputWeights cs, outv) (es, inv))
            ⟨S, []⟩ xs (point, slices) s' ∧ s'.pend.length = rateScalars ∧
          ReadsAt rd zv point ∧ ReadsAt rd sl slices ∧ point.length = τ + qkeccakSlotBits ∧
          slices.length = 64 ∧ PtrOf rd t' s'.perm ∧ rets = [t', cur * gen ^ xs.length]
  | _, _ => False

/-- `verify_keccak` is sound on the reader `rd` (proved on a memory image). -/
def verify_keccak_SpecP (P : Program) (rd : Reader) : Prop :=
  ∀ (args rets : List E),
    P.Rel rd fn_idx% «verify_keccak» args rets → MeaningVerifyKeccak rd args rets

end
end LeanVM.Guest.Functions.VerifySub
