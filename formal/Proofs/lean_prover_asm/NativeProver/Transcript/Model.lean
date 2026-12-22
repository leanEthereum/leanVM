module

public import Bridge.ProverAsm.Statement.Transcript.Spec

/-!
# The prover's transcript steps, on lanes

`crates/fiat_shamir_prover/src/state.rs` on the three values it keeps: the next permutation's
input `lanes`, the count `n` of waiting scalars and the challenge `ground` a grind drew.

- `duplexLanes`: `duplex`'s lanes, the permutation's output with its rate zeroed (`zeroRate`).
- `absorbLanes`, `absorbCount`: `absorb`, which permutes four waiting scalars first and writes the
  scalar's limbs and its tag over four lanes (`writeScalar`).
- `sampleChallenge`, `sampleLanes`, `sampleCount`: `sample`.
- `nonceLanes`, `nonceGround`: `absorb_nonce`.

`Holds` says which sponges the three values stand for, and each step keeps it, on the sponge the
statement names:
`holds_seeded`, `holds_observed`, `holds_sampled` and `holds_nonceBound`.
-/

@[expose] public section

namespace NativeProver.Transcript

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open ProverAsm.Statement.Transcript

/-- **What the prover's state holds of a sponge.** `lanes` is the next permutation's input
(`duplexInput`: the waiting scalars in the rate, then zeros, and the capacity of the sponge's
state), `nPending` counts the waiting scalars, at most `rateScalars`, and `ground` is the
challenge a grind drew. The rate of the sponge's state is not held: a challenge is read from it
before the next scalar overwrites it. -/
structure Holds (lanes : KeccakState) (nPending : UInt64) (ground : Option E) (sponge : Sponge) :
    Prop where
  lanes : lanes = duplexInput sponge
  nPending : nPending.toNat = sponge.pending.length
  bound : sponge.pending.length ≤ rateScalars
  ground : ground = sponge.ground

/-- The lanes with the rate, lanes `0..16`, zeroed. -/
def zeroRate (a : KeccakState) : KeccakState :=
  Vector.ofFn fun i ↦ if i.val < 16 then 0 else Keccak.lane a i

/-- `duplex`'s lanes: the permutation's output, its rate zeroed. -/
def duplexLanes (lanes : KeccakState) : KeccakState := zeroRate (keccakF1600 lanes)

/-- The lanes with scalar `n` written: the limbs of `x`, then `tag`, over lanes `4n..4n + 4`. -/
def writeScalar (lanes : KeccakState) (n : Nat) (x : E) (tag : UInt64) : KeccakState :=
  Vector.ofFn fun i ↦
    if i.val = 4 * n then (x.limb 0).lane else if i.val = 4 * n + 1 then (x.limb 1).lane
    else if i.val = 4 * n + 2 then (x.limb 2).lane else if i.val = 4 * n + 3 then tag
    else Keccak.lane lanes i

/-- `absorb`'s lanes: four waiting scalars are permuted first. -/
def absorbLanes (lanes : KeccakState) (n : UInt64) (x : E) (tag : UInt64) : KeccakState :=
  if n = 4 then writeScalar (duplexLanes lanes) 0 x tag else writeScalar lanes n.toNat x tag

/-- `absorb`'s count of waiting scalars. -/
def absorbCount (n : UInt64) : UInt64 := if n = 4 then 1 else n + 1

/-- The challenge `sample` returns: the one a grind drew, else the permutation's. -/
def sampleChallenge (lanes : KeccakState) (ground : Option E) : E :=
  ground.getD (challengeOf (keccakF1600 lanes))

/-- `sample`'s lanes: permuted unless a grind's challenge waited. -/
def sampleLanes (lanes : KeccakState) (ground : Option E) : KeccakState :=
  if ground.isSome then lanes else duplexLanes lanes

/-- `sample`'s count of waiting scalars. -/
def sampleCount (n : UInt64) (ground : Option E) : UInt64 := if ground.isSome then n else 0

/-- The permutation input of `absorb_nonce`: the nonce absorbed as a scalar with its tag. -/
def nonceInput (lanes : KeccakState) (n nonce : UInt64) : KeccakState :=
  absorbLanes lanes n (ofK (K.ofLane nonce)) dsPowNonce.toUInt64

/-- `absorb_nonce`'s lanes. -/
def nonceLanes (lanes : KeccakState) (n nonce : UInt64) : KeccakState :=
  duplexLanes (nonceInput lanes n nonce)

/-- The challenge `absorb_nonce` keeps. -/
def nonceGround (lanes : KeccakState) (n nonce : UInt64) : E :=
  challengeOf (keccakF1600 (nonceInput lanes n nonce))

/-! ## The sponge's permutation input -/

theorem lane_ofFn (f : Fin 25 → UInt64) {i : Nat} (hi : i < 25) :
    Keccak.lane (Vector.ofFn f) i = f ⟨i, hi⟩ := by
  simp [Keccak.lane, hi]

/-- A lane after a scalar is written: its limbs and its tag at lanes `4 c` to `4 c + 3`. -/
theorem lane_writeScalar (L : KeccakState) (c : Nat) (x : E) (tag : UInt64) {j : Nat}
    (hj : j < 25) :
    Keccak.lane (writeScalar L c x tag) j =
      if j = 4 * c then (x.limb 0).lane else if j = 4 * c + 1 then (x.limb 1).lane
      else if j = 4 * c + 2 then (x.limb 2).lane else if j = 4 * c + 3 then tag
      else Keccak.lane L j := by
  rw [writeScalar, lane_ofFn _ hj]

/-- A lane after the rate is zeroed. -/
theorem lane_zeroRate (A : KeccakState) {j : Nat} (hj : j < 25) :
    Keccak.lane (zeroRate A) j = if j < 16 then 0 else Keccak.lane A j := by
  rw [zeroRate, lane_ofFn _ hj]

theorem duplexInput_nil (state : KeccakState) (ground : Option E) :
    duplexInput ⟨state, [], ground⟩ = zeroRate state := by
  simp [duplexInput, zeroRate, pendingLanes]

theorem length_pendingLanes (pending : List (E × Nat)) :
    (pendingLanes pending).length = 4 * pending.length := by
  induction pending with
  | nil => rfl
  | cons p ps ih =>
    change (_ ++ pendingLanes ps).length = _
    rw [List.length_append, ih, List.length_cons]
    simp only [List.length_cons, List.length_nil]
    omega

theorem pendingLanes_snoc (pending : List (E × Nat)) (x : E) (tag : Nat) :
    pendingLanes (pending ++ [(x, tag)]) =
      pendingLanes pending ++ [(x.limb 0).lane, (x.limb 1).lane, (x.limb 2).lane, tag.toUInt64] := by
  simp [pendingLanes]

/-- **A scalar joins the queue**: its limbs and its tag are written past the waiting ones. -/
theorem duplexInput_snoc (state : KeccakState) (pending : List (E × Nat)) (ground : Option E)
    (x : E) (tag : Nat) (hlen : pending.length < 4) :
    duplexInput ⟨state, pending ++ [(x, tag)], ground⟩ =
      writeScalar (duplexInput ⟨state, pending, ground⟩) pending.length x tag.toUInt64 := by
  apply Vector.ext
  intro i hi
  have hl := length_pendingLanes pending
  simp only [duplexInput, writeScalar, Vector.getElem_ofFn, pendingLanes_snoc, lane_ofFn _ hi,
    List.getD_eq_getElem?_getD, List.getElem?_append]
  by_cases h0 : i < 4 * pending.length
  · simp [hl, h0, show i ≠ 4 * pending.length by omega, show i ≠ 4 * pending.length + 1 by omega,
      show i ≠ 4 * pending.length + 2 by omega, show i ≠ 4 * pending.length + 3 by omega]
  · by_cases h1 : i = 4 * pending.length
    · simp [hl, h1, show 4 * pending.length < 16 by omega]
    · by_cases h2 : i = 4 * pending.length + 1
      · simp [hl, h2, show 4 * pending.length + 1 < 16 by omega,
          show ¬ 4 * pending.length + 1 < 4 * pending.length by omega]
      · by_cases h3 : i = 4 * pending.length + 2
        · simp [hl, h3, show 4 * pending.length + 2 < 16 by omega,
            show ¬ 4 * pending.length + 2 < 4 * pending.length by omega]
        · by_cases h4 : i = 4 * pending.length + 3
          · simp [hl, h4, show 4 * pending.length + 3 < 16 by omega,
              show ¬ 4 * pending.length + 3 < 4 * pending.length by omega]
          · have h5 : ∃ k, i - 4 * pending.length = k + 4 := ⟨i - 4 * pending.length - 4, by omega⟩
            obtain ⟨k, hk⟩ := h5
            simp [hl, h0, h1, h2, h3, h4, hk]

/-! ## The steps keep `Holds` -/

theorem holds_seeded (iv publicInput : Digest256) :
    Holds (duplexLanes (seedInput iv publicInput)) 0 none (seeded iv publicInput) where
  lanes := by rw [seeded, duplexInput_nil, duplexLanes]
  nPending := by rw [seeded]; rfl
  bound := by rw [seeded]; exact Nat.zero_le _
  ground := by rw [seeded]

variable {lanes : KeccakState} {n : UInt64} {ground : Option E} {sponge : Sponge}

/-- `duplex` keeps `Holds`, on the verifier's `duplex`. -/
theorem holds_duplex (h : Holds lanes n ground sponge) :
    Holds (duplexLanes lanes) 0 ground ⟨keccakF1600 (duplexInput sponge), [], sponge.ground⟩ where
  lanes := by rw [duplexInput_nil, h.lanes, duplexLanes]
  nPending := rfl
  bound := Nat.zero_le _
  ground := h.ground

theorem holds_count_eq_four (h : Holds lanes n ground sponge) :
    n = 4 ↔ sponge.pending.length = rateScalars := by
  rw [← h.nPending, ← UInt64.toNat_inj]
  rfl

/-- The verifier's `absorb` on a full queue: the four waiting scalars are permuted first. -/
theorem absorb_full (x : E) (tag : Nat) (hfull : sponge.pending.length = rateScalars) :
    Id.run (absorb (m := Id) keccakF1600 sponge x tag) =
      ⟨keccakF1600 (duplexInput sponge), [(x, tag)], sponge.ground⟩ := by
  simp only [absorb, duplex, hfull, ↓reduceIte]
  rfl

/-- The verifier's `absorb` on a queue with room. -/
theorem absorb_room (x : E) (tag : Nat) (hroom : sponge.pending.length ≠ rateScalars) :
    Id.run (absorb (m := Id) keccakF1600 sponge x tag) =
      ⟨sponge.state, sponge.pending ++ [(x, tag)], sponge.ground⟩ := by
  simp only [absorb, hroom, ↓reduceIte]
  rfl

/-- `absorb` keeps `Holds`, on the verifier's `absorb`. -/
theorem holds_absorb (h : Holds lanes n ground sponge) (x : E) (tag : Nat) :
    Holds (absorbLanes lanes n x tag.toUInt64) (absorbCount n) ground
      (Id.run (absorb (m := Id) keccakF1600 sponge x tag)) := by
  by_cases hn : n = 4
  · rw [absorb_full x tag ((holds_count_eq_four h).mp hn)]
    simp only [absorbLanes, absorbCount, hn, ↓reduceIte]
    exact
      { lanes := by
          rw [← List.nil_append [(x, tag)], duplexInput_snoc _ _ _ _ _ (by decide),
            duplexInput_nil, h.lanes, duplexLanes, List.length_nil]
        nPending := rfl
        bound := (by decide : 1 ≤ rateScalars)
        ground := h.ground }
  · have hroom := mt (holds_count_eq_four h).mpr hn
    have hlt : sponge.pending.length < 4 := Nat.lt_of_le_of_ne h.bound hroom
    rw [absorb_room x tag hroom]
    simp only [absorbLanes, absorbCount, hn, ↓reduceIte]
    exact
      { lanes := by rw [duplexInput_snoc _ _ _ _ _ hlt, h.lanes, h.nPending]
        nPending := by
          have hc := h.nPending
          rw [List.length_append, List.length_singleton, UInt64.toNat_add, hc]
          simp only [UInt64.reduceToNat]
          omega
        bound := by
          rw [List.length_append, List.length_singleton]
          exact hlt
        ground := h.ground }

/-- **`observe` computes the statement's `observed`.** -/
theorem holds_observed (h : Holds lanes n ground sponge) (x : E) :
    Holds (absorbLanes lanes n x dsObserve.toUInt64) (absorbCount n) ground (observed sponge x) :=
  holds_absorb h x dsObserve

/-- The statement's `sampled` when a grind's challenge waits. -/
theorem sampled_ground {c : E} (hs : sponge.ground = some c) :
    sampled sponge = (c, { sponge with ground := none }) := by
  simp only [sampled, squeeze, hs]
  rfl

/-- The statement's `sampled` when none waits: a permutation of its own. -/
theorem sampled_fresh (hs : sponge.ground = none) :
    sampled sponge =
      (challengeOf (keccakF1600 (duplexInput sponge)),
        ⟨keccakF1600 (duplexInput sponge), [], none⟩) := by
  simp only [sampled, squeeze, duplex, hs]
  rfl

/-- **`sample` computes the statement's `sampled`**: its challenge and its sponge. -/
theorem holds_sampled (h : Holds lanes n ground sponge) :
    sampleChallenge lanes ground = (sampled sponge).1 ∧
      Holds (sampleLanes lanes ground) (sampleCount n ground) none (sampled sponge).2 := by
  have hg := h.ground
  cases hs : sponge.ground with
  | some c =>
    rw [hs] at hg
    subst hg
    rw [sampled_ground hs]
    exact ⟨rfl, ⟨h.lanes, h.nPending, h.bound, rfl⟩⟩
  | none =>
    rw [hs] at hg
    subst hg
    have hd := holds_duplex h
    rw [hs] at hd
    rw [sampled_fresh hs]
    simp only [sampleChallenge, sampleLanes, sampleCount, Option.getD_none, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte]
    exact ⟨by rw [h.lanes], hd⟩

/-- The statement's `nonceBound`: the absorbed nonce's permutation, its challenge kept. -/
theorem nonceBound_eq (nonce : UInt64) :
    nonceBound sponge nonce =
      ⟨keccakF1600 (duplexInput (Id.run (absorb (m := Id) keccakF1600 sponge
          (ofK (K.ofLane nonce)) dsPowNonce))), [],
        some (challengeOf (keccakF1600 (duplexInput (Id.run (absorb (m := Id) keccakF1600 sponge
          (ofK (K.ofLane nonce)) dsPowNonce)))))⟩ := by
  simp only [nonceBound, absorbNonce, duplex]
  rfl

/-- **`absorb_nonce` computes the statement's `nonceBound`.** -/
theorem holds_nonceBound (h : Holds lanes n ground sponge) (nonce : UInt64) :
    Holds (nonceLanes lanes n nonce) 0 (some (nonceGround lanes n nonce))
      (nonceBound sponge nonce) := by
  have ha := holds_absorb h (ofK (K.ofLane nonce)) dsPowNonce
  have hd := holds_duplex ha
  rw [nonceBound_eq]
  refine ⟨hd.lanes, hd.nPending, hd.bound, ?_⟩
  rw [nonceGround, nonceInput, ha.lanes]

end NativeProver.Transcript

end
