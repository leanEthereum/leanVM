module

public import X86Bridge.TranscriptOps

/-!
# The held challenge and the rounds' grind

Two of the transcript's carried facts (bridge-post-requirements, item 13):

* **The held challenge, from `self`'s bytes.** `ProverState`'s `Option` challenge is a tag word at `self` (zero: none,
  `grind`'s `Ground` writes one) and its limbs at `8` and `16` (`heldOf`). `PRelAt d self σ`: the state at `self`,
  its held challenge decoded from memory, holds `σ`. It reads only `self`'s first 232 bytes and the stream, so it is
  carried through any frame keeping them (`PRelAt.congr`); a contract's `ground` (tag zero) is `PRel`'s `none`
  (`prel_of_ground`), and `grind`'s contract leaves `PRelAt` of `grind`'s state (`grind_post_relAt`).
* **A round's grind.** `add_round_poly`'s contract grinds zero bits (`RoundPoly.Post`); `formal/`'s round grinds
  `roundGrind mode coeffs`, zero for at most eight coefficients (`roundGrind_zero`), so `Script.grindBits` of it is
  nothing (`grindBits_round`). Every sumcheck of `formal/`'s honest prover sends at most five coefficients a round
  (the tables' four, the GKR's `2 ^ h + 1` with `h ≤ 2`, the bus', packing's and the openings' three, the positions'
  four, WHIR's three).
-/

@[expose] public section

namespace X86Bridge.Transcript

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover
open LeanVM.FvEntry.Phases (PState grind)
open X86 X86Bridge.Hash
open X86.Pilot.ProverTr (T tOf TAt)

/-! ## The held challenge -/

/-- **The challenge `self` holds**: none where its tag word is zero, else its limbs at `8` and `16`. -/
def heldOf (d : DataMem) (self : BitVec 64) : Option (BitVec 64 × BitVec 64) :=
  if word d self = 0 then none else some (word d (self + 8#64), word d (self + 16#64))

/-- **The prover state at `self` holds `σ`**: its lanes, count and held challenge, and its stream. -/
def PRelAt (d : DataMem) (self : BitVec 64) (σ : PState) : Prop :=
  PRel (fsOfT (tOf d self) (heldOf d self)) (streamOf d self) σ

theorem heldOf_none {d : DataMem} {self : BitVec 64} (h : word d self = 0) : heldOf d self = none := by
  rw [heldOf, ite_eq_left h]

theorem heldOf_ground {d : DataMem} {self : BitVec 64} {t : T} {n : ℕ} (h : X86.Pilot.GrindN.Ground d self t n) :
    heldOf d self = some (word d (self + 8#64), word d (self + 16#64)) := by
  rw [heldOf, ite_eq_right (by rw [h.2.1]; decide)]

theorem fsOfT_cut (d : DataMem) (self : BitVec 64) (g : Option (BitVec 64 × BitVec 64)) :
    fsOfT (tOf d self) g = fsOfT (X86.Pilot.GrindN.tCut d self) g :=
  fsOfT_tOf (X86.Pilot.GrindN.tAt_tCut d self) (BitVec.isLt _) g

/-- **`PRelAt` is carried through a frame** keeping `self`'s first 232 bytes' words and the stream. -/
theorem PRelAt.congr {d d' : DataMem} {self : BitVec 64} {σ : PState}
    (hw : ∀ o, o + 8 ≤ 232 → word d' (self + BitVec.ofNat 64 o) = word d (self + BitVec.ofNat 64 o))
    (hs : streamOf d' self = streamOf d self) (h : PRelAt d self σ) : PRelAt d' self σ := by
  have h0 : word d' self = word d self := by simpa using hw 0 (by decide)
  have hheld : heldOf d' self = heldOf d self := by
    rw [heldOf, heldOf, h0, show self + 8#64 = self + BitVec.ofNat 64 8 from rfl, hw 8 (by decide),
      show self + 16#64 = self + BitVec.ofNat 64 16 from rfl, hw 16 (by decide)]
  have ht : TAt d' self (tOf d self) :=
    ⟨fun j hj => hw (24 + 8 * j) (by omega), by rw [hw 224 (by decide)]; simp [tOf]⟩
  unfold PRelAt at *
  rw [hheld, hs, fsOfT_tOf ht (BitVec.isLt _)]
  exact h

/-- **No challenge held**: at a contract's `ground` (tag zero), `PRelAt` is `PRel` with none held. -/
theorem prel_of_ground {d : DataMem} {self : BitVec 64} {σ : PState} (hg : word d self = 0) :
    PRelAt d self σ ↔ PRel (fsOfT (X86.Pilot.GrindN.tCut d self) none) (streamOf d self) σ := by
  unfold PRelAt
  rw [heldOf_none hg, fsOfT_cut]

section Contracts

variable {hA : X86.AllocModel} {hHost : X86.XHost}

/-- **`grind`'s contract in `PRelAt`**: from a state at `self` holding `σ` with no challenge held, the contract's
nonce is `grind`'s and the state at `self` after, its held challenge read from memory, holds `grind`'s. -/
theorem grind_post_relAt {K : ℕ} {m m' : MachineData} (hq : X86.Pilot.GrindN.Post K m m') {σ : PState}
    (hg : word m.dmem (X86.Pilot.AddScalar.selfOf m) = 0) (h : PRelAt m.dmem (X86.Pilot.AddScalar.selfOf m) σ)
    (hn : (X86.Pilot.GrindN.tIn m).n ≤ 4) {fuel : ℕ}
    (hf : ∃ j, j < fuel ∧ X86.Pilot.GrindN.passes (X86.Pilot.GrindN.tIn m) (X86.Pilot.GrindN.bitsOf m) j) :
    ∃ n, Id.run (grind kf (X86.Pilot.GrindN.bitsOf m) false fuel σ) = some (nonceOf n, grindState σ n) ∧
      PRelAt m'.dmem (X86.Pilot.AddScalar.selfOf m) (grindState σ n) := by
  have h' := (prel_of_ground hg).1 h
  obtain ⟨n, h1, h2⟩ := grind_post_rel hq h' hn hf
  obtain ⟨n', -, hG, -⟩ := hq
  refine ⟨n, h1, ?_⟩
  unfold PRelAt
  rw [heldOf_ground hG]
  exact h2

end Contracts

/-! ## A round's grind -/

theorem grindingBits_small : ∀ N < 9, grindingBits N = 0 := by decide

/-- **A round of at most eight coefficients grinds nothing.** -/
theorem roundGrind_zero (mode : Option E) {c : List E} (h : c.length ≤ 8) : roundGrind mode c = 0 := by
  unfold roundGrind
  apply grindingBits_small
  split <;> omega

theorem grindBits_round (mode : Option E) {c : List E} (h : c.length ≤ 8) :
    Script.grindBits (roundGrind mode c) = .ret () := by
  rw [roundGrind_zero mode h]
  rfl

end X86Bridge.Transcript

end
