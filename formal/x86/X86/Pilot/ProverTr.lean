module

public import X86.Pilot.AddScalarDefs

/-!
# The prover's Fiat-Shamir state as its absorbs see it

`T`: the 25 lanes from `self + 24` and the pending count at `self + 224` (`TAt`), `absorb` as
`FiatShamirState::absorb` (`crates/fiat_shamir_prover/src/lib.rs`: a full rate permutes first, then the scalar's four
lanes `[c0, c1, 0, tag]`), `observeAll` a list of scalars absorbed in order with the tag one. `addScalar_tAt`:
`add_scalar`'s postcondition as one `absorb`.
-/

namespace X86.Pilot.ProverTr

open X86 X86.Model.Keccak X86.Pilot.PushKit

@[expose] public section

/-- The lanes and the pending count. -/
structure T where
  ln : Nat → BitVec 64
  n : Nat

/-- `t` at `self`. -/
def TAt (d : DataMem) (self : BitVec 64) (t : T) : Prop :=
  (∀ j < 25, word d (self + BitVec.ofNat 64 (24 + 8 * j)) = t.ln j) ∧
    word d (self + BitVec.ofNat 64 224) = BitVec.ofNat 64 t.n

/-- The state at `self`. -/
def tOf (d : DataMem) (self : BitVec 64) : T :=
  ⟨fun j => word d (self + BitVec.ofNat 64 (24 + 8 * j)), (word d (self + BitVec.ofNat 64 224)).toNat⟩

theorem tAt_tOf (d : DataMem) (self : BitVec 64) : TAt d self (tOf d self) :=
  ⟨fun _ _ => rfl, by simp [tOf]⟩

/-- The Keccak state of the lanes. -/
def stT (t : T) : KeccakState := Vector.ofFn fun j => UInt64.ofBitVec (t.ln j.val)

/-- A scalar's four lanes. -/
def entry (c0 c1 tag : BitVec 64) (i : Nat) : BitVec 64 := [c0, c1, 0, tag].getD i 0

/-- `FiatShamirState::absorb((c0, c1), tag)`. -/
def absorb (t : T) (c0 c1 tag : BitVec 64) : T where
  ln j := if t.n = 4 then
      (if j < 4 then entry c0 c1 tag j else if j < 16 then 0 else (lane (keccakF1600 (stT t)) j).toBitVec)
    else if 4 * t.n ≤ j ∧ j < 4 * t.n + 4 then entry c0 c1 tag (j - 4 * t.n) else t.ln j
  n := if t.n = 4 then 1 else t.n + 1

/-- The scalars `xs` (each its two limbs) observed in order. -/
def observeAll : T → List (List (BitVec 64)) → T
  | t, [] => t
  | t, x :: xs => observeAll (absorb t (x.getD 0 0) (x.getD 1 0) 1) xs

theorem absorb_n {t : T} (h : t.n ≤ 4) {c0 c1 tag : BitVec 64} : (absorb t c0 c1 tag).n ≤ 4 := by
  unfold absorb
  dsimp only
  split <;> omega

theorem observeAll_n {t : T} (h : t.n ≤ 4) (xs : List (List (BitVec 64))) : (observeAll t xs).n ≤ 4 := by
  induction xs generalizing t with
  | nil => exact h
  | cons x xs ih => exact ih (absorb_n h)

theorem observeAll_snoc (t : T) (xs : List (List (BitVec 64))) (x : List (BitVec 64)) :
    observeAll t (xs ++ [x]) = absorb (observeAll t xs) (x.getD 0 0) (x.getD 1 0) 1 := by
  induction xs generalizing t with
  | nil => rfl
  | cons y ys ih => exact ih _

section
variable [AllocModel] [XHostV]

omit [XHostV] in
/-- **`add_scalar` as one `absorb`**, the count at most four. -/
theorem addScalar_tAt {m m' : MachineData} {t : T} (ht : TAt m.dmem (AddScalar.selfOf m) t) (hn : t.n ≤ 4)
    (hq : AddScalar.Post m m') :
    TAt m'.dmem (AddScalar.selfOf m) (absorb t (AddScalar.c0Of m) (AddScalar.c1Of m) 1) := by
  have hs : FsAbsorb.selfOf m = AddScalar.selfOf m := rfl
  have hN : FsAbsorb.nOf m = t.n := by
    unfold FsAbsorb.nOf
    rw [hs, ht.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hst : FsAbsorb.stOf m = stT t := by
    unfold FsAbsorb.stOf KeccakF.lanesAt stT
    refine congrArg Vector.ofFn (funext fun j => congrArg UInt64.ofBitVec ?_)
    rw [hs, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact ht.1 j.val j.isLt
  have he : ∀ i, AddScalar.entA m i = entry (AddScalar.c0Of m) (AddScalar.c1Of m) 1 i := fun _ => rfl
  refine ⟨fun j hj => (hq.1 j hj).trans ?_, hq.2.1.trans ?_⟩
  · unfold AddScalar.laneA absorb
    simp only [hN, hst, he]
    split
    · rfl
    · split
      · rfl
      · exact ht.1 j hj
  · unfold AddScalar.nA FsAbsorb.nAfter absorb
    simp only [hN]

end

end

end X86.Pilot.ProverTr
