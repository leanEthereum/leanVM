module

public import X86.Pilot.ADModel
public import X86.Pilot.FsAbsorb
public import X86.Pilot.SpongeModel

/-!
# `absorb`'s contract as `ADModel.fsAbsorb`

`absorb_fs`: `FsAbsorb.Post` makes the state at `self` (`SampleVecModel.fsOf`) `ADModel.fsAbsorb` of the entry's, so
the cuts of `aggregate_deferred_claims` carry the transcript as the model's state through each `absorb` call.
-/

namespace X86.Pilot.ADAbsorb

open X86 X86.Pilot.SampleVecModel X86.Pilot.ADModel

@[expose] public section

theorem lane_lanesAt (d : DataMem) (p : BitVec 64) {j : Nat} (hj : j < 25) :
    (X86.Model.Keccak.lane (X86.Pilot.KeccakF.lanesAt d p) j).toBitVec = X86.word d (p + BitVec.ofNat 64 (8 * j)) := by
  unfold X86.Pilot.KeccakF.lanesAt
  rw [X86.Model.Keccak.lane_ofFn hj, UInt64.toBitVec_ofBitVec]

open X86.Pilot.FsAbsorb in
/-- **`absorb`'s contract is the model's step.** -/
theorem absorb_fs [XHostV] {m m' : MachineData} (hpre : Pre m) (hq : Post m m') :
    fsOf m'.dmem (selfOf m) = fsAbsorb (fsOf m.dmem (selfOf m)) (c0Of m) (c1Of m) (tagOf m) := by
  obtain ⟨hl, hc, hf, -⟩ := hq
  have s0 := hpre.sNw
  have f0 := hpre.fNw
  have sF := hpre.sF
  unfold NoWrap at s0 f0
  unfold Apart at sF
  have hn : (fsOf m.dmem (selfOf m)).pend.toNat = nOf m := rfl
  have hk8 : Mapped m.dmem (selfOf m) 8 := hpre.sMap.mono (n' := 8) (by decide)
  have hz := X86.Pilot.SpongeModel.byte_even_of_word hk8 hpre.ground
  have hb : m'.dmem.get? (selfOf m) = m.dmem.get? (selfOf m) := by
    have := hf (selfOf m + BitVec.ofNat 64 0) (by rintro (h | h) <;> revert h <;> range_omega)
    rwa [BitVec.add_zero] at this
  have hg : (fsOf m.dmem (selfOf m)).ground = none := by
    dsimp only [fsOf]
    rw [hz]
    rfl
  have hg' : (fsOf m'.dmem (selfOf m)).ground = none := by
    dsimp only [fsOf]
    rw [hb, hz]
    rfl
  have hw : ∀ j < 25, word m.dmem (selfOf m + BitVec.ofNat 64 (24 + 8 * j)) =
      (X86.Model.Keccak.lane (fsOf m.dmem (selfOf m)).state j).toBitVec := fun j hj => by
    rw [show (fsOf m.dmem (selfOf m)).state = X86.Pilot.KeccakF.lanesAt m.dmem (selfOf m + BitVec.ofNat 64 24) from rfl,
      lane_lanesAt _ _ hj, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hst : ∀ j < 25, word m'.dmem (selfOf m + BitVec.ofNat 64 24 + BitVec.ofNat 64 (8 * j)) = laneAfter m j :=
    fun j hj => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hl j hj
  have hS : (fsOf m'.dmem (selfOf m)).state =
      Vector.ofFn fun j : Fin 25 => UInt64.ofBitVec (laneAfter m j.val) :=
    congrArg Vector.ofFn (funext fun j => congrArg UInt64.ofBitVec (hst j.val j.isLt))
  have hK : X86.Pilot.FsAbsorb.stOf m = (fsOf m.dmem (selfOf m)).state := rfl
  unfold fsAbsorb
  rw [hn]
  by_cases h4 : nOf m = 4
  · rw [ite_eq_left h4]
    refine Fs.ext ?_ (hg'.trans hg.symm) ?_
    · rw [hS]
      refine congrArg Vector.ofFn (funext fun j => congrArg UInt64.ofBitVec ?_)
      unfold laneAfter
      rw [ite_eq_left h4, hK]
      rfl
    · show word m'.dmem (selfOf m + BitVec.ofNat 64 224) = 1
      rw [hc]
      unfold nAfter
      rw [ite_eq_left h4]
      rfl
  · rw [ite_eq_right h4]
    refine Fs.ext ?_ (hg'.trans hg.symm) ?_
    · rw [hS]
      refine congrArg Vector.ofFn (funext fun j => congrArg UInt64.ofBitVec ?_)
      unfold laneAfter
      rw [ite_eq_right h4]
      by_cases hj : 4 * nOf m ≤ j.val ∧ j.val < 4 * nOf m + 4
      · rw [ite_eq_left hj, ite_eq_left hj]
        rfl
      · rw [ite_eq_right hj, ite_eq_right hj]
        exact hw j.val j.isLt
    · show word m'.dmem (selfOf m + BitVec.ofNat 64 224) = _
      rw [hc]
      unfold nAfter
      rw [ite_eq_right h4]

end

end X86.Pilot.ADAbsorb
