module

public import NativeRustcVmArm.KeccakGkr.VerifyKeccak.CommitV6Base

/-! The `first_claim` call's argument regions. -/

namespace NativeRustcVmArm.KeccakGkr.VerifyKeccak.V6

open NativeRustcArm NativeRustcVmArm.Ring NativeRustcVm.Transcript NativeVm.Model
open LeanVM.Protocol.Verifier (keccakSegmentBits keccakOutputWords)
open NativeRustcVm (Region InAny)
open NativeRustcVm.KeccakGkr (claimBytes weightsBytes scratchBytes wordWeightsOff)

@[expose] public section

def firstWriteRegions (m0 : MachineData) : List Region :=
  [⟨loc m0 1248, 8 + claimBytes⟩, ⟨scA m0, weightsBytes⟩]

def firstReadRegions [Labels] (m0 : MachineData) (inst : Array EW) : List Region :=
  [ewsRegion (instA m0) inst.size, ewsRegion (loc m0 80) keccakSegmentBits,
    ewsRegion (owAddr m0) keccakOutputWords, outputWindowsRegion,
    ewsRegion (loc m0 32) 1, ewsRegion (loc m0 3544) 1]

end

public section

variable [Labels] {m0 m : MachineData} {a : Region} {s : TState} {inst values : Array EW}

/-- The caller's scratch and readonly inputs supply the callee's regions; four live in the frame. -/
theorem commit_first_areas (h : VerifyKeccakPre a s inst values m0) (hb : Body m0 m) :
    Areas m firstClaimStack (firstWriteRegions m0) (firstReadRegions m0 inst) := by
  have ha := mainAreas h
  have hs := h.1
  have hN : 3648 + firstClaimStack ≤ verifyKeccakStack := by native_decide
  have hsc : (⟨scA m0, scratchBytes⟩ : Region) ∈ outputs m0 := by simp [outputs]
  have hip : ewsRegion (instA m0) inst.size ∈ inputs a inst values m0 := by simp [inputs]
  have hwin : outputWindowsRegion ∈ inputs a inst values m0 := by simp [inputs]
  have hsco := Areas.ok ha (.inl hsc)
  have hok : (⟨scA m0, scratchBytes⟩ : Region).Ok m.dmem := ⟨fun i hi => hb.kept _ (hsco.1 i hi), hsco.2⟩
  have houter {r : Region} (hr : r ∈ inputs a inst values m0) : r.Ok m.dmem :=
    ⟨fun i hi => hb.kept _ ((Areas.ok ha (.inr hr)).1 i hi), (Areas.ok ha (.inr hr)).2⟩
  have hlocals {o n : Nat} (hn : o + n ≤ 3648) := loc_ok hs hb hn
  have hscS := Areas.apart_stack ha hsc
  have hscCall := hb.apart hs.2.1 hscS hN
  have hframe {q : BitVec 64} {sz o n : Nat}
      (hp : Apart q sz (base m0 verifyKeccakStack) verifyKeccakStack) (hle : o + n ≤ 3648) :
      Apart q sz (loc m0 o) n := by
    have hb' := apart_frame hs.2.1 frame_le hp
    change q.toNat + sz ≤ (base m0 3648).toNat ∨ (base m0 3648).toNat + 3648 ≤ q.toNat at hb'
    change q.toNat + sz ≤ (loc m0 o).toNat ∨ (loc m0 o).toNat + n ≤ q.toNat
    rw [loc_toNat hs (by omega), base_toNat (frame_le.trans hs.2.1)] at *
    omega
  have hlocsep {i j n n' : Nat} (hi : i + n ≤ 3648) (hj : j + n' ≤ 3648)
      (hij : i + n ≤ j ∨ j + n' ≤ i) : Apart (loc m0 i) n (loc m0 j) n' := by
    change (loc m0 i).toNat + n ≤ (loc m0 j).toNat ∨ (loc m0 j).toNat + n' ≤ (loc m0 i).toNat
    rw [loc_toNat hs (by omega), loc_toNat hs (by omega)]
    omega
  have hlow {q : BitVec 64} {n : Nat} (hh : Apart (scA m0) scratchBytes q n) :
      Apart (scA m0) weightsBytes q n :=
    NativeRustcVm.Apart.mono hh le_rfl (Nat.add_le_add_left (by decide : weightsBytes ≤ scratchBytes) _) le_rfl le_rfl
  have hwords {q : BitVec 64} {n : Nat} (hh : Apart q n (scA m0) scratchBytes) :
      Apart q n (owAddr m0) (24 * keccakOutputWords) := by
    have hn : (scA m0).toNat + scratchBytes ≤ 2 ^ 64 := hok.2
    have he : wordWeightsOff + 24 * keccakOutputWords ≤ scratchBytes := by native_decide
    have hpos : 0 < 24 * keccakOutputWords := by native_decide
    change q.toNat + n ≤ (scA m0 + BitVec.ofNat 64 wordWeightsOff).toNat ∨
      (scA m0 + BitVec.ofNat 64 wordWeightsOff).toNat + 24 * keccakOutputWords ≤ q.toNat
    rw [NativeRustcVm.toNat_add_ofNat (by omega)]
    change q.toNat + n ≤ (scA m0).toNat ∨ (scA m0).toNat + scratchBytes ≤ q.toNat at hh
    omega
  have hrowApart : Apart (scA m0) weightsBytes (owAddr m0) (24 * keccakOutputWords) := by
    have hn : (scA m0).toNat + scratchBytes ≤ 2 ^ 64 := hok.2
    have he : wordWeightsOff < scratchBytes := by native_decide
    left
    change (scA m0).toNat + weightsBytes ≤ (scA m0 + BitVec.ofNat 64 wordWeightsOff).toNat
    rw [NativeRustcVm.toNat_add_ofNat (by omega)]
    exact Nat.add_le_add_left (by native_decide) _
  have hrowOk : (ewsRegion (owAddr m0) keccakOutputWords).Ok m.dmem :=
    KeccakGkr.sub_ok hok (by decide : wordWeightsOff + 24 * keccakOutputWords ≤ scratchBytes)
  unfold firstWriteRegions firstReadRegions Areas
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hlocals (by native_decide)
    · exact ⟨hok.1.mono (by decide : weightsBytes ≤ scratchBytes), hok.2.mono (by decide : weightsBytes ≤ scratchBytes)⟩
    · exact houter hip
    · exact hlocals (by native_decide)
    · exact hrowOk
    · exact houter hwin
    · exact hlocals (by native_decide)
    · exact hlocals (by native_decide)
  · simp only [NativeRustcVm.disjoint_cons_iff, NativeRustcVm.disjoint_nil, and_true, List.mem_cons,
      List.not_mem_nil, or_false, stackRegion]
    refine ⟨?_, ?_⟩
    · rintro r (rfl | rfl)
      · exact (loc_offStack hs hb (by decide : 1248 ≤ 3648) hN).symm
      · exact (hlow hscCall).symm
    · refine ⟨?_, fun _ hf ↦ hf.elim⟩
      rintro r rfl
      exact (hlow (hframe hscS (by decide : 1248 + (8 + claimBytes) ≤ 3648))).symm
  · intro w hw r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw hr
    rcases hw with rfl | rfl | rfl <;> rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only [stackRegion, ewsRegion, Region.addr, Region.size]
    · exact (hb.apart hs.2.1 (Areas.stack_rs ha hip).symm hN).symm
    · exact (loc_offStack hs hb (by decide : 80 ≤ 3648) hN).symm
    · exact hwords hscCall.symm
    · exact (hb.apart hs.2.1 (Areas.stack_rs ha hwin).symm hN).symm
    · exact (loc_offStack hs hb (by decide : 32 ≤ 3648) hN).symm
    · exact (loc_offStack hs hb (by decide : 3544 ≤ 3648) hN).symm
    · exact (hframe (Areas.stack_rs ha hip).symm (by decide : 1248 + (8 + claimBytes) ≤ 3648)).symm
    · exact hlocsep (by native_decide) (by native_decide) (.inr (by native_decide))
    · exact hwords (hframe hscS (by decide : 1248 + (8 + claimBytes) ≤ 3648)).symm
    · exact (hframe (Areas.stack_rs ha hwin).symm (by decide : 1248 + (8 + claimBytes) ≤ 3648)).symm
    · exact hlocsep (by native_decide) (by native_decide) (.inr (by native_decide))
    · exact hlocsep (by native_decide) (by native_decide) (.inl (by native_decide))
    · exact hlow (Areas.apart_rs ha hsc hip)
    · exact hlow (hframe hscS (by decide : 80 + 24 ≤ 3648))
    · exact hrowApart
    · exact hlow (Areas.apart_rs ha hsc hwin)
    · exact hlow (hframe hscS (by decide : 32 + 24 ≤ 3648))
    · exact hlow (hframe hscS (by decide : 3544 + 24 ≤ 3648))

end
end NativeRustcVmArm.KeccakGkr.VerifyKeccak.V6
