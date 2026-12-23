module

public import NativeRustcVmX64.KeccakGkr.SlotWeights.Zero

/-! Limb reads and writes for the cubic field operations. -/

namespace NativeRustcVmX64.KeccakGkr.SlotWeights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeVm.Model
open NativeRustcVm (EWAt ewOf)
open NativeRustcVm.Transcript (off off_off inRange_off_self inRange_off_iff)

public section

variable {m0 d d' : MachineData} {segment weights slots : Array EW}

theorem fw_ew {o : Nat} {x : EW}
    (h0 : FWord m0 d o x.c0.toBitVec) (h1 : FWord m0 d (o + 8) x.c1.toBitVec)
    (h2 : FWord m0 d (o + 16) x.c2.toBitVec) : EWAt d.dmem (off (fb m0) o) x := by
  rw [NativeRustcVm.ewAt_iff, NativeRustcVm.Transcript.off_add (fb m0) o 8,
    NativeRustcVm.Transcript.off_add (fb m0) o 16]
  simpa only [UInt64.ofBitVec_toBitVec] using And.intro h0 (And.intro h1 h2)

theorem ew_fw {o : Nat} {x : EW} (h : EWAt d.dmem (off (fb m0) o) x) :
    FWord m0 d o x.c0.toBitVec ∧ FWord m0 d (o + 8) x.c1.toBitVec ∧
      FWord m0 d (o + 16) x.c2.toBitVec := by
  rw [NativeRustcVm.ewAt_iff, NativeRustcVm.Transcript.off_add (fb m0) o 8,
    NativeRustcVm.Transcript.off_add (fb m0) o 16] at h
  simpa only [UInt64.ofBitVec_toBitVec] using h

theorem fw_mul_keep {o : Nat} {v : BitVec 64}
    (h : PreOk m0 segment weights slots) (hc : Ctx m0 0 d)
    (hp : EWMulPost d d') (hout : reg d .rdi = off (fb m0) 8)
    (ho : 32 ≤ o) (hi : o + 8 ≤ 360) (hw : FWord m0 d o v) : FWord m0 d' o v := by
  have hsp : rspOf d = fb m0 := by rw [hc.frame.sp, NativeRustcVm.Transcript.off_zero]
  have hN : frameBytes + ewMulStack ≤ slotWeightsStack := by native_decide
  have hfnw : (fb m0).toNat + 360 ≤ 2 ^ 64 := (frame_ok h hc.frame.kept).2
  have hs := hp.2.1
  rw [hout] at hs
  refine NativeRustcVm.BytesAt.of_sameOutside hw hs fun j hj hq ↦ ?_
  rw [NativeRustcVm.length_wordBytes] at hj
  rw [NativeRustcVm.Transcript.off_add] at hq
  rcases hq with hq | hq
  · change NativeRustcVm.InRange (off (fb m0) 8) 24 (off (fb m0) (o + j)) at hq
    rw [inRange_off_iff (by omega) (by native_decide)] at hq
    omega
  · exact (inRange_callee hsp h.st.2.1 h.st.1 hN hq).2
      (inRange_off_self (N := 360) (by omega) (by native_decide))

theorem Loc.keepMul (h : PreOk m0 segment weights slots) (hc : Ctx m0 0 d)
    (hp : EWMulPost d d') (hout : reg d .rdi = off (fb m0) 8) (hl : Loc m0 d segment slots) :
    Loc m0 d' segment slots := by
  intro o v ho
  exact fw_mul_keep h hc hp hout ho.bounds.1 (by have := ho.bounds.2; omega) (hl ho)

theorem rowFrame [Labels] (h : PreOk m0 segment weights slots) {f : Nat → EW}
    {rest : List (BitVec 64 × Nat)} {ret : BitVec 64} {s : SState}
    (hwf : (frameEnv m0 d frameBytes rest (fun _ ↦ 0) ret).WF)
    (hm : Match (frameEnv m0 d frameBytes rest (fun _ ↦ 0) ret) s d')
    (hr : ElemsAt d.dmem (rowA m0) f 64)
    (hw : ∀ w ∈ s.mem, w.r = 0 ∧ w.off + w.n ≤ frameBytes) :
    ElemsAt d'.dmem (rowA m0) f 64 :=
  row_keep_stack h hr (sameOutside_low hwf hm rfl (by native_decide) hw)
    (fun _ hq ↦ frame_in_stack h hq)

theorem rowMul (h : PreOk m0 segment weights slots) {f : Nat → EW}
    (hp : EWMulPost d d') (hout : reg d .rdi = off (fb m0) 8)
    (hW : ∀ q, MulWrite m0 d q → NativeRustcVm.InRange
      (stackBelow m0 slotWeightsStack) slotWeightsStack q)
    (hr : ElemsAt d.dmem (rowA m0) f 64) : ElemsAt d'.dmem (rowA m0) f 64 := by
  have hs := hp.2.1
  rw [hout] at hs
  exact row_keep_stack h hr hs hW

theorem add_limbs (a b : EW) :
    a.c0.toBitVec ^^^ b.c0.toBitVec = (a + b).c0.toBitVec ∧
    a.c1.toBitVec ^^^ b.c1.toBitVec = (a + b).c1.toBitVec ∧
    a.c2.toBitVec ^^^ b.c2.toBitVec = (a + b).c2.toBitVec := by
  cases a; cases b; exact ⟨rfl, rfl, rfl⟩

end

end NativeRustcVmX64.KeccakGkr.SlotWeights
