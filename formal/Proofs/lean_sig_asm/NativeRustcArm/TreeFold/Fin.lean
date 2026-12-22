module

public import NativeRustcArm.TreeFold.Hash

/-!
# `tree_fold`: the end of a level

`fin_stage`: `b5` calls `Hasher::finalize`, leaving the hash of what the hasher absorbed at the
frame's byte 144. `b6_stage`: `b6` copies the first 20 bytes of the hash to the frame's byte 16 (the
next value), advances the path pointer and tests the level against the path's length.
-/

namespace NativeRustcArm.TreeFold

open NativeRustc NativeRustc.Keccak NativeRustcArm.Sym NativeRustcArm NativeRustcArm.Hasher
  NativeRustcArm.Sphincs.TreeFold

set_option linter.unusedSectionVars false

@[expose] public section

section
variable [Host] {k : Nat}

theorem fin_stage {m0 m : MachineData} {x21 x23 : BitVec 64} {kids adrsB A : List UInt8}
    (hp : Placed code k)
    (hfin : Spec (Kraken.Labels.label! NativeRustcArm.Common.Finalize.entryLabel) FinalizePre FinalizePost)
    (hg : Geo m0) (hst : StackOk m0 treeFoldStack) (hrc : RcAt m0 treeFoldStack)
    (hmid : Mid m0 kids adrsB x21 x23 A m) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b5Offset)) (hdat : st.data = m) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = Host.addrOf (k + b6Offset) ∧
      Ctx m0 st'.data x21 x23 ∧
      BytesAt st'.data.dmem (fAt m0 + BitVec.ofNat 64 144) (hashBytes A)) st := by
  have hbF := base_frame m [] (fAt m0)
  have hf := fAt_toNat hg
  have hs0 := hg.s
  have hlt := sp0_lt m0
  have hwf := frame_wf hg hst hmid.ctx
  have hm := match_call hg hmid.ctx
  subst hdat
  refine exec_at (hb5 hp) run_b5 hwf hpc hm fun st1 hm1 hpc1 => ?_
  have hdm1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf rfl
  have hsv1 : Saved st.data st1.data := Match.saved hm hm1 hwf rfl (by decide +kernel)
  have hc1 := hmid.ctx.same_mem hsv1 hdm1
  have hX0 : st1.data.regs.X0.toBitVec = fAt m0 + BitVec.ofNat 64 144 := by
    show (st1.data.regs.getXReg .X0).toBitVec = _
    rw [hm1.regs .X0 _ rfl]; simp only [Sym.eval, hbF]; rfl
  have hX1 : st1.data.regs.X1.toBitVec = fAt m0 + BitVec.ofNat 64 176 := by
    show (st1.data.regs.getXReg .X1).toBitVec = _
    rw [hm1.regs .X1 _ rfl]; simp only [Sym.eval, hbF]; rfl
  have hSP : st1.data.regs.SP.toNat = sp0 m0 - 624 := by
    show st1.data.regs.SP.toBitVec.toNat = _
    rw [hc1.sp, hf]
  have hsb : (stackBelow st1.data finalizeStack).toNat = sp0 m0 - 1200 := by
    unfold stackBelow
    rw [hc1.sp, toNat_sub_ofNat'' (by rw [hf]; show 576 ≤ _; omega), hf]
    show sp0 m0 - 624 - 576 = _
    omega
  have hO : (fAt m0 + BitVec.ofNat 64 144).toNat = sp0 m0 - 480 := by
    rw [fAt_add hg (by omega)]; omega
  have hH : (fAt m0 + BitVec.ofNat 64 176).toNat = sp0 m0 - 448 := by
    rw [fAt_add hg (by omega)]; omega
  have hu : finalizeStack = 576 := rfl
  have hpre : FinalizePre st1.data := by
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, hrc.2.1, ?_⟩, ⟨A, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hSP]; have := hg.al; omega
    · rw [hSP]; show 576 ≤ _; omega
    · exact hc1.fr.mapped hst (by show sp0 m0 - 1200 ≤ (stackBelow st1.data _).toNat; omega)
        (by show (stackBelow st1.data _).toNat + _ ≤ _; rw [hsb]; omega)
    · exact hc1.fr.bytesAt hrc.1 (by rw [rcBytes_length]; exact hg.rcs) (by rw [rcBytes_length]; exact hg.rcw)
    · exact rc_apart hg (by show sp0 m0 - 1200 ≤ (stackBelow st1.data finalizeStack).toNat; omega)
        (by show (stackBelow st1.data finalizeStack).toNat + finalizeStack ≤ _; rw [hsb]; omega)
    · show HasherHolds (bytesOf st1.data.dmem st1.data.regs.X1.toBitVec 344) A
      rw [hX1, hdm1]; exact hmid.holds
    · show Mapped st1.data.dmem st1.data.regs.X1.toBitVec 344
      rw [hX1]
      exact hc1.fr.mapped hst (by rw [hH]; omega) (by rw [hH]; omega)
    · show st1.data.regs.X1.toBitVec.toNat + 344 ≤ _
      rw [hX1, hH]; omega
    · show Mapped st1.data.dmem st1.data.regs.X0.toBitVec 32
      rw [hX0]
      exact hc1.fr.mapped hst (by rw [hO]; omega) (by rw [hO]; omega)
    · show st1.data.regs.X0.toBitVec.toNat + 32 ≤ _
      rw [hX0, hO]; omega
    · unfold Apart
      rw [hX0, hX1, hO, hH]; omega
    · unfold Apart
      rw [hX1, hH, hsb]; omega
    · unfold Apart
      rw [hX0, hO, hsb]; omega
    · exact apart_rc hg (by rw [hX0, hO]; omega) (by rw [hX0, hO]; omega)
  refine call_then hpc1 hfin hpre fun st2 hpc2 hpost => ?_
  obtain ⟨hbytes, hsame, hsaved⟩ := hpost
  rw [hX0] at hbytes hsame
  rw [hX1] at hbytes
  have hR : ∀ p, (InRange (fAt m0 + BitVec.ofNat 64 144) 32 p ∨
      InRange (stackBelow st1.data finalizeStack) finalizeStack p) → CallChg m0 p :=
    fun p hp => callChg_hasher hg hc1.sp (K := finalizeStack) (by show 576 ≤ 576; omega) (a := 144)
      (n := 32) (by omega) (by omega) hp
  refine Eventually.done _ ⟨hpc2, hc1.call hg hsaved hsame hR, ?_⟩
  rw [hdm1, Keccak.finalize_eq hmid.holds] at hbytes
  exact hbytes

end

end

end NativeRustcArm.TreeFold
