module

public import NativeRustcX64.SphincsVerify.Digest.Keep
public import NativeRustcX64.SphincsVerify.Digest.State
public import NativeRustcX64.SphincsVerify.Bswap

/-!
# A block reading the raw signature and the message (x86-64)

The environment of `b34` (`envExt`): the frame's regions, the first 18 bytes of the raw signature
(`sigPtr`) and the 36 bytes of the message (`msgPtr`), the last four regions read-only. It is
well formed in a state of the frame (`wfExt`), matches `s34` where `R14` is `memcpy`, `R15` the
signature and the message's pointer is at `8` (`match_ext`); after a block of it the frame's
invariant, the inputs and the frame's bytes the block did not write are kept (`frame_of_ext`,
`atCall_of_ext`, `inputs_of_ext`, `bytesAt_kept_ext`).
-/

namespace NativeRustcX64.SphincsVerifyProof.Digest

open NativeRustc NativeRustcX64.Sym

@[expose] public section

/-- The frame's regions, `R` and the message. -/
abbrev regsExt (r : Run) [Labels] : List (BitVec 64 × Nat) :=
  r.frameRegs ++ [(r.sigPtr, 18), (r.msgPtr, 36)]

/-- The environment of `b34`: regions 2 to 5 are read-only. -/
abbrev envExt (r : Run) [Labels] (m : MachineData) (ret : BitVec 64) : Env :=
  { Env.ofMachine m (regsExt r) (fun _ ↦ 0) ret with roRegions := [2, 3, 4, 5] }

end

public section

variable (r : Run) [Labels]

/-- **The frame's regions, `R` and the message** are a well-formed environment. -/
theorem wfExt (hpre : r.Pre) {m : MachineData} (hk : Kept r.m0.dmem m.dmem)
    (hS : SameOutside r.m0.dmem m.dmem r.StackArea) (ret : BitVec 64) :
    (envExt r m ret).WFRo := by
  obtain ⟨-, hnw, hA⟩ := r.sig_pre hpre
  obtain ⟨-, hnw', hA'⟩ := r.msg_pre hpre
  have hw := r.frame_wf hpre hk (fun _ ↦ 0) ret
  have hb := r.base_toNat hpre
  have hbl := r.below_toNat hpre
  have hlo : (r.base - 16#64).toNat = r.base.toNat - 16 := toNat_sub_ofNat (by omega)
  have h0 : Mapped m.dmem r.base frameRegion ∧ NoWrap r.base frameRegion :=
    ⟨hw.mapped 0 r.base frameRegion rfl, hw.noWrap 0 r.base frameRegion rfl⟩
  have h1 : Mapped m.dmem (r.base - 16#64) 16 ∧ NoWrap (r.base - 16#64) 16 :=
    ⟨hw.mapped 1 (r.base - 16#64) 16 rfl, hw.noWrap 1 (r.base - 16#64) 16 rfl⟩
  have h2 : Mapped m.dmem (gotAddr "memcpy") 8 ∧ NoWrap (gotAddr "memcpy") 8 :=
    ⟨hw.mapped 2 (gotAddr "memcpy") 8 rfl, hw.noWrap 2 (gotAddr "memcpy") 8 rfl⟩
  have h3 : Mapped m.dmem (gotAddr "memset") 8 ∧ NoWrap (gotAddr "memset") 8 :=
    ⟨hw.mapped 3 (gotAddr "memset") 8 rfl, hw.noWrap 3 (gotAddr "memset") 8 rfl⟩
  have m1 : Mapped m.dmem r.sigPtr 18 := fun i hi ↦ by
    rw [r.sig_at hpre hS i (by rw [r.hsig]; omega)]
    rfl
  have m2 : Mapped m.dmem r.msgPtr 36 := fun i hi ↦ by
    rw [r.msg_at hpre hS i (by rw [r.hmsg]; omega)]
    rfl
  refine Sym.Env.wf_of_ro ⟨h0, h1, h2, h3, ⟨m1, by dsimp only; unfold NoWrap at hnw ⊢; omega⟩,
    ⟨m2, by dsimp only; unfold NoWrap at hnw' ⊢; omega⟩, trivial⟩ ?_
  simp only [Apart, Run.sphincsStack_eq] at hA hA' hbl
  intro i j b b' n n' hro hne hi hj
  have hi6 : i < 6 := by
    have := (List.getElem?_eq_some_iff.mp hi).1
    simpa [envExt, regsExt, Run.frameRegs] using this
  have hj6 : j < 6 := by
    have := (List.getElem?_eq_some_iff.mp hj).1
    simpa [envExt, regsExt, Run.frameRegs] using this
  have hi2 : i < 2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hro
    omega
  interval_cases i <;> interval_cases j
  · exact absurd rfl hne
  · simp only [regsExt, Run.frameRegs] at hi hj; cases hi; cases hj
    exact hw.disjoint 0 1 _ _ _ _ (by decide) rfl rfl
  · simp only [regsExt, Run.frameRegs] at hi hj; cases hi; cases hj
    exact (r.got_apart_frame hpre (by simp)).symm
  · simp only [regsExt, Run.frameRegs] at hi hj; cases hi; cases hj
    exact (r.got_apart_frame hpre (by simp)).symm
  · simp only [regsExt, Run.frameRegs] at hi hj; cases hi; cases hj
    show Apart r.base frameRegion r.sigPtr 18
    unfold Apart; rw [Run.frameRegion_eq]; omega
  · simp only [regsExt, Run.frameRegs] at hi hj; cases hi; cases hj
    show Apart r.base frameRegion r.msgPtr 36
    unfold Apart; rw [Run.frameRegion_eq]; omega
  · simp only [regsExt, Run.frameRegs] at hi hj; cases hi; cases hj
    exact (hw.disjoint 0 1 _ _ _ _ (by decide) rfl rfl).symm
  · exact absurd rfl hne
  · simp only [regsExt, Run.frameRegs] at hi hj; cases hi; cases hj
    exact (r.got_apart_below hpre (by simp)).symm
  · simp only [regsExt, Run.frameRegs] at hi hj; cases hi; cases hj
    exact (r.got_apart_below hpre (by simp)).symm
  · simp only [regsExt, Run.frameRegs] at hi hj; cases hi; cases hj
    show Apart (r.base - 16#64) 16 r.sigPtr 18
    unfold Apart; omega
  · simp only [regsExt, Run.frameRegs] at hi hj; cases hi; cases hj
    show Apart (r.base - 16#64) 16 r.msgPtr 36
    unfold Apart; omega


omit [Labels] in
/-- A frame word read through any environment of the frame. -/
theorem load_wordAt (r : Run) {env : Env} {m : MachineData} {o : Nat} {v : BitVec 64}
    (hb : env.base 0 = r.base) (hm : env.mem0 = m.dmem) (hw : r.WordAt m o (UInt64.ofBitVec v)) :
    env.load 0 o 8 = v := by
  have h : BytesAt env.mem0 (env.base 0 + BitVec.ofNat 64 o)
      (LeanVM.Protocol.KeccakHash.wordBytes (UInt64.ofBitVec v)) := by
    rw [hb, hm]
    exact hw
  rw [Env.load_of_bytesAt (NativeRustc.length_wordBytes _) h, ← bytes_word]
  have hb := Sym.ofBytes_byteOf v 0 8
  simp only [Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.div_one] at hb
  rw [hb, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  have := v.isLt
  rw [BitVec.toNat_ofNat]
  omega

/-- **`s34` matches** a state of the frame with `R14` `memcpy`, `R15` the signature and the
message's pointer at `8`. -/
theorem match_ext (hpre : r.Pre) {m : MachineData} (hF : r.Frame m)
    (h14 : Run.RegIs m .r14 (Labels.label "memcpy").toBitVec) (h15 : Run.RegIs m .r15 r.sigPtr)
    (hw : r.WordAt m 8 (UInt64.ofBitVec r.msgPtr)) (ret : BitVec 64) :
    Match (envExt r m ret) s34 m := by
  apply Match.withKnownBytes
  · apply Match.withKnownBytes
    · apply match_ofMachine_ro
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
      · have e1 : rspOf m = r.base + BitVec.ofInt 64 0 := by
          simpa only [BitVec.ofInt_ofNat, BitVec.add_zero] using hF.1
        have e2 : m.regs.get64 .r15 = r.sigPtr + BitVec.ofInt 64 0 := by
          simp only [BitVec.ofInt_ofNat, BitVec.add_zero]
          exact h15
        exact ⟨e1, e2, h14, trivial⟩
      · exact trivial
      · exact trivial
      · refine ⟨Run.alias8 r, ?_, ?_, ?_, ?_, trivial⟩
        · change r.base + BitVec.ofInt 64 (-16) = (r.base - 16#64) + BitVec.ofInt 64 0
          rw [show BitVec.ofInt 64 (-16) = -16#64 by decide, show BitVec.ofInt 64 0 = 0#64 by decide]
          bv_omega
        · simp [Sym.eval, Env.base, regsExt, Run.frameRegs, gotAddr]
        · simp [Sym.eval, Env.base, regsExt, Run.frameRegs, gotAddr]
        · show Env.load _ 0 8 8 = r.msgPtr + BitVec.ofInt 64 0
          rw [load_wordAt r (m := m) (v := r.msgPtr) rfl rfl hw]
          simp
    · intro i hi
      simpa [Sym.eval, Env.base, regsExt, Run.frameRegs] using
        r.got_byte hpre hF.2.2.1 (by simp : "memcpy" ∈ _) hi
  · intro i hi
    simpa [Sym.eval, Env.base, regsExt, Run.frameRegs] using
      r.got_byte hpre hF.2.2.1 (by simp : "memset" ∈ _) hi


/-- The places a block's writes (`frameWrites`) cover are in the stack area off the saved
registers. -/
theorem written_ext (hpre : r.Pre) {m : MachineData} {ret : BitVec 64} {S : SState}
    (hw : Run.frameWrites S = true) :
    ∀ p, Written (envExt r m ret) S p → r.StackArea p ∧ ¬InRange (r.off 25736) 48 p := by
  have hb := r.base_toNat hpre
  rintro p ⟨w, hwm, b, sz, hr, h1, h2⟩
  simp only [Run.frameWrites, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hw
  rcases hw w hwm with ⟨hw0, hwn⟩ | ⟨hw1, hwn⟩
  · rw [hw0] at hr
    cases hr
    exact r.inRange_off hpre (a := 0) (n := 25736) (by decide) (by
      rw [show r.off 0 = r.base by simp [Run.off], Sym.inRange_iff (by omega)]
      omega)
  · rw [hw1] at hr
    cases hr
    have hlo : (r.base - 16#64).toNat = r.base.toNat - 16 := toNat_sub_ofNat (by omega)
    have hs := r.off_toNat hpre (a := 25736) (by decide)
    rw [hlo] at h1 h2
    rw [r.stackArea_iff hpre, Sym.inRange_iff (by rw [hs]; omega), hs]
    omega

/-- **The frame's invariant after a block** of `envExt`. -/
theorem frame_of_ext (hpre : r.Pre) {m m' : MachineData} {ret : BitVec 64} {S : SState}
    (hF : r.Frame m) (hm : Match (envExt r m ret) S m') (hwf : (envExt r m ret).WFRo)
    (hsp : S.reg .rsp = some (.ptr 0 0)) (hw : Run.frameWrites S = true) : r.Frame m' :=
  Run.Frame.of_change hF.2.1 hF.2.2.1 hF.2.2.2
    (by rw [rspOf, hm.regs .rsp _ hsp]; show r.base + BitVec.ofInt 64 0 = r.base; simp)
    (hm.sameOutside_ro hwf) (written_ext r hpre hw) (hm.kept_ro hwf)

/-- **At a call after a block** of `envExt`. -/
theorem atCall_of_ext (hpre : r.Pre) {m m' : MachineData} {ret : BitVec 64} {S : SState}
    (hF : r.Frame m) (hm : Match (envExt r m ret) S m') (hwf : (envExt r m ret).WFRo)
    (hsp : S.reg .rsp = some (.ptr 0 (-8))) (hw : Run.frameWrites S = true) : r.AtCall m' := by
  have hF' := Run.Frame.of_change hF.2.1 hF.2.2.1 hF.2.2.2 (m' := { m' with regs := m.regs }) hF.1
    (hm.sameOutside_ro hwf) (written_ext r hpre hw) (hm.kept_ro hwf)
  refine ⟨?_, hF'.2.1, hF'.2.2.1, hF'.2.2.2⟩
  rw [rspOf, hm.regs .rsp _ hsp]
  show r.base + BitVec.ofInt 64 (-8) + 8#64 = r.base
  rw [show BitVec.ofInt 64 (-8) = -8#64 by decide]
  bv_omega

/-- **Bytes a block does not write are kept**, in `envExt`. -/
theorem bytesAt_kept_ext (hpre : r.Pre) {m m' : MachineData} {ret : BitVec 64} {S : SState}
    (hm : Match (envExt r m ret) S m') (hwf : (envExt r m ret).WFRo) {o : Nat} {bs : List UInt8}
    (ho : o + bs.length ≤ 25784) (h : BytesAt m.dmem (r.off o) bs)
    (hn : Run.noWriteIn S o bs.length = true) : BytesAt m'.dmem (r.off o) bs := by
  have hb := r.base_toNat hpre
  have hoff := r.off_toNat hpre (a := o) (by omega)
  refine bytesAt_of_sameOutside h (hm.sameOutside_ro hwf) fun i hi ⟨w, hwm, b, sz, hr, h1, h2⟩ ↦ ?_
  simp only [Run.noWriteIn, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hn
  have hw := hn w hwm
  rw [Sym.toNat_add_ofNat _ _ (by omega), hoff] at h1 h2
  rcases hw with ⟨hr', hw⟩ | ⟨hr', hw⟩
  · rw [hr'] at hr
    cases hr
    omega
  · rw [hr'] at hr
    cases hr
    have hlo : (r.base - 16#64).toNat = r.base.toNat - 16 := toNat_sub_ofNat (by omega)
    rw [hlo] at h1 h2
    omega

/-- **The inputs after a block** of `envExt` whose writes miss them. -/
theorem inputs_of_ext (hpre : r.Pre) {m m' : MachineData} {ret : BitVec 64} {S : SState}
    (hm : Match (envExt r m ret) S m') (hwf : (envExt r m ret).WFRo) (hok : keepOK S = true)
    (hI : r.Inputs m) : r.Inputs m' := by
  simp only [keepOK, Bool.and_eq_true] at hok
  obtain ⟨⟨-, n1⟩, n2⟩ := hok
  exact ⟨bytesAt_kept_ext r hpre hm hwf (by rw [length_pkBytes]; omega) hI.1
      (by rw [length_pkBytes]; exact n1),
    bytesAt_kept_ext r hpre hm hwf (by rw [length_sigImage]; omega) hI.2
      (by rw [length_sigImage]; exact n2)⟩


theorem envExt_base0 (m : MachineData) (ret : BitVec 64) : (envExt r m ret).base 0 = r.base := rfl
theorem envExt_base4 (m : MachineData) (ret : BitVec 64) : (envExt r m ret).base 4 = r.sigPtr := rfl
theorem envExt_base5 (m : MachineData) (ret : BitVec 64) : (envExt r m ret).base 5 = r.msgPtr := rfl

end

end NativeRustcX64.SphincsVerifyProof.Digest
