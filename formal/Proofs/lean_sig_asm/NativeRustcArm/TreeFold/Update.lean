module

public import NativeRustcArm.TreeFold.Calls

/-!
# `tree_fold`: a call of `Hasher::update`

`update_stage`: a block that sets the arguments (X0 the hasher, X1 the data, `len` bytes) and calls
`Hasher::update` takes a level (`Mid`) to the hasher having absorbed the data too. The blocks the
function has between calls change no memory.
-/

namespace NativeRustcArm.TreeFold

open NativeRustc NativeRustc.Keccak NativeRustcArm.Sym NativeRustcArm NativeRustcArm.Hasher

set_option linter.unusedSectionVars false

@[expose] public section

section
variable [Host]

theorem match_call {m0 m : MachineData} {x21 x23 : BitVec 64} (hg : Geo m0)
    (hc : Ctx m0 m x21 x23) : Match (Env.ofMachine m [(fAt m0, 624)]) callS m := by
  have hbF := base_frame m [] (fAt m0)
  have hf := fAt_toNat hg
  have := hg.al
  refine match_ofMachine ⟨rfl, fun _ => by omega, trivial⟩ ?_ ⟨?_, ?_, ?_, ?_, trivial⟩ trivial trivial
    trivial
  · rw [hc.sp]; simp only [Sym.eval, hbF]; simp
  · show (m.regs.getXReg .X19).toBitVec = _
    rw [hc.x19]; simp only [Sym.eval, hbF]; rfl
  · show (m.regs.getXReg .X25).toBitVec = _
    rw [hc.x25]; simp only [Sym.eval, hbF]; rfl
  · show (m.regs.getXReg .X29).toBitVec = _
    rw [hc.x29]; simp only [Sym.eval, hbF]; rfl
  · show (m.regs.getXReg .X28).toBitVec = _
    rw [hc.x28]; rfl

/-- A callee's changes, below the frame or in the hasher and digest, leave a range of the frame's
first 144 bytes as it is. -/
theorem keep_frame {m0 m m' : MachineData} (hg : Geo m0) {a : Nat} {bs : List UInt8}
    (h : BytesAt m.dmem (fAt m0 + BitVec.ofNat 64 a) bs) (ha : a + bs.length ≤ 144)
    {R : BitVec 64 → Prop} (hs : SameOutside m.dmem m'.dmem R) (hR : ∀ p, R p → CallChg m0 p) :
    BytesAt m'.dmem (fAt m0 + BitVec.ofNat 64 a) bs :=
  h.sameOutside hs fun i hi hr => by
    have h1 := hR _ hr
    unfold CallChg at h1
    rw [addr_add_addr, fAt_add hg (by omega)] at h1
    have := hg.s
    omega

/-- The stack below the frame and the hasher are in `CallChg`. -/
theorem callChg_hasher {m0 m : MachineData} (hg : Geo m0) (hsp : m.regs.SP.toBitVec = fAt m0)
    {K : Nat} (hK : K ≤ 576) {a n : Nat} (ha : 144 ≤ a) (han : a + n ≤ 520) {p : BitVec 64}
    (hp : InRange (fAt m0 + BitVec.ofNat 64 a) n p ∨ InRange (stackBelow m K) K p) : CallChg m0 p := by
  have := hg.s
  have := sp0_lt m0
  have hsb : (stackBelow m K).toNat = sp0 m0 - 624 - K := by
    unfold stackBelow
    rw [hsp, toNat_sub_ofNat'' (by rw [fAt_toNat hg]; omega), fAt_toNat hg]
  rcases hp with hp | hp
  · rw [inRange_iff (by rw [fAt_add hg (by omega)]; omega), fAt_add hg (by omega)] at hp
    unfold CallChg; omega
  · rw [inRange_iff (by rw [hsb]; omega), hsb] at hp
    unfold CallChg; omega

theorem update_stage {m0 m : MachineData} {x21 x23 d : BitVec 64} {len : Nat}
    {kids adrsB A : List UInt8} {ds : List Directive} {k : Nat} {S' : SState} {lbl : Label} {v1 : Sym}
    (hupd : Spec (Kraken.Labels.label! NativeRustcArm.Common.Update.entryLabel) UpdatePre UpdatePost)
    (hlbl : lbl = NativeRustcArm.Common.Update.entryLabel)
    (hg : Geo m0) (hst : StackOk m0 treeFoldStack) (hrc : RcAt m0 treeFoldStack)
    (hmid : Mid m0 kids adrsB x21 x23 A m) (hk : ds.IsInfixAt Host.prog k)
    (hx : exec ds callS = some (S', .call lbl))
    (hx0 : S'.reg .X0 = some (.ptr 0 176)) (hx1 : S'.reg .X1 = some v1)
    (hx2 : S'.reg .X2 = some (.lit len)) (hmem : S'.mem = []) (hkeep : keeps callS S' = true)
    (hv1 : v1.eval (Env.ofMachine m [(fAt m0, 624)]) = d) (hlen : len < 2 ^ 64)
    (hdw : d.toNat + len ≤ 2 ^ 64) (hdm : Mapped m.dmem d len)
    (hdc : (d.toNat + len ≤ sp0 m0 - 1200 ∨ sp0 m0 ≤ d.toNat) ∨
      (sp0 m0 - 624 ≤ d.toNat ∧ d.toNat + len ≤ sp0 m0 - 448))
    {st : MachineState} (hpc : st.pc = Host.addrOf k) (hdat : st.data = m) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = Host.addrOf (k + ds.length) ∧
      Mid m0 kids adrsB x21 x23 (A ++ bytesOf m.dmem d len) st'.data) st := by
  subst hlbl
  have hbF := base_frame m [] (fAt m0)
  have hf := fAt_toNat hg
  have hs0 := hg.s
  have hlt := sp0_lt m0
  have hwf := frame_wf hg hst hmid.ctx
  have hm := match_call hg hmid.ctx
  subst hdat
  refine exec_at hk hx hwf hpc hm fun st1 hm1 hpc1 => ?_
  have hdm1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf hmem
  have hsv1 : Saved st.data st1.data := Match.saved hm hm1 hwf rfl hkeep
  have hc1 := hmid.ctx.same_mem hsv1 hdm1
  have hX0 : st1.data.regs.X0.toBitVec = fAt m0 + BitVec.ofNat 64 176 := by
    show (st1.data.regs.getXReg .X0).toBitVec = _
    rw [hm1.regs .X0 _ hx0]; simp only [Sym.eval, hbF]; rfl
  have hX1 : st1.data.regs.X1.toBitVec = d := by
    show (st1.data.regs.getXReg .X1).toBitVec = _
    rw [hm1.regs .X1 _ hx1]; exact hv1
  have hX2 : st1.data.regs.X2.toNat = len := by
    show (st1.data.regs.getXReg .X2).toBitVec.toNat = _
    rw [hm1.regs .X2 _ hx2]; simp only [Sym.eval, BitVec.toNat_ofNat]; omega
  have hSP : st1.data.regs.SP.toNat = sp0 m0 - 624 := by
    show st1.data.regs.SP.toBitVec.toNat = _
    rw [hc1.sp, hf]
  have hsb : (stackBelow st1.data updateStack).toNat = sp0 m0 - 880 := by
    unfold stackBelow
    rw [hc1.sp, toNat_sub_ofNat'' (by rw [hf]; show 256 ≤ _; omega), hf]
    show sp0 m0 - 624 - 256 = _
    omega
  have hH : (fAt m0 + BitVec.ofNat 64 176).toNat = sp0 m0 - 448 := by
    rw [fAt_add hg (by omega)]; omega
  have hu : updateStack = 256 := rfl
  have hpre : UpdatePre st1.data := by
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, hrc.2.1, ?_⟩, ⟨A, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hSP]; have := hg.al; omega
    · rw [hSP]; show 256 ≤ _; omega
    · exact hc1.fr.mapped hst (by show sp0 m0 - 1200 ≤ (stackBelow st1.data _).toNat; rw [hsb]; omega)
        (by show (stackBelow st1.data _).toNat + _ ≤ _; rw [hsb]; omega)
    · exact hc1.fr.bytesAt hrc.1 (by rw [rcBytes_length]; exact hg.rcs) (by rw [rcBytes_length]; exact hg.rcw)
    · exact rc_apart hg (by show sp0 m0 - 1200 ≤ (stackBelow st1.data updateStack).toNat; rw [hsb]; omega)
        (by show (stackBelow st1.data updateStack).toNat + updateStack ≤ _; rw [hsb]; omega)
    · show HasherHolds (bytesOf st1.data.dmem st1.data.regs.X0.toBitVec 344) A
      rw [hX0, hdm1]; exact hmid.holds
    · show Mapped st1.data.dmem st1.data.regs.X0.toBitVec 344
      rw [hX0]
      exact hc1.fr.mapped hst (by rw [hH]; omega) (by rw [hH]; omega)
    · show st1.data.regs.X0.toBitVec.toNat + 344 ≤ _
      rw [hX0, hH]; omega
    · show Mapped st1.data.dmem st1.data.regs.X1.toBitVec st1.data.regs.X2.toNat
      rw [hX1, hX2, hdm1]; exact hdm
    · show st1.data.regs.X1.toBitVec.toNat + st1.data.regs.X2.toNat ≤ _
      rw [hX1, hX2]; exact hdw
    · unfold Apart
      rw [hX0, hX1, hX2, hH]; omega
    · unfold Apart
      rw [hX0, hH, hsb]; omega
    · unfold Apart
      rw [hX1, hX2, hsb]; omega
    · exact apart_rc hg (by rw [hX0, hH]; omega) (by rw [hX0, hH]; omega)
  refine call_then hpc1 hupd hpre fun st2 hpc2 hpost => ?_
  obtain ⟨-, hhold, hsame, hsaved⟩ := hpost
  rw [hX0] at hhold hsame
  have hR : ∀ p, (InRange (fAt m0 + BitVec.ofNat 64 176) 344 p ∨
      InRange (stackBelow st1.data updateStack) updateStack p) → CallChg m0 p :=
    fun p hp => callChg_hasher hg hc1.sp (K := updateStack) (by show 256 ≤ 576; omega) (a := 176)
      (n := 344) (by omega) (by omega) hp
  refine Eventually.done _ ⟨hpc2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hc1.call hg hsaved hsame hR
  · exact keep_frame hg (by rw [hdm1]; exact hmid.kidsAt) (by have := hmid.kidsLen; omega) hsame hR
  · exact hmid.kidsLen
  · exact keep_frame hg (by rw [hdm1]; exact hmid.adrsAt) (by have := hmid.adrsLen; omega) hsame hR
  · exact hmid.adrsLen
  · have := hhold A (by rw [hdm1]; exact hmid.holds)
    rw [hX1, hX2, hdm1] at this
    exact this

end

end

end NativeRustcArm.TreeFold
