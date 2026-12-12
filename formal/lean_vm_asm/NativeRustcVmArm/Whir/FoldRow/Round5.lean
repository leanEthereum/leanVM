module

public import NativeRustcVmArm.Code.Vm.EWMul.Names
public import NativeRustcVmArm.Code.Vm.FoldRow.Names
public import NativeRustcVmArm.Code.Vm.Kmul.Names
public import NativeRustcVmArm.Whir.FoldRow.Common

/-!
# `fold_row`'s round 5

`head5` (`b29` to `b32`): round 5's words, the factor's `β·x` (two `kmul`s), the
turns' count `n >>> 5` (X19, X26), the pointers. `turn5` (`b33`, `EW::mul`, `b34`): a
turn, the next or the round done. `chk5` (`b35`): the end if there were 5 rounds.
-/

namespace NativeRustcVmArm.Whir.FoldRow

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.FoldRow NativeVm.Model
open NativeRustcVm.Whir NativeRustcArm
open NativeRustcVm (Region wordOf ewOf ewsOf)

public section

variable [Host] {k : Nat}

/-- **Round 5's head.** -/
theorem head5 (hp : Placed code k) (hkmul : Spec (label NativeRustcVmArm.Vm.Kmul.entryLabel) KmulPre KmulPost)
    {m0 : MachineData} (hpre : FoldRowPre m0) {st : MachineData} (hH : Head m0 4 st) :
    Eventually (step1 Host.exe)
      (fun s ↦ (Chk m0 5 s.data ∧ s.pc = Host.addrOf (k + NativeRustcVmArm.Vm.FoldRow.b35Offset)) ∨
        (Loop m0 5 0 s.data ∧ s.pc = Host.addrOf (k + NativeRustcVmArm.Vm.FoldRow.b33Offset)))
      ⟨st, Host.addrOf (k + NativeRustcVmArm.Vm.FoldRow.b29Offset)⟩ := by
  obtain ⟨hS, hvin, hrin, hap, hR6, -⟩ := pre_parts hpre
  have hF : 128 ≤ foldRowStack := by decide
  have hkle : 128 + kmulStack ≤ foldRowStack := by decide
  obtain ⟨hfmap, hfnw, hfe⟩ := frame_ok hS hF
  have hfr := hH.fr
  have hr : 5 ≤ rnOf m0 := hH.hr
  let ra := m0.regs.X3.toBitVec
  let fb := fbOf m0
  have hrd : Readable st ra 160 := hfr.readable (Readable.mono hrin.1 (by omega))
  have hfrd : Readable st fb 128 := hfr.readable ⟨hfmap, hfnw⟩
  have hapf : Apart fb 128 ra 160 := by
    have := apart_frame hrin.2 hF hS.2.1
    have hfb : fb.toNat = m0.regs.SP.toBitVec.toNat - 128 := hfe
    have hra : ra.toNat = m0.regs.X3.toBitVec.toNat := rfl
    unfold Apart at this ⊢
    rw [hfe] at this
    omega
  -- `b29`: the round's words, `kmul(x, β₀)`
  let env1 := Env.ofMachine st [(fb, 128), (ra, 160)]
  have hwf1 : env1.WF :=
    Env.wf_of ⟨⟨hfrd.1, hfrd.2⟩, ⟨hrd.1, hrd.2⟩, trivial⟩ (List.pairwise_pair.mpr hapf)
  have hm1 : Match env1 (hdS 5) st :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hS hF rfl, rfl, fun h ↦ absurd h (by decide),
        trivial⟩
      (by rw [hfr.sp]; simp [Sym.eval, fb, fbOf])
      ⟨by
        show st.regs.X22.toBitVec = ra + BitVec.ofInt 64 0
        rw [hH.x22]; simp [ra], trivial⟩ trivial trivial trivial
  have hk1 : b29.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.FoldRow.b29Offset) := b29_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_then hk1 run_b29 hwf1 hm1 fun s1 hm2 hpc1 ↦ ?_
  have hb1 := after_eq run_b29 ▸ b29_keeps
  have hfr1 := hfr.of_regs hm1 hm2 hwf1 rfl hb1.1 hb1.2
  have hd1 : s1.data.dmem = st.dmem := hm2.dmem_eq hwf1 hb1.2
  obtain ⟨wa0, wa1, wb0, wb1⟩ := rd_words hpre hfr (r := 4) (by omega)
  have hx := spill_word hH.sp (i := 0) (by decide)
  have lx : env1.load 0 0 8 = m0.regs.X2.toBitVec :=
    load_word (show NativeRustcVm.WordAt st.dmem (fb + BitVec.ofNat 64 0) _ from by simpa using hx)
  have lr : ∀ o, env1.load 1 o 8 = (wordOf st.dmem (ra + BitVec.ofNat 64 o)).toBitVec :=
    fun o ↦ load8_eq env1 1 o
  have e0 : s1.data.regs.X0 = m0.regs.X2 := UInt64.toBitVec_inj.mp ((hm2.regs .X0 _ rfl).trans lx)
  have e1 : s1.data.regs.X1 = (rdOf m0 4).beta.c0 :=
    UInt64.toBitVec_inj.mp ((hm2.regs .X1 _ rfl).trans ((lr 144).trans (by rw [← wb0])))
  have e19 : s1.data.regs.X19 = m0.regs.X2 :=
    UInt64.toBitVec_inj.mp ((hm2.regs .X19 _ rfl).trans lx)
  have e25 : s1.data.regs.X25 = (rdOf m0 4).beta.c1 :=
    UInt64.toBitVec_inj.mp ((hm2.regs .X25 _ rfl).trans ((lr 152).trans (by rw [← wb1])))
  have e27 : s1.data.regs.X27 = (rdOf m0 4).alpha.c0 :=
    UInt64.toBitVec_inj.mp ((hm2.regs .X27 _ rfl).trans ((lr 128).trans (by rw [← wa0])))
  have e28 : s1.data.regs.X28 = (rdOf m0 4).alpha.c1 :=
    UInt64.toBitVec_inj.mp ((hm2.regs .X28 _ rfl).trans ((lr 136).trans (by rw [← wa1])))
  have e22 : s1.data.regs.X22 = m0.regs.X3 :=
    UInt64.toBitVec_inj.mp ((hm2.regs .X22 _ rfl).trans (by simp [Sym.eval, env1, ra]))
  -- `kmul(x, β₀)`
  refine call_then hpc1 hkmul (hfr1.stackOk hS rfl hkle) fun s2 hpc2 ⟨hk0, hsame2, hsv2⟩ ↦ ?_
  have hfr2 := hfr1.call hS hkle slots_le hsame2 hsv2
  have hsp2 := (hH.sp.of_dmem hd1).call hfr1 hS hkle hsame2
  have hl2 := lanes_call hpre hfr1 hkle hsame2 (show LanesAt s1.data.dmem _ _ from hd1 ▸ hH.lanes)
  -- `b30`: `kmul(x, β₁)`
  have hk2 : b30.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.FoldRow.b30Offset) := b30_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hpc2' : s2.pc = Host.addrOf (k + NativeRustcVmArm.Vm.FoldRow.b30Offset) := hpc2
  refine exec_at hk2 run_b30 (Env.wf_nil _) hpc2' (match_nil _) fun s3 hm3 hpc3 ↦ ?_
  have hb2 := after_eq run_b30 ▸ b30_keeps
  have hfr3 := hfr2.of_regs (match_nil _) hm3 (Env.wf_nil _) rfl hb2.1 hb2.2
  have hd3 : s3.data.dmem = s2.data.dmem := hm3.dmem_eq (Env.wf_nil _) hb2.2
  have f24 : s3.data.regs.X24 = kmul m0.regs.X2 (rdOf m0 4).beta.c0 :=
    (UInt64.toBitVec_inj.mp (hm3.regs .X24 _ rfl)).trans (hk0.trans (by rw [e0, e1]))
  have f0 : s3.data.regs.X0 = m0.regs.X2 :=
    (UInt64.toBitVec_inj.mp (hm3.regs .X0 _ rfl)).trans ((hsv2.1 .X19 rfl).trans e19)
  have f1 : s3.data.regs.X1 = (rdOf m0 4).beta.c1 :=
    (UInt64.toBitVec_inj.mp (hm3.regs .X1 _ rfl)).trans ((hsv2.1 .X25 rfl).trans e25)
  refine call_then hpc3 hkmul (hfr3.stackOk hS rfl hkle) fun s4 hpc4 ⟨hk1, hsame4, hsv4⟩ ↦ ?_
  have hfr4 := hfr3.call hS hkle slots_le hsame4 hsv4
  have hsp4 := (hsp2.of_dmem hd3).call hfr3 hS hkle hsame4
  have hl4 := lanes_call hpre hfr3 hkle hsame4 (show LanesAt s3.data.dmem _ _ from hd3 ▸ hl2)
  have g0 : s4.data.regs.X0 = kmul m0.regs.X2 (rdOf m0 4).beta.c1 := hk1.trans (by rw [f0, f1])
  -- the callee-saved registers from `b29`
  have c4 : ∀ r ∈ [XReg.X22, .X27, .X28], s4.data.regs.getXReg r = s1.data.regs.getXReg r := by
    intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl <;>
    exact (hsv4.1 _ rfl).trans ((Match.reg_eq (match_nil _) hm3 rfl rfl).trans (hsv2.1 _ rfl))
  -- `b31`: the turns' count
  have hk3 : b31.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.FoldRow.b31Offset) := b31_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hpc4' : s4.pc = Host.addrOf (k + NativeRustcVmArm.Vm.FoldRow.b31Offset) := hpc4
  let env5 := Env.ofMachine s4.data [(fb, 128)]
  have hwf5 : env5.WF := wf_one (hfr4.readable ⟨hfmap, hfnw⟩).1 hfnw
  have hm5 : Match env5 frS s4.data :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hS hF rfl, trivial⟩
      (by rw [hfr4.sp]; simp [Sym.eval, fb, fbOf]) trivial trivial trivial trivial
  refine exec_at hk3 run_b31 hwf5 hpc4' hm5 fun s5 hm6 hpc5 ↦ ?_
  have hb3 := after_eq run_b31 ▸ b31_keeps
  have hfr5 := hfr4.of_regs hm5 hm6 hwf5 rfl hb3.1 hb3.2
  have hd5 : s5.data.dmem = s4.data.dmem := hm6.dmem_eq hwf5 hb3.2
  have ln : env5.load 0 8 8 = m0.regs.X1.toBitVec :=
    load_word (show NativeRustcVm.WordAt s4.data.dmem (fb + BitVec.ofNat 64 8) m0.regs.X1 from
      spill_word hsp4 (i := 1) (by decide))
  have h19 : (s5.data.regs.getXReg .X19).toBitVec.toNat = nOf m0 >>> 5 := by
    rw [hm6.regs .X19 _ rfl]
    sym_simp
    rw [lsr_toNat _ (by decide), ln]
    rfl
  have hc : (SBool.cmp .eq .W64 (.un (.ubfm 5 63) .W64 (.load 0 8 8)) (.lit 0)).eval env5 =
      decide (nOf m0 >>> 5 = 0) := by
    sym_simp
    rw [bv_beq_toNat, lsr_toNat _ (by decide), ln]
    exact decide_eq_decide.mpr (by simp [nOf])
  simp only [PcOk] at hpc5
  rw [hc] at hpc5
  have c5 : ∀ r ∈ [XReg.X22, .X24, .X27, .X28], s5.data.regs.getXReg r =
      s4.data.regs.getXReg r := by
    intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> exact Match.reg_eq hm5 hm6 rfl rfl
  have x22 : s5.data.regs.X22 = m0.regs.X3 :=
    ((c5 .X22 (by simp)).trans (c4 .X22 (by simp))).trans e22
  by_cases hz : nOf m0 >>> 5 = 0
  · -- no turn
    simp only [hz, decide_true, ↓reduceIte] at hpc5
    rw [show Labels.label NativeRustcVmArm.Vm.FoldRow.label_20 = Host.addrOf (k + NativeRustcVmArm.Vm.FoldRow.b35Offset) from hp.label (j := NativeRustcVmArm.Vm.FoldRow.b35Offset) NativeRustcVmArm.Vm.FoldRow.label_20_at] at hpc5
    refine .done _ (.inl ⟨⟨hfr5, hsp4.of_dmem hd5, x22, h19, ?_, hr⟩, hpc5⟩)
    rw [memOf_succ, hz, foldPart_zero, hd5]
    exact hl4
  simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc5
  -- `b32`: the pointers
  have hk4 : b32.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.FoldRow.b32Offset) := b32_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hpc5' : s5.pc = Host.addrOf (k + NativeRustcVmArm.Vm.FoldRow.b32Offset) := hpc5
  let env6 := Env.ofMachine s5.data [(fb, 128)]
  have hwf6 : env6.WF := wf_one (hfr5.readable ⟨hfmap, hfnw⟩).1 hfnw
  have hm7 : Match env6 frS s5.data :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hS hF rfl, trivial⟩
      (by rw [hfr5.sp]; simp [Sym.eval, fb, fbOf]) trivial trivial trivial trivial
  refine exec_at hk4 run_b32 hwf6 hpc5' hm7 fun s6 hm8 hpc6 ↦ ?_
  have hb4 := after_eq run_b32 ▸ b32_keeps
  have hfr6 := hfr5.of_regs hm7 hm8 hwf6 rfl hb4.1 hb4.2
  have hd6 : s6.data.dmem = s5.data.dmem := hm8.dmem_eq hwf6 hb4.2
  have lv : env6.load 0 24 8 = m0.regs.X0.toBitVec :=
    load_word (show NativeRustcVm.WordAt s5.data.dmem (fb + BitVec.ofNat 64 24) m0.regs.X0 from
      hd5 ▸ spill_word hsp4 (i := 3) (by decide))
  have c6 : ∀ r ∈ [XReg.X19, .X22, .X24, .X27, .X28], s6.data.regs.getXReg r =
      s5.data.regs.getXReg r := by
    intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact Match.reg_eq hm7 hm8 rfl rfl
  have hpc6' : s6.pc = Host.addrOf (k + NativeRustcVmArm.Vm.FoldRow.b33Offset) := by
    simp only [PcOk] at hpc6
    exact hpc6
  refine .done _ (.inr ⟨⟨hfr6, (hsp4.of_dmem hd5).of_dmem hd6, (c6 .X22 (by simp)).trans x22, ?_, ?_,
    ?_, by omega, ?_, ?_, ?_, hr⟩, hpc6'⟩)
  · -- the factor
    have h24 : s6.data.regs.X24 = kmul m0.regs.X2 (rdOf m0 4).beta.c0 :=
      ((c6 .X24 (by simp)).trans ((c5 .X24 (by simp)).trans (hsv4.1 .X24 rfl))).trans f24
    have h25 : s6.data.regs.X25 = kmul m0.regs.X2 (rdOf m0 4).beta.c1 :=
      (UInt64.toBitVec_inj.mp (hm8.regs .X25 _ rfl)).trans
        ((Match.reg_eq (r := .X0) hm5 hm6 rfl rfl).trans g0)
    have h27 : s6.data.regs.X27 = (rdOf m0 4).alpha.c0 :=
      ((c6 .X27 (by simp)).trans ((c5 .X27 (by simp)).trans (c4 .X27 (by simp)))).trans e27
    have h28 : s6.data.regs.X28 = (rdOf m0 4).alpha.c1 :=
      ((c6 .X28 (by simp)).trans ((c5 .X28 (by simp)).trans (c4 .X28 (by simp)))).trans e28
    rw [h27, h28]
    exact fac_eq h24 h25
  · show (s6.data.regs.getXReg .X19).toBitVec.toNat = _
    rw [c6 .X19 (by simp)]
    exact h19
  · show (s6.data.regs.getXReg .X26).toBitVec.toNat + 0 = _
    rw [hm8.regs .X26 _ rfl]
    exact h19
  · refine (hm8.regs .X29 _ rfl).trans ?_
    sym_simp
    rw [lv]
    rfl
  · refine (hm8.regs .X20 _ rfl).trans ?_
    sym_simp
    rw [lv]
    rfl
  · rw [foldPart_zero, hd6, hd5]
    exact hl4

/-- **A turn of round 5** (`b33`, `EW::mul`, `b34`): the next turn, or the round done. -/
theorem turn5 (hp : Placed code k) (hmul : Spec (label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {m0 : MachineData} (hpre : FoldRowPre m0) {i : Nat} {st : MachineData}
    (hL : Loop m0 5 i st) :
    Eventually (step1 Host.exe)
      (fun s ↦ (Chk m0 5 s.data ∧ s.pc = Host.addrOf (k + NativeRustcVmArm.Vm.FoldRow.b35Offset)) ∨
        (Loop m0 5 (i + 1) s.data ∧ s.pc = Host.addrOf (k + NativeRustcVmArm.Vm.FoldRow.b33Offset)))
      ⟨st, Host.addrOf (k + NativeRustcVmArm.Vm.FoldRow.b33Offset)⟩ := by
  obtain ⟨hS, hvin, -, -, -, hn⟩ := pre_parts hpre
  have hmle : 128 + ewMulStack ≤ foldRowStack := by decide
  have hi := hL.hi
  have h32 := shr_le hn (r := 5) (by decide)
  have hl1 : LanesAt st.dmem (vOf m0) (foldPart m0.regs.X2 (rdOf m0 4) i (memOf m0 4)) :=
    hL.lanes
  -- `b33`: lanes `2i`, `2i + 1`, `EW::mul`
  let x := m0.regs.X2
  let rd := rdOf m0 4
  let old := memOf m0 4
  let a := vOf m0 + BitVec.ofNat 64 (32 * i)
  have hrd : Readable st a 32 := hL.fr.readable (Readable.sub hvin.1 (by omega))
  let env2 := Env.ofMachine st [(a, 32)]
  have hwf2 : env2.WF := wf_one hrd.1 hrd.2
  have hm2 : Match env2 ldS st := match_one <| by
    show st.regs.X20.toBitVec = _
    rw [hL.x20, show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 from rfl, addr_add]
  have hk1 : b33.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.FoldRow.b33Offset) := b33_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_then hk1 run_b33 hwf2 hm2 fun s2 hm3 hpc2 ↦ ?_
  have hb1 := after_eq run_b33 ▸ b33_keeps
  have hfr2 := hL.fr.of_regs hm2 hm3 hwf2 rfl hb1.1 hb1.2
  have hd2 : s2.data.dmem = st.dmem := hm3.dmem_eq hwf2 hb1.2
  have hf : ewOf st.dmem a = old (2 * i) := by
    have := hl1 (2 * i) (by omega)
    rw [foldPart_old _ _ _ (by omega), show 16 * (2 * i) = 32 * i by omega] at this
    exact this
  have hg : ewOf st.dmem (a + BitVec.ofNat 64 16) = old (2 * i + 1) := by
    have := hl1 (2 * i + 1) (by omega)
    rw [foldPart_old _ _ _ (by omega), show 16 * (2 * i + 1) = 32 * i + 16 by omega,
      ← addr_add] at this
    exact this
  have lw : ∀ o, env2.load 0 o 8 = (wordOf st.dmem (a + BitVec.ofNat 64 o)).toBitVec :=
    fun o ↦ load8_eq env2 0 o
  have x2 : s2.data.regs.X2 = (old (2 * i)).c0 := UInt64.toBitVec_inj.mp <|
    (hm3.regs .X2 _ rfl).trans ((lw 0).trans (by rw [NativeRustcVm.addr_add_zero, ← hf]; rfl))
  have x3 : s2.data.regs.X3 = (old (2 * i)).c1 := UInt64.toBitVec_inj.mp <|
    (hm3.regs .X3 _ rfl).trans ((lw 8).trans (by rw [← hf]; rfl))
  have g0 : s2.data.regs.X21 = (old (2 * i + 1)).c0 := UInt64.toBitVec_inj.mp <|
    (hm3.regs .X21 _ rfl).trans ((lw 16).trans (by rw [← hg]; rfl))
  have g1 : s2.data.regs.X23 = (old (2 * i + 1)).c1 := UInt64.toBitVec_inj.mp <|
    (hm3.regs .X23 _ rfl).trans ((lw 24).trans (by
      rw [← hg]
      show (wordOf st.dmem (vOf m0 + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 24)).toBitVec =
        (wordOf st.dmem (vOf m0 + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 16 +
          BitVec.ofNat 64 8)).toBitVec
      rw [addr_add, addr_add, addr_add, show 32 * i + 16 + 8 = 32 * i + 24 by omega]))
  have hfac0 : st.regs.X24 ^^^ st.regs.X27 = (foldFactor x rd).c0 := congrArg EW.c0 hL.fac
  have hfac1 : st.regs.X25 ^^^ st.regs.X28 = (foldFactor x rd).c1 := congrArg EW.c1 hL.fac
  have x0 : s2.data.regs.X0 = (foldFactor x rd).c0 := by
    apply UInt64.toBitVec_inj.mp
    refine (hm3.regs .X0 _ rfl).trans ?_
    sym_simp
    show (st.regs.getXReg .X24).toBitVec ^^^ (st.regs.getXReg .X27).toBitVec = _
    rw [← UInt64.toBitVec_xor]
    exact congrArg UInt64.toBitVec hfac0
  have x1 : s2.data.regs.X1 = (foldFactor x rd).c1 := by
    apply UInt64.toBitVec_inj.mp
    refine (hm3.regs .X1 _ rfl).trans ?_
    sym_simp
    show (st.regs.getXReg .X25).toBitVec ^^^ (st.regs.getXReg .X28).toBitVec = _
    rw [← UInt64.toBitVec_xor]
    exact congrArg UInt64.toBitVec hfac1
  have x20 : (s2.data.regs.getXReg .X20).toBitVec =
      vOf m0 + BitVec.ofNat 64 (32 * (i + 1) + 16) := by
    have h : (s2.data.regs.getXReg .X20).toBitVec = a + BitVec.ofInt 64 48 := hm3.regs .X20 _ rfl
    rw [h, show BitVec.ofInt 64 48 = BitVec.ofNat 64 48 from rfl, addr_add,
      show 32 * i + 48 = 32 * (i + 1) + 16 by omega]
  refine call_then hpc2 hmul (hfr2.stackOk hS rfl hmle) fun s3 hpc3 ⟨hp0, hp1, hsame3, hsv3⟩ ↦ ?_
  have hfr3 := hfr2.call hS hmle slots_le hsame3 hsv3
  have hsp3 := (hL.sp.of_dmem hd2).call hfr2 hS hmle hsame3
  have hl3 := lanes_call hpre hfr2 hmle hsame3 (show LanesAt s2.data.dmem _ _ from hd2 ▸ hl1)
  have hF : (⟨s2.data.regs.X0, s2.data.regs.X1⟩ : EW) = foldFactor x rd := by rw [x0, x1]
  have hFv : (⟨s2.data.regs.X2, s2.data.regs.X3⟩ : EW) = old (2 * i) := by rw [x2, x3]
  rw [hF, hFv] at hp0 hp1
  -- `b34`: store lane `i`, count
  let a7 := vOf m0 + BitVec.ofNat 64 (16 * i)
  have hrd7 : Readable s3.data a7 16 := hfr3.readable (Readable.sub hvin.1 (by omega))
  let env4 := Env.ofMachine s3.data [(a7, 16)]
  have hwf4 : env4.WF := wf_one hrd7.1 hrd7.2
  have hm4 : Match env4 stS s3.data := match_one <| by
    rw [hsv3.1 .X29 rfl, Match.reg_eq hm2 hm3 rfl rfl]
    show st.regs.X29.toBitVec = _
    rw [hL.x29, show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, addr_add]
  have hk2 : b34.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.FoldRow.b34Offset) := b34_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hpc3' : s3.pc = Host.addrOf (k + NativeRustcVmArm.Vm.FoldRow.b34Offset) := hpc3
  refine exec_at hk2 run_b34 hwf4 hpc3' hm4 fun s4 hm5 hpc4 ↦ ?_
  have hb2 := after_eq run_b34 ▸ b34_keeps
  have hfr4 := hfr3.of_block hm4 hm5 hwf4 rfl hb2.1 (r := 0) rfl le_rfl hb2.2
    (fun p h ↦ .inl ⟨_, List.mem_singleton_self _,
      (show InRange (vOf m0) 1024 p from NativeRustcVm.InRange.of_sub h hvin.1.2 (by omega))⟩)
    (fun q hq j hj ↦ by
      rw [addr_add]
      exact frame_not_lane hpre (i := i) (by omega) _ (by have := slots_le q hq; omega))
  have hsame4 := same_region hm5 hwf4 (r := 0) rfl hb2.2
  let new := old (2 * i + 1) + foldFactor x rd * old (2 * i)
  have h0' : s3.data.regs.X21 = (old (2 * i + 1)).c0 := (hsv3.1 .X21 rfl).trans g0
  have h1' : s3.data.regs.X23 = (old (2 * i + 1)).c1 := (hsv3.1 .X23 rfl).trans g1
  have heAt : NativeRustcVm.EWAt s4.data.dmem a7 new := by
    rw [NativeRustcVm.ewAt_iff]
    constructor
    · have := Match.wordAt_write hm5 (r := 0) (o := 0) rfl (by decide)
        (v := .bin .eor .W64 (.reg .X0) (.reg .X21)) (by decide)
      rw [NativeRustcVm.addr_add_zero] at this
      sym_simp at this
      convert this using 1
      show _ = UInt64.ofBitVec ((s3.data.regs.getXReg .X0).toBitVec ^^^
        (s3.data.regs.getXReg .X21).toBitVec)
      rw [← UInt64.toBitVec_xor, UInt64.ofBitVec_toBitVec]
      show (old (2 * i + 1)).c0 ^^^ (EW.mul (foldFactor x rd) (old (2 * i))).c0 = _
      rw [UInt64.xor_comm]
      exact congrArg₂ (· ^^^ ·) hp0.symm h0'.symm
    · have := Match.wordAt_write hm5 (r := 0) (o := 8) rfl (by decide)
        (v := .bin .eor .W64 (.reg .X1) (.reg .X23)) (by decide)
      sym_simp at this
      convert this using 1
      show _ = UInt64.ofBitVec ((s3.data.regs.getXReg .X1).toBitVec ^^^
        (s3.data.regs.getXReg .X23).toBitVec)
      rw [← UInt64.toBitVec_xor, UInt64.ofBitVec_toBitVec]
      show (old (2 * i + 1)).c1 ^^^ (EW.mul (foldFactor x rd) (old (2 * i))).c1 = _
      rw [UInt64.xor_comm]
      exact congrArg₂ (· ^^^ ·) hp1.symm h1'.symm
  have hl4 : LanesAt s4.data.dmem (vOf m0) (foldPart x rd (i + 1) old) := by
    rw [foldPart_succ _ _ _ (by omega)]
    exact hl3.store hvin.1.2 (by omega) hsame4 heAt
  have hsp4 := hsp3.of_same hsame4 fun j hj ↦ frame_not_lane hpre (i := i) (by omega) j (by omega)
  -- the registers
  have ch : ∀ r ∈ [XReg.X19, .X22, .X24, .X25, .X27, .X28], s4.data.regs.getXReg r =
      st.regs.getXReg r := by
    intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact (Match.reg_eq hm4 hm5 rfl rfl).trans ((hsv3.1 _ rfl).trans (Match.reg_eq hm2 hm3 rfl rfl))
  have h26 : (s3.data.regs.getXReg .X26).toBitVec.toNat + i = nOf m0 >>> 5 := by
    rw [hsv3.1 .X26 rfl, Match.reg_eq hm2 hm3 rfl rfl]
    exact hL.x26
  have hc : (SBool.cmp .eq .W64 (.reg .X26) (.lit 1)).not.eval env4 =
      decide (i + 1 ≠ nOf m0 >>> 5) := by
    sym_simp
    rw [Env.ofMachine_regs, bv_beq_toNat]
    show (!decide ((s3.data.regs.getXReg .X26).toBitVec.toNat = 1)) = _
    have e : (s3.data.regs.getXReg .X26).toBitVec.toNat = 1 ↔ i + 1 = nOf m0 >>> 5 := by omega
    simp only [e, ne_eq, decide_not]
  simp only [PcOk] at hpc4
  rw [hc] at hpc4
  have x22 : s4.data.regs.X22 = m0.regs.X3 := (ch .X22 (by simp)).trans hL.x22
  have x19 : s4.data.regs.X19.toNat = nOf m0 >>> 5 := by
    rw [show s4.data.regs.X19 = st.regs.X19 from ch .X19 (by simp)]
    exact hL.x19
  by_cases hl : i + 1 = nOf m0 >>> 5
  · simp only [show decide (i + 1 ≠ nOf m0 >>> 5) = false from decide_eq_false (by simpa using hl),
      Bool.false_eq_true, ↓reduceIte] at hpc4
    have hpc4' : s4.pc = Host.addrOf (k + NativeRustcVmArm.Vm.FoldRow.b35Offset) := hpc4
    refine .done _ (.inl ⟨⟨hfr4, hsp4, x22, x19, ?_, hL.hr⟩, hpc4'⟩)
    show LanesAt _ _ (foldPart m0.regs.X2 (rdOf m0 4) (nOf m0 >>> 5) (memOf m0 4))
    rw [← hl]
    exact hl4
  · simp only [show decide (i + 1 ≠ nOf m0 >>> 5) = true from decide_eq_true hl, ↓reduceIte] at hpc4
    rw [show Labels.label NativeRustcVmArm.Vm.FoldRow.label_19 = Host.addrOf (k + NativeRustcVmArm.Vm.FoldRow.b33Offset) from hp.label (j := NativeRustcVmArm.Vm.FoldRow.b33Offset) NativeRustcVmArm.Vm.FoldRow.label_19_at] at hpc4
    refine .done _ (.inr ⟨⟨hfr4, hsp4, x22, ?_, x19, ?_, by omega, ?_, ?_, hl4, hL.hr⟩, hpc4⟩)
    · rw [show s4.data.regs.X24 = st.regs.X24 from ch .X24 (by simp),
        show s4.data.regs.X25 = st.regs.X25 from ch .X25 (by simp),
        show s4.data.regs.X27 = st.regs.X27 from ch .X27 (by simp),
        show s4.data.regs.X28 = st.regs.X28 from ch .X28 (by simp)]
      exact hL.fac
    · have h := hm5.regs .X26 _ rfl
      sym_simp at h
      rw [Env.ofMachine_regs] at h
      show (s4.data.regs.getXReg .X26).toBitVec.toNat + (i + 1) = _
      rw [h, toNat_sub_ofNat (by omega)]
      omega
    · have h : (s4.data.regs.getXReg .X29).toBitVec = a7 + BitVec.ofInt 64 24 := hm5.regs .X29 _ rfl
      show (s4.data.regs.getXReg .X29).toBitVec = _
      rw [h, show BitVec.ofInt 64 24 = BitVec.ofNat 64 24 from rfl, addr_add,
        show 16 * i + 24 = 16 * (i + 1) + 8 by omega]
    · show (s4.data.regs.getXReg .X20).toBitVec = _
      rw [Match.reg_eq hm4 hm5 rfl rfl, hsv3.1 .X20 rfl]
      exact x20

/-- **After round 5** (`b35`): the end, or round 6. -/
theorem chk5 (hp : Placed code k) {m0 : MachineData} (hpre : FoldRowPre m0) {st : MachineData}
    (hC : Chk m0 5 st) :
    Eventually (step1 Host.exe)
      (fun s ↦ (Fin m0 s.data ∧ s.pc = Host.addrOf (k + NativeRustcVmArm.Vm.FoldRow.b44Offset)) ∨
        (Head m0 5 s.data ∧ s.pc = Host.addrOf (k + NativeRustcVmArm.Vm.FoldRow.b36Offset)))
      ⟨st, Host.addrOf (k + NativeRustcVmArm.Vm.FoldRow.b35Offset)⟩ := by
  obtain ⟨hS, -, -, -, -⟩ := pre_parts hpre
  have hF : 128 ≤ foldRowStack := by decide
  obtain ⟨hfmap, hfnw, -⟩ := frame_ok hS hF
  have hfr := hC.fr
  let env := Env.ofMachine st [(fbOf m0, 128)]
  have hwf : env.WF := wf_one (hfr.readable ⟨hfmap, hfnw⟩).1 hfnw
  have hm : Match env frS st :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hS hF rfl, trivial⟩
      (by rw [hfr.sp]; simp [Sym.eval, fbOf]) trivial trivial trivial trivial
  have hk : b35.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.FoldRow.b35Offset) := b35_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_then hk run_b35 hwf hm fun s1 hm1 hpc1 ↦ ?_
  have hb := after_eq run_b35 ▸ b35_keeps
  have hfr1 := hfr.of_regs hm hm1 hwf rfl hb.1 hb.2
  have hd1 : s1.data.dmem = st.dmem := hm1.dmem_eq hwf hb.2
  have lr : env.load 0 16 8 = m0.regs.X4.toBitVec :=
    load_word (show NativeRustcVm.WordAt st.dmem (fbOf m0 + BitVec.ofNat 64 16) m0.regs.X4 from
      spill_word hC.sp (i := 2) (by decide))
  have hc : (SBool.cmp .eq .W64 (.load 0 16 8) (.lit 5)).eval env = decide (rnOf m0 = 5) := by
    sym_simp
    rw [bv_beq_toNat, lr]
    exact decide_eq_decide.mpr (by simp [rnOf])
  simp only [PcOk] at hpc1
  rw [hc] at hpc1
  have e19 : s1.data.regs.X19 = st.regs.X19 := Match.reg_eq (r := .X19) hm hm1 rfl rfl
  by_cases h2 : rnOf m0 = 5
  · simp only [show decide (rnOf m0 = 5) = true from decide_eq_true h2, ↓reduceIte] at hpc1
    rw [show Labels.label NativeRustcVmArm.Vm.FoldRow.label_25 = Host.addrOf (k + NativeRustcVmArm.Vm.FoldRow.b44Offset) from hp.label (j := NativeRustcVmArm.Vm.FoldRow.b44Offset) NativeRustcVmArm.Vm.FoldRow.label_25_at] at hpc1
    refine .done _ (.inl ⟨⟨hfr1, ?_, ?_, ?_⟩, hpc1⟩)
    · exact hd1 ▸ (spill_word hC.sp (i := 3) (by decide) :
        NativeRustcVm.WordAt st.dmem (fbOf m0 + BitVec.ofNat 64 24) m0.regs.X0)
    · rw [e19, h2, ← hC.x19]
      exact ⟨fun h ↦ by rw [h]; rfl, fun h ↦ UInt64.toNat.inj (by rw [h]; rfl)⟩
    · rw [h2, hd1]
      exact hC.lanes
  · simp only [show decide (rnOf m0 = 5) = false from decide_eq_false h2, Bool.false_eq_true,
      ↓reduceIte] at hpc1
    have hpc1' : s1.pc = Host.addrOf (k + NativeRustcVmArm.Vm.FoldRow.b36Offset) := hpc1
    refine .done _ (.inr ⟨⟨hfr1, hC.sp.of_dmem hd1, (Match.reg_eq (r := .X22) hm hm1 rfl rfl).trans
      hC.x22, hd1 ▸ hC.lanes, by have := hC.hr; omega⟩, hpc1'⟩)

end

end NativeRustcVmArm.Whir.FoldRow
