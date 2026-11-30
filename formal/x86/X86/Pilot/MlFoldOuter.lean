module

public import X86.Pilot.MlFoldRet

/-!
# `multilinear::fold`: the outer loop's head

At 93 the capacity always holds another row (`reserve` is never called) and `width` is positive: the inner head with
none of the row done.
-/

namespace X86.Pilot.MlFold

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Multilinear_fold

@[expose] public section

/-- The challenge's words, the variables of the loops' environments. -/
def tv (m : MachineData) (x : Nat) : BitVec 64 := if x = 0 then t0Of m else t1Of m

section
variable [AllocModel] [XHost]

/-- The environment at the outer head: the frame. -/
abbrev EO (m d : MachineData) : Env := Env.ofMachine d [(B m, 152)] (tv m) 0

omit [AllocModel] [XHost] in
/-- A row more fits the capacity. -/
theorem row_fits (m : MachineData) {p : Nat} (hp : p < pairsOf m) : p * wOf m + wOf m ≤ capOf m := by
  have h1 : (p + 1) * wOf m ≤ pairsOf m * wOf m := Nat.mul_le_mul_right _ hp
  have h2 := len_le_cap m
  rw [Nat.succ_mul] at h1
  unfold lenOf at h2
  omega

omit [AllocModel] [XHost] in
theorem cap_lt (m : MachineData) (hpre : 16 * nOf m < 2 ^ 63) : capOf m < 2 ^ 60 := by
  unfold capOf
  omega

/-- **The outer head**: the inner head with none of row `p` done. -/
theorem outer {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {blk : BitVec 64} {p : Nat}
    {st : MachineState} (hH : OH k m blk p st) : Eventually (stepX) (IH k m blk p 0) st := by
  have hs := hpre.stk
  have hw1 := hpre.w1
  have hwl := hpre.wLt
  have hcl := cap_lt m hpre.nLt
  have hfit := row_fits m hH.lp.lt
  have hk := hH.cf.kept
  let E := EO m st.data
  have hwf : E.WF := Env.wf_of ⟨⟨hs.frame.1.of_kept hk, hs.frame.2⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SO st.data := by
    have h0 : Match E (init [152] [(.rsp, .ptr 0 8)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hH.lp.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
    exact ((h0.withVReg .mm5 (hH.lp.v5.trans (cV_eval m E rfl rfl).symm)).withVReg .mm6
      (hH.lp.v6.trans (c2V_eval m E rfl rfl).symm)).withVReg .mm7 (hH.lp.v7.trans (LayerMulAdd.tV_val E).symm)
  have hcx : (Sym.reg .rcx).eval E = BitVec.ofNat 64 (wOf m) := hH.lp.rcx.trans (ofNat_toNat64 _)
  have hsub : (Sym.bin .sub .W64 (.reg .r11) (.reg .rsi)).eval E = BitVec.ofNat 64 (capOf m - p * wOf m) := by
    show BinOp.apply .sub .W64 (reg st.data .r11) (reg st.data .rsi) = _
    rw [sub_eval, hH.lp.r11, hH.lp.rsi, sub_nat _ _ (by omega) (by omega)]
  have hw0 : ∀ b : Bool, (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rcx) (.reg .rcx)) (.lit 0)).eval E = b →
      b = false := by
    intro b hb
    simp only [SBool.eval, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.and_self] at hb
    rw [show E.regs .rcx = BitVec.ofNat 64 (wOf m) from hcx, show (0#64) = BitVec.ofNat 64 0 from rfl,
      eq_nat _ _ (by omega) (by omega)] at hb
    rw [← hb]
    simp only [decide_eq_false_iff_not]
    omega
  ok_split wO_ok with hax1 hsp1 h121 h131 h151 hk1 hv51 hv61 hv71 hw241 hww1 hr1 hax2 hdx2 hdi2 hbp2 hsp2 h142 hk2
    hv52 hv62 hv72 hmem2
  simp only [keeps, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hk2
  obtain ⟨hbx2, hcx2, hsi2, h82, h112, h122, h132, h152⟩ := hk2
  refine walk_then hp wO hwf (by walk_ret) hH.pc hm ⟨fun st1 ⟨_, hc, _⟩ => ?_, fun st1 ⟨_, hc, _⟩ => ?_,
    fun st1 ⟨_, hc, _⟩ => ?_, fun st1 ⟨hm1, _, hpc1⟩ => .done _ ?_, trivial⟩
  · -- `reserve`: excluded.
    exfalso
    have h := hc.1
    simp only [SBool.eval] at h
    rw [hcx, hsub, ult_nat _ _ (by omega) (by omega), eq_nat _ _ (by omega) (by omega)] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
    omega
  · exact absurd (hw0 _ hc.2.1) (by decide)
  · exact absurd (hw0 _ hc.2.1) (by decide)
  · have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf hmem2
    refine ⟨hpc1, ⟨hH.lp.lt, (hm1.regs .r12 _ h122).trans hH.lp.r12, (hm1.regs .r13 _ h132).trans hH.lp.r13,
      (hm1.regs .r11 _ h112).trans hH.lp.r11, (hm1.regs .rcx _ hcx2).trans hH.lp.rcx,
      (hm1.regs .rsi _ hsi2).trans hH.lp.rsi, (hm1.regs .rbx _ hbx2).trans hH.lp.rbx,
      (hm1.vregs .mm5 _ hv52).trans (cV_eval m E rfl rfl), (hm1.vregs .mm6 _ hv62).trans (c2V_eval m E rfl rfl),
      (hm1.vregs .mm7 _ hv72).trans (LayerMulAdd.tV_val E), (hm1.regs .rsp _ hsp2).trans (eval_ptr rfl 8),
      by rw [hd]; exact hH.lp.w48⟩, hw1, ?_, hm1.regs .rdx _ hdx2, (hm1.regs .rdi _ hdi2).trans rfl,
      (hm1.regs .rbp _ hbp2).trans hH.r14, (hm1.regs .r14 _ h142).trans hH.r8,
      (hm1.regs .r15 _ h152).trans hH.r15, ⟨hd ▸ hH.cf.words, hm1.df.trans hH.cf.df, hd ▸ hH.cf.kept⟩,
      hH.vec.congr hd, by rw [Nat.add_zero, hd]; exact hH.done, hH.body.congr hd⟩
    refine (hm1.regs .rax _ hax2).trans ?_
    show BinOp.apply .add .W64 (reg st.data .r8) (BinOp.apply .shl .W64 (reg st.data .rsi) (BitVec.ofNat 64 4)) = _
    rw [add_eval, shl_eval _ 4 rfl, hH.r8, hH.lp.rsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    congr 2
    omega

end

end

end X86.Pilot.MlFold
