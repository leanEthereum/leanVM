module

public import X86.Cfg.SpecWInduceBasisKit
public import X86.Cfg.SpecWRows
public import X86.Cfg.SpecWLeaf

/-!
# `induce_basis`' pool task, every step's writes confined: a chunk's steps

The pilot's `chead`, `mwalk`, `mcall`, `mstep` (`mul_base_unreduced` into the frame), `tturn`, `zstep` (`reduce` into
the frame), `rstep` (the add-in into task `i`'s chunk, `covO`) over `wstep (Wt m)`.
-/

namespace X86.Pilot.InduceBasisTask

open X86.Sym X86.Model X86.Code.F.New_call_def13893
open X86.Pilot.EndRun (and_m32 mapped_sub)
open X86.Pilot.FieldMul (tableAddr)
open X86.Pilot.ReduceMap (red64)

@[expose] public section

section
variable [XHostV]

/-- **The chunk head**: past an empty table list to `reduce`, else the table loop's head. -/
theorem cheadW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i kk : Nat} (st : MachineState)
    (hC : C61 k m i kk st) : Eventually (wstep (Wt m)) (fun st => E144 k m i kk st ∨ H85 k m i kk 0 st) st := by
  have hge := hC.tk.ge
  have hlt := hC.tk.lt
  have hf0 : SameOutside m.dmem st.data.dmem (Wr m (i + 1)) := hC.tk.frame
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hk : Kept m.dmem st.data.dmem := hC.fix.kept
  obtain ⟨hmG, hnG⟩ := mapG hpre hk
  have kH := hpre.kH
  unfold Apart at kH
  have a1 : Apart (G m) 896 (tbQ m) 24 := by unfold Apart; omega
  let E := Env.ofMachine st.data [(G m, 896), (tbQ m, 24)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hpre.hMap.of_kept hk, hpre.hNw⟩, trivial⟩ (by simp [E, a1])
  have hm : Match E SC0 st.data := by
    have h0 : Match E (init [896, 24] [(.rsp, .ptr 0 96), (.rbx, .ptr 1 0)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hC.rsp.trans (eval_ptr rfl 96).symm,
        hC.rbx.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 896) rfl]; omega)
  have hh : ∀ o, o + 8 ≤ 24 → E.load 1 o 8 = word m.dmem (tbQ m + BitVec.ofNat 64 o) := fun o ho =>
    (load_eq (r := 1) rfl (hpre.hMap.of_kept hk) ho).trans
      (keepRd hpre (by omega) hf0 hpre.bH.symm hpre.kH.symm hpre.hNw ho)
  have hz : ∀ b : Bool, (SBool.cmp .eq .W64 (.bin .and .W64 (.load 1 16 8) (.load 1 16 8)) (.lit 0)).eval E = b →
      (b = true ↔ tN m = 0) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64, BitVec.and_self] at hb
    rw [hh 16 (by decide)] at hb
    subst hb
    unfold tN
    rw [beq_iff_eq]
    constructor
    · intro h; rw [h]; rfl
    · intro h; exact BitVec.eq_of_toNat_eq h
  have hch := ch_le hpre hge hlt
  have hbN : bN m < 2 ^ 64 := (cw m 56).isLt
  refine walk_thenW hp wC0 hwf (by walk_ret)
    (allWithin_box wC0 wC0_w (r := 0) (lo := 0) (hi := 896) rfl (by decide) (covG hpre)) hC.pc hm
      ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · ok_split wC0_0 with hok hsp h14 hbp hzr hww hrg
    have htn := (hz _ hc.1).mp rfl
    obtain ⟨hcw, hfx, hcs, htk⟩ := c_after hpre hC rfl hwf hm' (by rw [hrg]; rfl) hok hww hbp
    refine ⟨hpc', hC.lt, (hm'.regs .r14 _ h14).trans hC.r14, (hm'.regs .rsp _ hsp).trans (eval_ptr rfl 96), hcw,
      fun q hq => ?_, hfx, hcs, htk⟩
    rw [hm'.vregs _ _ (beq_iff_eq.mp (List.all_eq_true.mp hzr q (List.mem_range.mpr hq))), htn]
    exact zR_val E m i kk q
  · ok_split wC0_1 with hok hsp h14 hbp hzr h13 h15 hbx h12 hww hrg
    have htn : 0 < tN m := by
      have := hz _ hc.1
      simp only [Bool.false_eq_true, false_iff] at this
      omega
    obtain ⟨hcw, hfx, hcs, htk⟩ := c_after hpre hC rfl hwf hm' (by rw [hrg]; rfl) hok hww hbp
    have hd0 := hpre.dNw
    unfold NoWrap at hd0
    refine ⟨hpc', htn, hC.lt, ?_, (hm'.regs .r13 _ h13).trans rfl, (hm'.regs .r15 _ h15).trans (hh 8 (by decide)),
      ?_, (hm'.regs .r14 _ h14).trans hC.r14, (hm'.regs .rsp _ hsp).trans (eval_ptr rfl 96), hcw, fun q hq => ?_,
      hfx, hcs, htk⟩
    · rw [hm'.regs .r12 _ h12, r12C_eval (hh 16 (by decide))]
      rfl
    · rw [hm'.regs .rbx _ hbx]
      show BinOp.apply .mul .W64 (st.data.regs.get64 .rcx) (BitVec.ofNat 64 8) = _
      rw [hC.rcx, mulN, Nat.mul_comm]
    · rw [hm'.vregs _ _ (beq_iff_eq.mp (List.all_eq_true.mp hzr q (List.mem_range.mpr hq)))]
      exact zR_val E m i kk q

/-- **From the table loop's head to the product's call**: the bounds checks pass (`hiB`, `loB`). -/
theorem mwalkW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i kk t : Nat} (st : MachineState)
    (hH : H85 k m i kk t st) : Eventually (wstep (Wt m)) (M114 k m i kk t) st := by
  have hge := hH.tk.ge
  have hlt := hH.tk.lt
  have hf0 : SameOutside m.dmem st.data.dmem (Wr m (i + 1)) := hH.tk.frame
  have ht := hH.tlt
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hk : Kept m.dmem st.data.dmem := hH.fix.kept
  have hiB := hpre.hiB i hge hlt t ht
  have hloB := hpre.loB i hge hlt t ht kk hH.lt
  have d0 := hpre.dNw
  have l0 := hpre.lNw t ht
  have h0' := hpre.gNw t ht
  have kD := hpre.kD
  have kG := hpre.kG t ht
  have kL := hpre.kL t ht
  have dG := hpre.dG t ht
  have dL := hpre.dL t ht
  have lG := hpre.lG t ht
  unfold NoWrap at d0 l0 h0'
  unfold Apart at kD kG kL dG dL lG
  have hte : (tE m t).toNat = (tD m).toNat + 48 * t := by unfold tE; rw [toNat_add_ofNat _ _ (by omega)]
  have hhe : (highP m t + BitVec.ofNat 64 (16 * i)).toNat = (highP m t).toNat + 16 * i := toNat_add_ofNat _ _ (by omega)
  have hle : (lowP m t + BitVec.ofNat 64 (64 * kk)).toNat = (lowP m t).toNat + 64 * kk :=
    toNat_add_ofNat _ _ (by omega)
  obtain ⟨hmG, hnG⟩ := mapG hpre hk
  obtain ⟨hmE, hnE⟩ := part_ok hpre.dMap hpre.dNw hk (b := tE m t) (n := 48) (by omega) (by omega)
  obtain ⟨hmH, hnH⟩ := part_ok (hpre.gMap t ht) (hpre.gNw t ht) hk (b := highP m t + BitVec.ofNat 64 (16 * i))
    (n := 16) (by omega) (by omega)
  obtain ⟨hmL, hnL⟩ := part_ok (hpre.lMap t ht) (hpre.lNw t ht) hk (b := lowP m t + BitVec.ofNat 64 (64 * kk))
    (n := 64) (by omega) (by omega)
  let E := Env.ofMachine st.data [(G m, 896), (tE m t, 48), (highP m t + BitVec.ofNat 64 (16 * i), 16),
    (lowP m t + BitVec.ofNat 64 (64 * kk), 64)] (accK m t i kk) (Host.addrOf (k + 115)).toBitVec
  have hwf : E.WF := by simp only [E]; env_wf
  have hld1 : ∀ o, o + 8 ≤ 48 → E.load 1 o 8 = word m.dmem (tE m t + BitVec.ofNat 64 o) := fun o ho =>
    (load_eq (r := 1) rfl hmE ho).trans (entW hpre hlt ht hf0 ho)
  have hld2 : ∀ o, o + 8 ≤ 16 → E.load 2 o 8 = word m.dmem (highP m t + BitVec.ofNat 64 (16 * i + o)) :=
    fun o ho =>
    (load_eq (r := 2) rfl hmH ho).trans (by
      rw [offA]
      exact keepRd hpre (by omega) hf0 (hpre.bG t ht).symm (hpre.kG t ht).symm (hpre.gNw t ht) (by omega))
  have hld3 : ∀ o, o + 8 ≤ 64 → E.load 3 o 8 = word m.dmem (lowP m t + BitVec.ofNat 64 (64 * kk + o)) :=
    fun o ho =>
    (load_eq (r := 3) rfl hmL ho).trans (by
      rw [offA]
      exact keepRd hpre (by omega) hf0 (hpre.bL t ht).symm (hpre.kL t ht).symm (hpre.lNw t ht) (by omega))
  have hm : Match E SM st.data := by
    have h0 : Match E (init [896, 48, 16, 64] [(.rsp, .ptr 0 96)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 96).symm, trivial⟩ trivial
        trivial trivial
    have hregs : ∀ q ∈ List.range 8, st.data.zmms.get512 (ymmR q) = (accV q).eval E := fun q hq => by
      rw [accV_eval]; exact hH.regs q (List.mem_range.mp hq)
    have h1 : Match E (((((init [896, 48, 16, 64] [(.rsp, .ptr 0 96)]).withAlias tM 1 0).withAlias (hiS 1) 2
        0).withAlias (loT 1) 3 0).withAlign 0 5) st.data :=
      (((h0.withAlias ?_).withAlias ?_).withAlias ?_).withAlign (r := 0) (k := 5) ?_
    · exact match_regs (List.range 8) hregs h1
    · show BinOp.apply .add .W64 (st.data.regs.get64 .r15) (st.data.regs.get64 .r13) = E.base 1 + BitVec.ofInt 64 0
      rw [hH.r15, hH.r13, Env.base_eq (b := tE m t) (n := 48) rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact (BitVec.add_zero _).symm
    · show BinOp.apply .add .W64 (E.load 1 32 8) (BinOp.apply .shl .W64 (st.data.regs.get64 .r14)
        (BitVec.ofNat 64 4)) = E.base 2 + BitVec.ofInt 64 0
      rw [hld1 32 (by decide), hH.r14, shl4, Env.base_eq (b := highP m t + BitVec.ofNat 64 (16 * i)) (n := 16) rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact (BitVec.add_zero _).symm
    · show BinOp.apply .add .W64 (E.load 1 8 8) (BinOp.apply .mul .W64 (st.data.regs.get64 .rbx)
        (BitVec.ofNat 64 8)) = E.base 3 + BitVec.ofInt 64 0
      rw [hld1 8 (by decide), hH.rbx, mulN, Env.base_eq (b := lowP m t + BitVec.ofNat 64 (64 * kk)) (n := 64) rfl,
        show 8 * kk * 8 = 64 * kk by omega]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact (BitVec.add_zero _).symm
    · rw [Env.base_eq (b := G m) (n := 896) rfl]; omega
  have hi64 : i < 2 ^ 64 := by
    have := (m.regs.get64 .rdx).isLt; simp only [Width.bits] at this; unfold eOf at hlt; omega
  have hlN : lowN m t < 2 ^ 64 := (word m.dmem (tE m t + BitVec.ofNat 64 16)).isLt
  have hL : E.load 1 16 8 = BitVec.ofNat 64 (lowN m t) := (hld1 16 (by decide)).trans (toN _)
  have hX : E.regs .rbx = BitVec.ofNat 64 (8 * kk) := hH.rbx
  refine walk_thenW hp wM hwf (by walk_ret)
    (allWithin_box wM wM_w (r := 0) (lo := 0) (hi := 896) rfl (by decide) (covG hpre)) hH.pc hm
      ⟨fun _ ⟨_, hc, _⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_,
    fun _ ⟨_, hc, _⟩ => ?_, fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  · exfalso
    have h : (SBool.not (SBool.cmp .ult .W64 (.reg .r14) (.load 1 40 8))).eval E = true := hc.1
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, Bool.not_eq_true', BitVec.ult,
      decide_eq_false_iff_not] at h
    rw [show E.regs .r14 = _ from hH.r14, hld1 40 (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64] at h
    unfold highN at hiB
    omega
  · exfalso
    have h : (SBool.cmp .ult .W64 (.load 1 16 8) (.reg .rbx)).eval E = true := hc.1
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BitVec.ult, decide_eq_true_eq] at h
    rw [hL, hX, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlN, Nat.mod_eq_of_lt (by omega)] at h
    omega
  · exfalso
    have h : (SBool.or (SBool.cmp .ult .W64 (.bin .sub .W64 (.load 1 16 8) (.reg .rbx)) (.lit 7))
      (SBool.cmp .eq .W64 (.bin .sub .W64 (.load 1 16 8) (.reg .rbx)) (.lit 7))).eval E = true := hc.1
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64, Bool.or_eq_true, BitVec.ult,
      decide_eq_true_eq, beq_iff_eq] at h
    rw [hL, hX, subN (by omega) hlN] at h
    rcases h with h | h
    · simp only [BitVec.toNat_ofNat, Width.bits] at h
      rw [Nat.mod_eq_of_lt (by omega)] at h
      omega
    · have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (by omega)] at this
      omega
  · ok_split wM_3 with hdi hsi hsp hv0 hv1 hbc hspl hkp hww hrg
    have hkq : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st'.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
    have hf := frV hm' hwf hww (r := 0) (b := G m) (sz := 896) rfl (by decide)
    have hXl : ∀ p : BitVec 64, (∃ q ∈ [((0 : Nat), (88 : Nat), (96 : Nat)), (0, 480, 864)],
        (G m).toNat + q.2.1 ≤ p.toNat ∧ p.toNat < (G m).toNat + q.2.2) →
        ((G m).toNat + 88 ≤ p.toNat ∧ p.toNat < (G m).toNat + 96) ∨
          ((G m).toNat + 480 ≤ p.toNat ∧ p.toNat < (G m).toNat + 864) := by
      rintro p ⟨q, hq, h1, h2⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact .inl ⟨h1, h2⟩
      · exact .inr ⟨h1, h2⟩
    have hw : ∀ o, o + 8 ≤ 896 →
        word st'.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wM.S3.mem 0 o 8).eval E :=
      fun o ho => hm'.word hwf (r := 0) (sz := 896) (by rw [hrg]; rfl) rfl ho
    refine ⟨hpc'.1, hpc'.2, ht, hH.lt, (hm'.regs .rdi _ hdi).trans (eval_ptr rfl 224),
      (hm'.regs .rsi _ hsi).trans (eval_ptr rfl 480), (hm'.regs .rsp _ hsp).trans (eval_ptr rfl 88),
      (hkq .r12 (by simp)).trans hH.r12, (hkq .r13 (by simp)).trans hH.r13, (hkq .r15 (by simp)).trans hH.r15,
      (hkq .rbx (by simp)).trans hH.rbx, (hkq .r14 (by simp)).trans hH.r14, fun j hj => ?_, fun e he => ?_,
      fun w hw' => ?_, cw_keep hpre hH.cw hf fun p hp => ?_,
      fix_keep hpre hH.fix hf (fun p hp => .inl (by rcases hXl p hp with h | h <;> omega)) (hkq .rbp (by simp))
        hm'.df (hm'.kept hwf), cst_keep hpre hH.cst hf fun p hp => ?_,
      tk_keep hpre (by have := hH.lt; omega) hH.tk hf fun p hp => by rcases hXl p hp with h | h <;> omega⟩
    · rw [hw _ (by omega), beq_iff_eq.mp (List.all_eq_true.mp hbc j (List.mem_range.mpr hj)), bcS_eval]
      exact hld2 _ (by omega)
    · unfold MulBaseUnreduced.factor
      by_cases h4 : e < 4
      · simp only [h4, ↓reduceIte]
        rw [hm'.vregs _ _ hv0, Nat.mod_eq_of_lt h4, lo0_lane E 3 h4, hld3 _ (by omega),
          show 64 * kk + 8 * e = 8 * (8 * kk + e) by omega]
      · simp only [h4, ↓reduceIte]
        rw [hm'.vregs _ _ hv1, lo1_lane E 3 (Nat.mod_lt _ (by decide)), hld3 _ (by omega),
          show 64 * kk + (32 + 8 * (e % 4)) = 8 * (8 * kk + e) by omega]
    · rw [hw _ (by omega), beq_iff_eq.mp (List.all_eq_true.mp hspl w (List.mem_range.mpr hw'))]
      rfl
    · rcases hXl p hp with h | h <;> omega
    · rcases hXl p hp with h | h
      · exact .inl (by omega)
      · exact .inr (.inl ⟨by omega, by omega⟩)

/-- **Table `t`'s product**: back from `mul_base_unreduced` with `high_t[i] * low_t[8 kk + e]` at 224. -/
theorem mcallW {k : Nat} (hmul : SpecW (Labels.label mulL) MulBaseUnreduced.Pre MbuFrame.Wt MbuFrame.PostS)
  {m : MachineData}
    (hpre : Pre m) {i kk t : Nat} (st : MachineState) (hM : M114 k m i kk t st) :
    Eventually (wstep (Wt m)) (R115 k m i kk t) st := by
  refine call_leafW (env := Env.ofMachine st.data []) (k := k) (i := 115) ⟨hM.pc, hM.ret⟩ hmul (mbuPre hpre hM)
    (fun p h => gWin hpre (o := 224) (n := 256) (by decide) p (by
        have h' : InRange (reg st.data .rdi) 256 p := h
        simp only [reg] at h'
        rwa [hM.rdi] at h'))
    fun st2 hpc2 hsp2 hQ => .done _ ?_
  obtain ⟨hout, hf, hsv⟩ := hQ
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have eO := g_add hpre.kLo (o := 224) (by decide)
  have hX : ∀ p, InRange (reg st.data .rdi) 256 p → (G m).toNat + 224 ≤ p.toNat ∧ p.toNat < (G m).toNat + 480 :=
    fun p hp => by
      simp only [reg] at hp
      rw [hM.rdi, inRange_iff (by rw [eO]; omega), eO] at hp
      omega
  refine ⟨hpc2, hM.tlt, hM.lt, (hsv.1 .r12 rfl).trans hM.r12, (hsv.1 .r13 rfl).trans hM.r13,
    (hsv.1 .r15 rfl).trans hM.r15, (hsv.1 .rbx rfl).trans hM.rbx, (hsv.1 .r14 rfl).trans hM.r14,
    hsp2.trans (by rw [hM.rsp, BitVec.add_assoc]; rfl), cw_keep hpre hM.cw hf fun p hp => by have := hX p hp; omega,
    fun w hw => ?_, fun w hw => ?_,
    fix_keep hpre hM.fix hf (fun p hp => .inl (by have := hX p hp; omega)) (hsv.1 .rbp rfl) hsv.2.2 hsv.2.1,
    cst_keep hpre hM.cst hf (fun p hp => .inr (.inl (by have := hX p hp; omega))),
    tk_keep hpre (by have := hM.lt; omega) hM.tk hf fun p hp => by have := hX p hp; omega⟩
  · rw [keepG hpre hf (o := 608 + 8 * w) (by omega) fun p hp => by have := hX p hp; omega]
    exact hM.spill w hw
  · have h0 := word_of_li (hout w hw)
    simp only [reg] at h0
    rw [hM.rdi, offA] at h0
    rw [h0, outWord_eq]
    simp only [reg]
    rw [hM.rsi, offA, hM.fa _ (by unfold eOfW; omega),
      show 480 + 8 * (2 * eOfW w + w / 4 % 2) = 480 + 8 * (2 * eOfW w + w / 4 % 2) from rfl,
      hM.bc _ (by unfold eOfW; omega), show (2 * eOfW w + w / 4 % 2) % 2 = w / 4 % 2 by omega]
    rfl

/-- **The table loop's turn to the product.** -/
theorem mstepW {k : Nat} (hp : Placed code k)
  (hmul : SpecW (Labels.label mulL) MulBaseUnreduced.Pre MbuFrame.Wt MbuFrame.PostS)
    {m : MachineData} (hpre : Pre m) {i kk t : Nat} (st : MachineState) (hH : H85 k m i kk t st) :
    Eventually (wstep (Wt m)) (R115 k m i kk t) st :=
  Eventually.bindW (mwalkW hp hpre st hH) fun st' hM => mcallW hmul hpre st' hM

/-- **A table turn**: the product added into the sums; the next table's head, or past the last to `reduce`. -/
theorem tturnW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i kk t : Nat} (st : MachineState)
    (hR : R115 k m i kk t st) :
    Eventually (wstep (Wt m)) (fun st => E144 k m i kk st ∨ H85 k m i kk (t + 1) st) st := by
  obtain ⟨hwf, hm, hld⟩ := envF hpre hR.fix.kept hR.rsp 0
  have ht := hR.tlt
  have hd0 := hpre.dNw
  unfold NoWrap at hd0
  have hiff : BitVec.ofNat 64 (48 * tN m) = BitVec.ofNat 64 (48 + 48 * t) ↔ t + 1 = tN m := by
    rw [ofN_eq (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have hev : (SBool.cmp .eq .W64 (.reg .r12) (.bin .add .W64 (.lit 48) (.reg .r13))).eval
      (Env.ofMachine st.data [(G m, 896)] (fun _ => 0) 0) = decide (t + 1 = tN m) := by
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval]
    rw [show (Env.ofMachine st.data [(G m, 896)] (fun _ => 0) 0).regs .r12 = _ from hR.r12,
      show (Env.ofMachine st.data [(G m, 896)] (fun _ => 0) 0).regs .r13 = _ from hR.r13, addN]
    exact Bool.eq_iff_iff.mpr (by rw [beq_iff_eq, decide_eq_true_iff, hiff])
  ok_split wT0_0 with h13 hkp hsp hxr hmem hrg
  refine walk_thenW hp wT0 hwf (by walk_ret)
    (allWithin_box wT0 wT0_w (r := 0) (lo := 0) (hi := 896) rfl (by decide) (covG hpre)) hR.pc hm
      ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · have h : (!(SBool.cmp .eq .W64 (.reg .r12) (.bin .add .W64 (.lit 48) (.reg .r13))).eval
        (Env.ofMachine st.data [(G m, 896)] (fun _ => 0) 0)) = true := hc.1
    rw [hev] at h
    have htn : t + 1 ≠ tN m := by simpa using h
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hmem
    have hkq : ∀ q ∈ [Reg64.rbx, .r12, .r14, .r15, .rbp], st'.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
    refine ⟨hpc', by omega, hR.lt, (hkq .r12 (by simp)).trans hR.r12, ?_, (hkq .r15 (by simp)).trans hR.r15,
      (hkq .rbx (by simp)).trans hR.rbx, (hkq .r14 (by simp)).trans hR.r14,
      (hm'.regs .rsp _ hsp).trans (eval_ptr rfl 96), cw_of_eq hd hR.cw, fun q hq => ?_,
      fix_of_eq hd (hkq .rbp (by simp)) hm'.df hR.fix, cst_of_eq hd hR.cst, tk_of_eq hd hR.tk⟩
    · rw [hm'.regs .r13 _ h13]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 48) (st.data.regs.get64 .r13) = _
      rw [hR.r13, addN]
      congr 1
      omega
    · rw [hm'.vregs _ _ (beq_iff_eq.mp (List.all_eq_true.mp hxr q (List.mem_range.mpr hq)))]
      exact xR_val hpre hR q hq
  · have h : (!(SBool.cmp .eq .W64 (.reg .r12) (.bin .add .W64 (.lit 48) (.reg .r13))).eval
        (Env.ofMachine st.data [(G m, 896)] (fun _ => 0) 0)) = false := hc.1
    rw [hev] at h
    have htn : t + 1 = tN m := by simpa using h
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hmem
    have hkq : ∀ q ∈ [Reg64.rbx, .r12, .r14, .r15, .rbp], st'.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
    refine ⟨hpc', hR.lt, (hkq .r14 (by simp)).trans hR.r14, (hm'.regs .rsp _ hsp).trans (eval_ptr rfl 96),
      cw_of_eq hd hR.cw, fun q hq => ?_, fix_of_eq hd (hkq .rbp (by simp)) hm'.df hR.fix, cst_of_eq hd hR.cst,
      tk_of_eq hd hR.tk⟩
    rw [hm'.vregs _ _ (beq_iff_eq.mp (List.all_eq_true.mp hxr q (List.mem_range.mpr hq))), ← htn]
    exact xR_val hpre hR q hq

/-- **`reduce`**: the chunk's sums reduced at 480; also RBX's twin R13, the chunk's end. -/
theorem zstepW {k : Nat} (hp : Placed code k)
  (hred : SpecW (Labels.label redL) AccReduce.Pre AccReduce.Wt AccReduce.Post)
    {m : MachineData} (hpre : Pre m) {i kk : Nat} (st : MachineState) (hE : E144 k m i kk st) :
    Eventually (wstep (Wt m)) (fun st => Z167 k m i kk st ∧
      st.data.regs.get64 .r13 = oB m i + BitVec.ofNat 64 (128 * kk + 16 * mnK m i kk)) st := by
  have hge := hE.tk.ge
  have hlt := hE.tk.lt
  have hf0 : SameOutside m.dmem st.data.dmem (Wr m (i + 1)) := hE.tk.frame
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hk := hE.fix.kept
  obtain ⟨hmG, hnG⟩ := mapG hpre hk
  let E := Env.ofMachine st.data [(G m, 896)] (accK m (tN m) i kk) (Host.addrOf (k + 167)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hld : ∀ o, o + 8 ≤ 896 → E.load 0 o 8 = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmG ho
  have hm : Match E SZ st.data := by
    have h0 : Match E (init [896] [(.rsp, .ptr 0 96)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hE.rsp.trans (eval_ptr rfl 96).symm, trivial⟩ trivial trivial trivial
    exact match_regs (List.range 8) (fun q hq => by rw [accV_eval]; exact hE.regs q (List.mem_range.mp hq))
      (h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 896) rfl]; omega))
  ok_split wZ_0 with hdi hsi hsp h14 hbp h12 h13 h15 hbx hacc h120 hww hrg
  have hch := ch_le hpre hge hlt
  have hbN : bN m < 2 ^ 64 := (cw m 56).isLt
  have hmn : mnK m i kk ≤ 8 := Nat.min_le_right _ _
  have hmn' : mnK m i kk ≤ oL m i - 8 * kk := Nat.min_le_left _ _
  have e224 := g_add hpre.kLo (o := 224) (by decide)
  have e480 := g_add hpre.kLo (o := 480) (by decide)
  have e88 := g_add hpre.kLo (o := 88) (by decide)
  have kR := hpre.kR
  have r0' := hpre.rNw
  unfold Apart at kR
  unfold NoWrap at r0'
  have h208 : E.load 0 208 8 = oB m i + BitVec.ofNat 64 (128 * kk) := (hld 208 (by decide)).trans hE.cw.w208
  have h200 : E.load 0 200 8 = BitVec.ofNat 64 (mnK m i kk) := (hld 200 (by decide)).trans hE.cw.w200
  refine walk_thenW hp wZ hwf (by walk_ret)
    (allWithin_box wZ wZ_w (r := 0) (lo := 0) (hi := 896) rfl (by decide) (covG hpre)) hE.pc hm
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 := frV hm1 hwf hww (r := 0) (b := G m) (sz := 896) rfl (by decide)
  have hX1 : ∀ p : BitVec 64, (∃ q ∈ [((0 : Nat), (88 : Nat), (96 : Nat)), (0, 120, 128), (0, 224, 480)],
      (G m).toNat + q.2.1 ≤ p.toNat ∧ p.toNat < (G m).toNat + q.2.2) →
      ((G m).toNat + 88 ≤ p.toNat ∧ p.toNat < (G m).toNat + 128) ∨
        ((G m).toNat + 224 ≤ p.toNat ∧ p.toNat < (G m).toNat + 480) := by
    rintro p ⟨q, hq, h1, h2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact .inl ⟨h1, by simp only at h2; omega⟩
    · exact .inl ⟨by simp only at h1; omega, h2⟩
    · exact .inr ⟨h1, h2⟩
  have hk1 := hm1.kept hwf
  have hw1 : ∀ o, o + 8 ≤ 896 → word st1.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wZ.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 896) (by rw [hrg]; rfl) rfl ho
  have ha : AccReduce.accOf st1.data = G m + BitVec.ofNat 64 224 := (hm1.regs .rsi _ hsi).trans (eval_ptr rfl 224)
  have ho : AccReduce.outOf st1.data = G m + BitVec.ofNat 64 480 := (hm1.regs .rdi _ hdi).trans (eval_ptr rfl 480)
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 88 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 88)
  have hfr1 : SameOutside m.dmem st1.data.dmem (Wr m (i + 1)) := (hf0.trans hf1).mono fun p hp =>
    hp.elim id fun h => wr_fr hpre (by rcases hX1 p h with h | h <;> omega)
  have hT : ∀ o, o + 8 ≤ 16 → word st1.data.dmem (AccReduce.T + BitVec.ofNat 64 o) =
      word m.dmem (AccReduce.T + BitVec.ofNat 64 o) := fun o ho =>
    keepRd hpre (by omega) hfr1 hpre.bR.symm hpre.kR.symm hpre.rNw ho
  have hmG1 : Mapped st1.data.dmem (G m) 896 := hmG.of_kept hk1
  have hpre1 : AccReduce.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hpre.rMap.of_kept (hk.trans hk1), hpre.rNw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_⟩
    · rw [ha]; exact hmG1.shift (by decide)
    · rw [ha]; unfold NoWrap; rw [e224]; omega
    · rw [ho]; exact hmG1.shift (by decide)
    · rw [ho]; unfold NoWrap; rw [e480]; omega
    · rw [hsp1]; exact hmG1.shift (by decide)
    · rw [hsp1]; unfold NoWrap; rw [e88]; omega
    · have := hT 0 (by decide)
      rw [BitVec.add_zero] at this
      rw [this]; exact hpre.r0
    · rw [hT 8 (by decide)]; exact hpre.r1
    · rw [ha, e224]; omega
    · rw [ho, e480]; omega
    · rw [ha, ho]; unfold Apart; rw [e224, e480]; omega
    · rw [ha, hsp1]; unfold Apart; rw [e224, e88]; omega
    · rw [ha]; unfold Apart; rw [e224]; omega
    · rw [ho, hsp1]; unfold Apart; rw [e480, e88]; omega
    · rw [ho]; unfold Apart; rw [e480]; omega
    · rw [hsp1]; unfold Apart; rw [e88]; omega
  refine call_leafW hpc1 hred hpre1 (fun p h => gWin hpre (o := 480) (n := 128) (by decide) p (by rw [← ho]; exact h))
    fun st2 hpc2 hsp2 hQ => .done _ ?_
  obtain ⟨hout, hf2, hsv⟩ := hQ
  have hX2 : ∀ p, InRange (AccReduce.outOf st1.data) 128 p →
      (G m).toNat + 480 ≤ p.toNat ∧ p.toNat < (G m).toNat + 608 := fun p hp => by
    rw [ho, inRange_iff (by rw [e480]; omega), e480] at hp
    omega
  have hf12 := hf1.trans hf2
  have hX : ∀ p, ((∃ q ∈ [((0 : Nat), (88 : Nat), (96 : Nat)), (0, 120, 128), (0, 224, 480)],
      (G m).toNat + q.2.1 ≤ p.toNat ∧ p.toNat < (G m).toNat + q.2.2) ∨
        InRange (AccReduce.outOf st1.data) 128 p) →
      ((G m).toNat + 88 ≤ p.toNat ∧ p.toNat < (G m).toNat + 128) ∨
        ((G m).toNat + 224 ≤ p.toNat ∧ p.toNat < (G m).toNat + 608) := fun p hp =>
    hp.elim (fun h => (hX1 p h).elim .inl fun h' => .inr ⟨h'.1, by omega⟩) fun h =>
      .inr ⟨by have := hX2 p h; omega, (hX2 p h).2⟩
  refine ⟨⟨hpc2, hE.lt, (hsv.1 .r14 rfl).trans ((hm1.regs .r14 _ h14).trans hE.r14),
    (hsv.1 .r12 rfl).trans ((hm1.regs .r12 _ h12).trans h208), ?_, ?_,
    hsp2.trans (by rw [hsp1, BitVec.add_assoc]; rfl), ?_, fun e he c hc => ?_,
    fix_keep hpre hE.fix hf12 (fun p hp => .inl (by rcases hX p hp with h | h <;> omega))
      ((hsv.1 .rbp rfl).trans (hm1.regs .rbp _ hbp)) (hsv.2.2.trans hm1.df) (hk1.trans hsv.2.1),
    cst_keep hpre hE.cst hf12 (fun p hp => by
      rcases hX p hp with h | h
      · exact .inl (by omega)
      · exact .inr (.inl ⟨by omega, by omega⟩)),
    tk_keep hpre (by have := hE.lt; omega) hE.tk hf12 fun p hp => by rcases hX p hp with h | h <;> omega⟩, ?_⟩
  · rw [hsv.1 .rbx rfl, hm1.regs .rbx _ hbx]
    show BinOp.apply .add .W64 (E.load 0 208 8) (BinOp.apply .shl .W32 (UnOp.apply .trunc .W32 (E.load 0 200 8))
      (BitVec.ofNat 64 4)) = _
    rw [h208, h200, shl32 _ hmn]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [offA]
  · rw [hsv.1 .r15 rfl, hm1.regs .r15 _ h15]
    show BinOp.apply .sub .W64 (E.load 0 216 8) (E.load 0 200 8) = _
    rw [hld 216 (by decide), hE.cw.w216, h200]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [subN hmn' (by omega)]
  · rw [keepG hpre hf2 (o := 120) (by decide) fun p hp => by have := hX2 p hp; omega, hw1 120 (by decide), h120]
    show BinOp.apply .add .W64 (E.load 0 120 8) (BitVec.ofNat 64 1) = _
    rw [hld 120 (by decide), hE.cw.w120, addN]
  · have h0 := hout e he c hc
    rw [ho, offA, ← Nat.add_assoc] at h0
    rw [h0]
    have hw : ∀ h < 2, AccReduce.accW st1.data e c h = acc m (tN m) i (8 * kk + e) c h := fun h hh => by
      unfold AccReduce.accW
      have hW : 224 + (64 * (e / 2) + 32 * c + 16 * (e % 2) + 8 * h) =
          224 + 8 * (8 * (e / 2) + 4 * c + 2 * (e % 2) + h) := by omega
      rw [ha, offA, hW, hw1 _ (by omega),
        beq_iff_eq.mp (List.all_eq_true.mp hacc _ (List.mem_range.mpr (by omega)))]
      show accK m (tN m) i kk _ = _
      unfold accK
      rw [show eOfW (8 * (e / 2) + 4 * c + 2 * (e % 2) + h) = e by unfold eOfW; omega,
        show (8 * (e / 2) + 4 * c + 2 * (e % 2) + h) / 4 % 2 = c by omega,
        show (8 * (e / 2) + 4 * c + 2 * (e % 2) + h) % 2 = h by omega]
    rw [hw 0 (by decide), hw 1 (by decide)]
  · rw [hsv.1 .r13 rfl, hm1.regs .r13 _ h13]
    show BinOp.apply .add .W64 (E.load 0 208 8) (BinOp.apply .shl .W64 (E.load 0 200 8) (BitVec.ofNat 64 4)) = _
    rw [h208, h200, shl4]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [offA]

/-- **The add-in**: the chunk's elements updated; the next chunk, the next task, or past the range. -/
theorem rstepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i kk : Nat} (st : MachineState)
    (hZ : Z167 k m i kk st) (h13 : st.data.regs.get64 .r13 = oB m i + BitVec.ofNat 64 (128 * kk + 16 * mnK m i kk)) :
    Eventually (wstep (Wt m)) (fun st => C61 k m i (kk + 1) st ∨ H30 k m (i + 1) st ∨ EX k m st) st := by
  have hge := hZ.tk.ge
  have hlt := hZ.tk.lt
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hk := hZ.fix.kept
  obtain ⟨hmG, hnG⟩ := mapG hpre hk
  have hch := ch_le hpre hge hlt
  have hob := oB_nat hpre hge hlt
  have b0 := hpre.bNw
  have kB := hpre.kB
  unfold NoWrap at b0
  unfold Apart at kB
  have hzl := hZ.lt
  have hmn8 : mnK m i kk ≤ 8 := Nat.min_le_right _ _
  have hmnO : mnK m i kk ≤ oL m i - 8 * kk := Nat.min_le_left _ _
  have hmnL : 8 * kk + mnK m i kk ≤ oL m i := by omega
  have hmn1 : 1 ≤ mnK m i kk := Nat.le_min.mpr ⟨by omega, by decide⟩
  have hb1 : (oB m i + BitVec.ofNat 64 (128 * kk)).toNat = (oB m i).toNat + 128 * kk := toNat_add_ofNat _ _ (by omega)
  obtain ⟨hm1, hn1⟩ := part_ok hpre.bMap hpre.bNw hk (b := oB m i + BitVec.ofNat 64 (128 * kk))
    (n := 16 * mnK m i kk) (by omega) (by omega)
  have a1 : Apart (G m) 896 (oB m i + BitVec.ofNat 64 (128 * kk)) (16 * mnK m i kk) := by unfold Apart; rw [hb1]; omega
  let E := Env.ofMachine st.data [(G m, 896), (oB m i + BitVec.ofNat 64 (128 * kk), 16 * mnK m i kk)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hm1, hn1⟩, trivial⟩ (by simp [E, a1])
  have hm : Match E (SR (mnK m i kk)) st.data := by
    have h0 : Match E (init [896, 16 * mnK m i kk] [(.rsp, .ptr 0 96), (.r12, .ptr 1 0),
        (.r13, .ptr 1 (16 * mnK m i kk))]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hZ.rsp.trans (eval_ptr rfl 96).symm,
        hZ.r12.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, h13.trans (by
          show _ = E.base 1 + BitVec.ofInt 64 ((16 * mnK m i kk : Nat) : Int)
          rw [Env.base_eq (b := oB m i + BitVec.ofNat 64 (128 * kk)) (n := 16 * mnK m i kk) rfl, BitVec.ofInt_natCast,
            offA]), trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 896) rfl]; omega)
  have hbN : bN m < 2 ^ 64 := (cw m 56).isLt
  have hi64 : i + 1 < 2 ^ 64 := by
    have := (m.regs.get64 .rdx).isLt; simp only [Width.bits] at this; unfold eOf at hlt; omega
  have hc15 : c15.eval E = !decide (oL m i - 8 * kk - mnK m i kk = 0) := by
    simp only [c15, SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64, BitVec.and_self]
    rw [show E.regs .r15 = _ from hZ.r15, beqN (by omega) (by decide)]
  have hcE : cE.eval E = !decide (i + 1 = eOf m) := by
    simp only [cE, SBool.eval, CmpOp.apply, low_W64, Sym.eval]
    rw [show E.regs .r14 = _ from hZ.r14, addN, load_eq (r := 0) rfl hmG (by decide), hZ.cst.c184,
      toN (m.regs.get64 .rdx), beqN hi64 (m.regs.get64 .rdx).isLt]
    rfl
  have h := r_ok2 (mnK m i kk - 1) (by omega)
  rw [show mnK m i kk - 1 + 1 = mnK m i kk by omega] at h
  unfold rOk2 at h
  split at h
  next l0 l1 l2 heq =>
    ok_split h with s0 s1 s2 c0 c1 c2 a0 a1' a2 r12e rbx0 rbx1 rcx0 r140 r150 r141
    have hRw := wR_w (mnK m i kk - 1) (by omega)
    rw [show mnK m i kk - 1 + 1 = mnK m i kk by omega] at hRw
    refine walk_thenW hp heq hwf ⟨by show Stop.RetOk E k l0.stop; rw [s0]; trivial,
      by show Stop.RetOk E k l1.stop; rw [s1]; trivial, by show Stop.RetOk E k l2.stop; rw [s2]; trivial, trivial⟩
      (NC15Model.cov2 heq hRw rfl rfl (covG hpre)
        (fun a h1 h2 => covO hpre hge hlt a (by omega_only [h1, hb1]) (by omega_only [h2, hb1, hmnL])))
      hZ.pc hm
      ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr (.inl ?_)),
        fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr (.inr ?_)), trivial⟩
    · rw [c0] at hc
      rw [s0] at hpc'
      have hx : c15.eval E = true := hc.1
      rw [hc15] at hx
      have hx' : oL m i - 8 * kk - mnK m i kk ≠ 0 := by simpa using hx
      have hm8 : mnK m i kk = 8 := by
        rcases Nat.le_total (oL m i - 8 * kk) 8 with h | h
        · rw [mnK, Nat.min_eq_left h] at hx'; omega
        · unfold mnK; exact Nat.min_eq_right h
      obtain ⟨hsp', hbp', hel, hf⟩ := add_of hwf hm' hmG hm1 hmn8 a0
      have htk := tk_add hpre hmnL hZ.tk hZ.red hmn8 hel hf fun p hp => (addX hpre hge hlt hmnL hzl hp).1
      refine ⟨hpc', by omega, (hm'.regs .rcx _ rcx0).trans ((load_eq (r := 0) rfl hmG (by decide)).trans hZ.w120),
        (hm'.regs .r12 _ r12e).trans (hZ.rbx.trans (by rw [hm8, show 128 * kk + 16 * 8 = 128 * (kk + 1) by omega])),
        (hm'.regs .r15 _ r150).trans (hZ.r15.trans (by rw [hm8, show oL m i - 8 * kk - 8 = oL m i - 8 * (kk + 1) by
          omega])), (hm'.regs .r14 _ r140).trans hZ.r14,
        (hm'.regs .rbx _ rbx0).trans ((load_eq (r := 0) rfl hmG (by decide)).trans (hZ.cst.cs (192, 32) (by decide))),
        hsp', fix_keep hpre hZ.fix hf (fun p hp => ?_) hbp' hm'.df (hm'.kept hwf),
        cst_keep hpre hZ.cst hf fun p hp => ?_, by rw [show 8 * (kk + 1) = 8 * kk + mnK m i kk by omega]; exact htk⟩
      · rcases (addX hpre hge hlt hmnL hzl hp).2 with h | h
        · exact .inl ⟨by omega, h.2⟩
        · exact .inr h
      · rcases (addX hpre hge hlt hmnL hzl hp).2 with h | h
        · exact .inr (.inl h)
        · exact .inr (.inr h)
    · rw [c1] at hc
      rw [s1] at hpc'
      have hx : c15.eval E = false := hc.2.1
      have hy : cE.eval E = true := hc.1
      rw [hc15] at hx
      rw [hcE] at hy
      have hx' : oL m i - 8 * kk - mnK m i kk = 0 := by simpa using hx
      have hy' : i + 1 ≠ eOf m := by simpa using hy
      obtain ⟨hsp', hbp', hel, hf⟩ := add_of hwf hm' hmG hm1 hmn8 a1'
      have htk := tk_add hpre hmnL hZ.tk hZ.red hmn8 hel hf fun p hp => (addX hpre hge hlt hmnL hzl hp).1
      rw [show 8 * kk + mnK m i kk = oL m i by omega] at htk
      refine ⟨hpc', ?_, (hm'.regs .rbx _ rbx1).trans ((load_eq (r := 0) rfl hmG (by decide)).trans
        (hZ.cst.cs (192, 32) (by decide))), hsp', fix_keep hpre hZ.fix hf (fun p hp => ?_) hbp' hm'.df (hm'.kept hwf),
        cst_keep hpre hZ.cst hf fun p hp => ?_,
        ⟨by omega, by omega, done_next htk.done, fun h => absurd h (by decide), htk.frame⟩⟩
      · rw [hm'.regs .r14 _ r141]
        show BinOp.apply .add .W64 (st.data.regs.get64 .r14) (BitVec.ofNat 64 1) = _
        rw [hZ.r14, addN]
      · rcases (addX hpre hge hlt hmnL hzl hp).2 with h | h
        · exact .inl ⟨by omega, h.2⟩
        · exact .inr h
      · rcases (addX hpre hge hlt hmnL hzl hp).2 with h | h
        · exact .inr (.inl h)
        · exact .inr (.inr h)
    · rw [c2] at hc
      rw [s2] at hpc'
      have hx : c15.eval E = false := hc.2.1
      have hy : cE.eval E = false := hc.1
      rw [hc15] at hx
      rw [hcE] at hy
      have hx' : oL m i - 8 * kk - mnK m i kk = 0 := by simpa using hx
      have hy' : i + 1 = eOf m := by simpa using hy
      obtain ⟨hsp', hbp', hel, hf⟩ := add_of hwf hm' hmG hm1 hmn8 a2
      have htk := tk_add hpre hmnL hZ.tk hZ.red hmn8 hel hf fun p hp => (addX hpre hge hlt hmnL hzl hp).1
      rw [show 8 * kk + mnK m i kk = oL m i by omega] at htk
      refine ⟨hpc', fix_keep hpre hZ.fix hf (fun p hp => ?_) hbp' hm'.df (hm'.kept hwf), ?_, ?_⟩
      · rcases (addX hpre hge hlt hmnL hzl hp).2 with h | h
        · exact .inl ⟨by omega, h.2⟩
        · exact .inr h
      · rw [← hy']; exact done_next htk.done
      · rw [← hy']; exact htk.frame
  next => exact absurd h (by simp)

end

end

end X86.Pilot.InduceBasisTask
