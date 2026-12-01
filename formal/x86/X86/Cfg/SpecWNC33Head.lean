module

public import X86.Pilot.NC33Lanes
public import X86.Cfg.SpecWNC33Model
public import X86.Cfg.SpecWRows

/-!
# `Lanes::fold`'s pool task, every step's writes confined: a chunk's head and its arm's `row`

Each walk writes only the frame (`covF`); `row` writes nothing.
-/

namespace X86.Pilot.NC33Model

open X86.Sym X86.Code.F.New_call_e2812849 X86.Pilot.NC33Walks

@[expose] public section

section
variable [XHostV]

/-- **A chunk's head**: the pair and coefficient, the variant. -/
theorem headW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState)
    (hH : H23 k m i st) : Eventually (wstep (Wt m)) (fun st' => D36 k m i st' ∨ D158 k m i st') st := by
  obtain ⟨hga, g1, g2, g3, g4, g5, g6⟩ := gp hpre
  have hk := hH.fix.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  have hie : i ≤ eOf m := Nat.le_of_lt hH.lt
  have hS : word st.data.dmem (spP m) = Sw m := roW0 hpre hie hH.frame hpre.pNw hpre.oP.symm hpre.pK (by decide)
  have pK := hpre.pK
  have lK := hpre.lK
  have pL := hpre.pL
  unfold Apart at pK lK pL
  have a1 : Apart (Fb m) 1280 (spP m) 8 := by unfold Apart; omega
  have a2 : Apart (Fb m) 1280 (lnP m) 40 := by unfold Apart; omega
  have a3 : Apart (spP m) 8 (lnP m) 40 := by unfold Apart; omega
  have hwf : (EH m st.data).WF := Env.wf_of ⟨⟨hmF, hnF⟩, ⟨hpre.pMap.of_kept hk, hpre.pNw⟩,
    ⟨hpre.lMap.of_kept hk, hpre.lNw⟩, trivial⟩ (by simp [a1, a2, a3])
  have hl0 : ∀ o, o + 8 ≤ 1280 → (Sym.load 0 o 8).eval (EH m st.data) =
      word st.data.dmem (Fb m + BitVec.ofNat 64 o) := fun o ho => load_eq (r := 0) rfl hmF ho
  have hl1 : (EH m st.data).load 1 0 8 = Sw m := by
    rw [load_eq (r := 1) rfl (hpre.pMap.of_kept hk) (by decide), BitVec.add_zero, hS]
  have hl2 : (EH m st.data).load 2 0 8 = lw m 0 := by
    rw [load_eq (r := 2) rfl (hpre.lMap.of_kept hk) (by decide),
      roW hpre hie hH.frame hpre.lNw hpre.oL.symm hpre.lK (o := 0) (by decide)]
    rfl
  have hm : Match (EH m st.data) SH st.data := by
    have h0 : Match (EH m st.data) (init [1280, 8, 40] [(.rsp, .ptr 0 128)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 128).symm, trivial⟩ trivial trivial
        trivial
    have h1 := h0.withAlias (x := .load 0 200 8) (r := 1) (o := 0) (by
      rw [hl0 200 (by decide), hH.cst.c200, Env.base_eq (b := spP m) (n := 8) rfl]
      simp)
    have h2 := h1.withAlias (x := .reg .r8) (r := 2) (o := 0) (by
      rw [show (Sym.reg .r8).eval (EH m st.data) = st.data.regs.get64 .r8 from rfl, hH.r8,
        Env.base_eq (b := lnP m) (n := 40) rfl]
      simp)
    exact h2.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := Fb m) (n := 1280) rfl]; omega)
  ok_split wH_1 with hsp1 hkp1 hcx1 hdx1 hax1 h184 hww1 hrg1
  have hlt8 : 8 * i < 2 ^ 64 := by have := hpre.eB; omega
  have hq : qS.eval (EH m st.data) = BitVec.ofNat 64 (mI m i) := by
    show BinOp.apply .udiv .W64 (BinOp.apply .mul .W64 (st.data.regs.get64 .rsi) (BitVec.ofNat 64 8))
      ((EH m st.data).load 1 0 8) = _
    rw [hH.rsi, hl1, toN (Sw m)]
    exact q_eval hlt8 (Sw m).isLt
  have hr : rS.eval (EH m st.data) = BitVec.ofNat 64 (cI m i) := by
    show BinOp.apply .umod .W64 (BinOp.apply .mul .W64 (st.data.regs.get64 .rsi) (BitVec.ofNat 64 8))
      ((EH m st.data).load 1 0 8) = _
    rw [hH.rsi, hl1, toN (Sw m)]
    exact r_eval hlt8 (Sw m).isLt
  refine walk_thenW hp wH hwf (by walk_ret)
    (allWithin_box (r := 0) (lo := 0) (hi := 1280) wH wH_w rfl (by decide) (covF hpre)) hH.pc hm
    ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    fun ⟨d1, pc1⟩ ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · -- A zero stride: excluded.
    exfalso
    have h := hc1.1
    simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.and_self] at h
    rw [hl1] at h
    exact hpre.sNz (by have := congrArg BitVec.toNat (beq_iff_eq.mp h); simpa [Sn] using this)
  · -- The division, then the variant.
    simp only [Stop.Ok] at hpc1
    subst hpc1
    have hS' : divState .W64 .rcx wH.S1 = some SD := by
      unfold SD
      rw [lH1]
      cases h : divState .W64 .rcx wH.S1 with
      | none => exact absurd (h ▸ wH_d) (by decide)
      | some S => rfl
    have hdp : (divD .W64 .rcx :: b3.drop 4).IsInfixAt Host.prog (k + 31) :=
      List.IsInfixAt.trans (List.IsInfixAt.trans
        (show (divD .W64 .rcx :: b3.drop 4).IsInfixAt b3 3 from ⟨[], rfl⟩) b3_in_code (List.cons_ne_nil _ _)) hp.1
        (List.cons_ne_nil _ _)
    refine Eventually.bindW
      (div_okW rfl hdp hwf hm1 hS' ?_ ?_ (written_box (r := 0) (lo := 0) (hi := 1280) hww1 rfl (by decide) (covF hpre)))
      fun st2 ⟨hm2, hpc2⟩ => ?_
    · rw [hm1.getR hdx1]
      rfl
    · rw [get_low, hm1.regs .rcx _ hcx1, low_W64, show (Sym.load 1 0 8).eval (EH m st.data) = _ from hl1]
      exact hpre.sNz
    ok_split wD_0 with hsp3 hkp3 hr15 hr13 h184' hww3 hrg3
    have arm : ∀ st3 : MachineState, Match (EH m st.data) wD.S0 st3.data →
        Bs m i st3 ∧ rspOf st3.data = Fb m + BitVec.ofNat 64 128 ∧ st3.data.regs.get64 .r8 = lnP m ∧
          st3.data.regs.get64 .r15 = BitVec.ofNat 64 (mI m i) ∧
          st3.data.regs.get64 .r13 = BitVec.ofNat 64 (cI m i) := by
      intro st3 hm3
      have hkr : ∀ q ∈ [Reg64.rbp, .r8], st3.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
        hm3.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp3 q hq))
      have hf3 := frR hm3 hwf hww3 (r := 0) (b := Fb m) (sz := 1280) rfl (by decide)
      refine ⟨bs_mk hpre hH.ge hH.lt hH.fix hH.cst hH.done hH.frame hf3 (fun p ⟨q, hq, h1, h2⟩ => ?_) ?_
        (hkr .rbp (by simp)) hm3.df (hm3.kept hwf), (hm3.regs .rsp _ hsp3).trans (eval_ptr rfl 128),
        (hkr .r8 (by simp)).trans hH.r8, (hm3.regs .r15 _ hr15).trans hq, (hm3.regs .r13 _ hr13).trans hr⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        subst hq
        simp only at h1 h2
        unfold FR
        omega
      · rw [hm3.word hwf (r := 0) (o := 184) (sz := 1280) (by rw [hrg3]; rfl) rfl (by decide), h184']
        exact hH.rsi
    have htag : ∀ b : Bool, tagC.eval (EH m st.data) = b → stk m = b := by
      intro b h
      simp only [tagC, SBool.eval, CmpOp.apply, Sym.eval, low_W64] at h
      rw [hl2] at h
      exact h
    refine walk_thenW hp wD hwf (by walk_ret)
      (allWithin_box (r := 0) (lo := 0) (hi := 1280) wD wD_w rfl (by decide) (covF hpre)) hpc2 hm2
      ⟨fun st3 ⟨hm3, hc3, hpc3⟩ => .done _ (.inr ?_),
      fun st3 ⟨hm3, hc3, hpc3⟩ => .done _ (.inl ?_), trivial⟩
    · obtain ⟨h1, h2, h3, h4, h5⟩ := arm st3 hm3
      exact ⟨hpc3, h1, h2, h3, h4, h5, htag _ hc3.1⟩
    · obtain ⟨h1, h2, h3, h4, h5⟩ := arm st3 hm3
      exact ⟨hpc3, h1, h2, h3, h4, h5, htag _ hc3.1⟩

/-- **The `F128` arm**: `row`'s arguments from `self`, lane `2 m`. -/
theorem armFW {k : Nat} (hp : Placed code k) (hrow : SpecW (Labels.label rowL) WhirRow.Pre WhirRow.Wt WhirRow.Post)
    {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState) (hD : D36 k m i st) :
    Eventually (wstep (Wt m)) (P47 k m i) st := by
  have hk := hD.bs.fix.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  let E := EA m st.data (Host.addrOf (k + 47)).toBitVec
  have hwf : E.WF := ea_wf hpre hk _
  have hl : ∀ {o : Nat}, o + 8 ≤ 40 → (Sym.load 1 o 8).eval E = lw m o := fun ho => ea_lw hpre hD.bs _ ho
  ok_split wF4_ok with hsp hkp hdi hsi hdx hcx h136 h144 h152 h216 hww hrg
  have h2m : r2S.eval E = BitVec.ofNat 64 (2 * mI m i) := by
    show BinOp.apply .add .W64 (st.data.regs.get64 .r15) (st.data.regs.get64 .r15) = _
    rw [hD.r15, add_self_ofNat]
  refine walk_thenW hp wF4 hwf (by walk_ret)
    (allWithin_box (r := 0) (lo := 0) (hi := 1280) wF4 wF4_w rfl (by decide) (covF hpre)) hD.pc
    (ea_match hpre hD.rsp hD.r8 _)
    ⟨fun st3 ⟨hm3, _, hpc3⟩ => ?_, trivial⟩
  have hk3 : Kept st.data.dmem st3.data.dmem := hm3.kept hwf
  have hkr : ∀ q ∈ [Reg64.rbp, .r13], st3.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    hm3.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
  have hsp3 : rspOf st3.data = Fb m + BitVec.ofNat 64 120 := (hm3.regs .rsp _ hsp).trans (eval_ptr rfl 120)
  have hw3 : ∀ o, o + 8 ≤ 1280 → word st3.data.dmem (Fb m + BitVec.ofNat 64 o) =
      (loadSym wF4.S0.mem 0 o 8).eval E :=
    fun o ho => hm3.word hwf (r := 0) (sz := 1280) (by rw [hrg]; rfl) rfl ho
  have hf3 := frR hm3 hwf hww (r := 0) (b := Fb m) (sz := 1280) rfl (by decide)
  have hB3 : Bs m i st3 := bs_keep hpre hD.bs hf3 (fun p ⟨q, hq, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> simp only at h1 h2 <;> unfold FR <;> omega)
    (hkr .rbp (by simp)) hm3.df hk3
  have hdi3 : st3.data.regs.get64 .rdi = lw m 8 := (hm3.regs .rdi _ hdi).trans (hl (by decide))
  have hsi3 : st3.data.regs.get64 .rsi = lw m 16 := (hm3.regs .rsi _ hsi).trans (hl (by decide))
  have hdx3 : st3.data.regs.get64 .rdx = lw m 32 := (hm3.regs .rdx _ hdx).trans (hl (by decide))
  have hcx3 : st3.data.regs.get64 .rcx = BitVec.ofNat 64 (2 * mI m i) := (hm3.regs .rcx _ hcx).trans h2m
  have hP : WhirRow.Pre st3.data := by
    rw [WhirRow.Pre, hsp3]
    exact frame_part hmF hnF hk3 (o := 120) (n := 8) (by decide) (by decide)
  refine call_leafW hpc3 hrow hP (fun _ h => h.elim) fun st4 hpc4 hsp4 hq4 => .done _ ?_
  obtain ⟨hax4, hdx4, hd4, hsv4⟩ := hq4
  have hB4 : Bs m i st4 := bs_keep hpre hB3 (X := fun _ => False) (SameOutside.of_eq hd4 _) (fun p h => h.elim)
    (hsv4.1 .rbp rfl) hsv4.2.2 hsv4.2.1
  refine ⟨hpc4, hB4, rsp_back hsp3 hsp4, hD.tag, (hsv4.1 .r13 rfl).trans ((hkr .r13 (by simp)).trans hD.r13),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hax4, whirBad, hsi3, hdx3, hcx3, hdi3]
    unfold fl rowA
    split <;> rfl
  · rw [hdx4, whirBad, hsi3, hdx3, hcx3]
    unfold fl rowA
    split <;> rfl
  · rw [hd4, hw3 136 (by decide), h136]; exact hl (by decide)
  · rw [hd4, hw3 144 (by decide), h144]; exact hl (by decide)
  · rw [hd4, hw3 152 (by decide), h152]; exact h2m
  · rw [hd4, hw3 216 (by decide), h216]; exact hl (by decide)

/-- **The `F64` arm**: `row`'s arguments from `self`, lane `2 m`. -/
theorem armSW {k : Nat} (hp : Placed code k) (hrow8 : SpecW (Labels.label row8L) WhirRow8.Pre WhirRow8.Wt WhirRow8.Post)
    {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState) (hD : D158 k m i st) :
    Eventually (wstep (Wt m)) (P169 k m i) st := by
  have hk := hD.bs.fix.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  let E := EA m st.data (Host.addrOf (k + 169)).toBitVec
  have hwf : E.WF := ea_wf hpre hk _
  have hl : ∀ {o : Nat}, o + 8 ≤ 40 → (Sym.load 1 o 8).eval E = lw m o := fun ho => ea_lw hpre hD.bs _ ho
  ok_split wS23_ok with hsp hkp hdi hsi hdx hcx hr15 h136 h144 h152 hww hrg
  have h2m : r2S.eval E = BitVec.ofNat 64 (2 * mI m i) := by
    show BinOp.apply .add .W64 (st.data.regs.get64 .r15) (st.data.regs.get64 .r15) = _
    rw [hD.r15, add_self_ofNat]
  refine walk_thenW hp wS23 hwf (by walk_ret)
    (allWithin_box (r := 0) (lo := 0) (hi := 1280) wS23 wS23_w rfl (by decide) (covF hpre)) hD.pc
    (ea_match hpre hD.rsp hD.r8 _)
    ⟨fun st3 ⟨hm3, _, hpc3⟩ => ?_, trivial⟩
  have hk3 : Kept st.data.dmem st3.data.dmem := hm3.kept hwf
  have hkr : ∀ q ∈ [Reg64.rbp, .r13], st3.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    hm3.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
  have hsp3 : rspOf st3.data = Fb m + BitVec.ofNat 64 120 := (hm3.regs .rsp _ hsp).trans (eval_ptr rfl 120)
  have hw3 : ∀ o, o + 8 ≤ 1280 → word st3.data.dmem (Fb m + BitVec.ofNat 64 o) =
      (loadSym wS23.S0.mem 0 o 8).eval E :=
    fun o ho => hm3.word hwf (r := 0) (sz := 1280) (by rw [hrg]; rfl) rfl ho
  have hf3 := frR hm3 hwf hww (r := 0) (b := Fb m) (sz := 1280) rfl (by decide)
  have hB3 : Bs m i st3 := bs_keep hpre hD.bs hf3 (fun p ⟨q, hq, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> simp only at h1 h2 <;> unfold FR <;> omega)
    (hkr .rbp (by simp)) hm3.df hk3
  have hdi3 : st3.data.regs.get64 .rdi = lw m 16 := (hm3.regs .rdi _ hdi).trans (hl (by decide))
  have hsi3 : st3.data.regs.get64 .rsi = lw m 24 := (hm3.regs .rsi _ hsi).trans (hl (by decide))
  have hdx3 : st3.data.regs.get64 .rdx = lw m 32 := (hm3.regs .rdx _ hdx).trans (hl (by decide))
  have hcx3 : st3.data.regs.get64 .rcx = BitVec.ofNat 64 (2 * mI m i) := (hm3.regs .rcx _ hcx).trans h2m
  have hP : WhirRow8.Pre st3.data := by
    rw [WhirRow8.Pre, hsp3]
    exact frame_part hmF hnF hk3 (o := 120) (n := 8) (by decide) (by decide)
  refine call_leafW hpc3 hrow8 hP (fun _ h => h.elim) fun st4 hpc4 hsp4 hq4 => .done _ ?_
  obtain ⟨hax4, hdx4, hd4, hsv4⟩ := hq4
  have hB4 : Bs m i st4 := bs_keep hpre hB3 (X := fun _ => False) (SameOutside.of_eq hd4 _) (fun p h => h.elim)
    (hsv4.1 .rbp rfl) hsv4.2.2 hsv4.2.1
  refine ⟨hpc4, hB4, rsp_back hsp3 hsp4, hD.tag, (hsv4.1 .r13 rfl).trans ((hkr .r13 (by simp)).trans hD.r13),
    (hsv4.1 .r15 rfl).trans ((hm3.regs .r15 _ hr15).trans h2m), ?_, ?_, ?_, ?_, ?_⟩
  · rw [hax4, whir8Bad, hsi3, hdx3, hcx3, hdi3]
    unfold fl8 row8A
    split <;> rfl
  · rw [hdx4, whir8Bad, hsi3, hdx3, hcx3]
    unfold fl8 row8A
    split <;> rfl
  · rw [hd4, hw3 136 (by decide), h136]; exact hl (by decide)
  · rw [hd4, hw3 144 (by decide), h144]; exact hl (by decide)
  · rw [hd4, hw3 152 (by decide), h152]; exact hl (by decide)

end

end

end X86.Pilot.NC33Model
