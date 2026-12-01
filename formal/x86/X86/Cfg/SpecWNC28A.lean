module

public import X86.Pilot.NC28Steps4
public import X86.Cfg.SpecWNC28Model
public import X86.Cfg.SpecWBlock
public import X86.Cfg.SpecWRows

/-!
# `Dense::table`'s pool task, every step's writes confined: the entry, an item's head, the division, the rows
-/

namespace X86.Pilot.NC28Steps1

open X86.Sym X86.Code.F.New_call_256db43a X86.Pilot.NC28Walks X86.Pilot.NC28Model X86.Pilot.NC28Kit
open X86.Pilot.EndRun (mapped_sub)

@[expose] public section

section
variable [XHostV]

/-- **The prologue**: the first block's head, or the return. -/
theorem entryW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (X86.wstep (Wt m)) (fun st => H22 k m (sOf m) st ∨ Ret m st) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  obtain ⟨hsa, hg, ht⟩ := geo hpre.kLo
  obtain ⟨hmS, hnS⟩ := mapSA hpre (Kept.refl m.dmem)
  unfold NoWrap at hnS
  let E0 := Env.ofMachine m [(SA m, 56)] (fun _ => 0) 0
  have hwf0 : E0.WF := Env.wf_of ⟨⟨hmS, hnS⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match E0 SE m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 48).trans (sa48 m)).symm, trivial⟩ trivial trivial trivial
  ok_split wE_ok with hsp1 hbp1 hkp1 hsv1 hww1 hrg1
  refine walk_thenW hp wE hwf0 (by walk_ret)
    (allWithin_box (r := 0) (lo := 0) (hi := 48) wE wE_w rfl (by decide) (covSA hpre)) rfl hm0
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 := frR hm1 hwf0 hww1 (r := 0) (b := SA m) (sz := 56) rfl (by decide)
  have hX1 : ∀ p : BitVec 64,
      (∃ q ∈ [(0, 0, 48)], (SA m).toNat + q.2.1 ≤ p.toNat ∧ p.toNat < (SA m).toNat + q.2.2) →
      (SA m).toNat ≤ p.toNat ∧ p.toNat < (SA m).toNat + 48 := by
    rintro p ⟨q, hq, h1, h2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    exact ⟨h1, h2⟩
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf0
  have hkp : ∀ q ∈ [Reg64.rdi, .rsi, .rdx], st1.data.regs.get64 q = m.regs.get64 q := fun q hq =>
    hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp1 q hq))
  have hrsp1 : rspOf st1.data = G m + BitVec.ofNat 64 128 := by
    rw [show rspOf st1.data = _ from hm1.regs .rsp _ hsp1]
    show BinOp.apply .sub .W64 (BinOp.apply .and .W64 ((Sym.ptr 0 0).eval E0) (BitVec.ofNat 64 18446744073709551584))
      (BitVec.ofNat 64 3584) = _
    rw [show (Sym.ptr 0 0).eval E0 = SA m from (eval_ptr rfl 0).trans (BitVec.add_zero _)]
    simp only [BinOp.apply, low_W64, ext_W64]
    unfold G
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits]
    generalize (SA m &&& BitVec.ofNat 64 18446744073709551584).toNat = a
    omega
  have hrbp1 : st1.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40 := (hm1.regs .rbp _ hbp1).trans (eval_ptr rfl 40)
  have hw1 : ∀ o, o + 8 ≤ 56 →
      word st1.data.dmem (SA m + BitVec.ofNat 64 o) = (loadSym wE.S0.mem 0 o 8).eval E0 :=
    fun o ho => hm1.word hwf0 (r := 0) (sz := 56) (by rw [hrg1]; rfl) rfl ho
  have hcf1 : CallFrame m (SA m) (ws m) st1.data := by
    refine ⟨fun p hp => ?_, hm1.df, hk1⟩
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hw1 0 (by decide)).trans (by rw [beq_iff_eq.mp (List.all_eq_true.mp hsv1 0 (by simp))]; rfl)
    · exact (hw1 8 (by decide)).trans (by rw [beq_iff_eq.mp (List.all_eq_true.mp hsv1 1 (by simp))]; rfl)
    · exact (hw1 16 (by decide)).trans (by rw [beq_iff_eq.mp (List.all_eq_true.mp hsv1 2 (by simp))]; rfl)
    · exact (hw1 24 (by decide)).trans (by rw [beq_iff_eq.mp (List.all_eq_true.mp hsv1 3 (by simp))]; rfl)
    · exact (hw1 32 (by decide)).trans (by rw [beq_iff_eq.mp (List.all_eq_true.mp hsv1 4 (by simp))]; rfl)
    · exact (hw1 40 (by decide)).trans (by rw [beq_iff_eq.mp (List.all_eq_true.mp hsv1 5 (by simp))]; rfl)
    · refine (hw1 48 (by decide)).trans ?_
      rw [beq_iff_eq.mp wE_ret]
      show E0.load 0 48 8 = _
      rw [load_eq (r := 0) rfl hmS (by decide), sa48]
  -- The prologue's writes are in the stack.
  have hst1 : SameOutside m.dmem st1.data.dmem (InRange (T0 m) 3792) :=
    hf1.mono fun p hp => by have := hX1 p hp; rw [inRange_iff (by omega)]; omega
  have kC := hpre.cK
  have c0 := hpre.cNw
  unfold Apart at kC
  unfold NoWrap at c0
  have hcl1 : ∀ o, o + 8 ≤ 40 → word st1.data.dmem (clo m + BitVec.ofNat 64 o) = cw m o := fun o ho =>
    hst1.word fun j hj h => by
      rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
        toNat_add_ofNat _ _ (by omega)] at h
      omega
  obtain ⟨hmG, hnG⟩ := mapG hpre hk1
  unfold NoWrap at hnG
  have hmC := hpre.cMap.of_kept hk1
  have hmS1 := hmS.of_kept hk1
  let EP := Env.ofMachine st1.data [(G m, 3712), (SA m, 56), (clo m, 40)] (fun _ => 0) 0
  have hwfP : EP.WF := by
    show (Env.ofMachine st1.data [(G m, 3712), (SA m, 56), (clo m, 40)] (fun _ => 0) 0).WF
    env_wf
  have hl1 : ∀ o, o + 8 ≤ 40 → (Sym.load 2 o 8).eval EP = cw m o :=
    fun o ho => (load_eq (r := 2) rfl hmC ho).trans (hcl1 o ho)
  have hmP : Match EP SP st1.data := by
    have h0 : Match EP (init [3712, 56, 40] (F0 ++ [(.rdi, .ptr 2 0)])) st1.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hrsp1.trans (eval_ptr rfl 128).symm,
        hrbp1.trans (eval_ptr rfl 40).symm,
        (hkp .rdi (by simp)).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 3712) rfl]; omega)
  have hcond : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 (.reg .rsi) (.reg .rdx))).eval EP = b →
      (b = true ↔ eOf m ≤ sOf m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult] at hb
    rw [← hb, show (Sym.reg .rsi).eval EP = _ from hkp .rsi (by simp),
      show (Sym.reg .rdx).eval EP = _ from hkp .rdx (by simp)]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
    rfl
  ok_split wP_ok with x1 x2 x3 f1 rcx2 s168 s176 s184 s192 s200 hww2 hrg2
  have hwP : ∀ (st' : MachineState) {S : SState}, Match EP S st'.data → ∀ {lim : List (Nat × Nat × Nat)},
      writesWithin S lim = true → limIn lim 0 3712 = true → limAv lim 0 168 = true →
      SameOutside st1.data.dmem st'.data.dmem (limF m lim) ∧ CallFrame m (SA m) (ws m) st'.data := by
    intro st' S hm' lim hw hin hav
    have hf := frW hm' hwfP hw (sz := 3712) rfl hin
    refine ⟨hf, hcf1.keep hf (fun p hp i hi ⟨q, hq, h1, h2⟩ => ?_) hm'.df (hm'.kept hwfP)⟩
    have := List.all_eq_true.mp hin q hq
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    have hp8 : p.1 + 8 ≤ 56 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h1 h2
    omega
  refine walk_thenW hp wP hwfP (by walk_ret)
    (allWithin_box (r := 0) (lo := 0) (hi := 3712) wP wP_w rfl (by decide) (covG hpre)) hpc1 hmP
      ⟨fun st2 ⟨hm2, hc2, hpc2⟩ => .done _ (.inr ?_),
    fun st2 ⟨hm2, hc2, hpc2⟩ => .done _ (.inl ?_), trivial⟩
  · -- An empty range.
    have hes := (hcond _ hc2.1).mp rfl
    obtain ⟨hf2, hcf2⟩ := hwP st2 hm2 x2 (by decide) (by decide)
    have ex := x1
    unfold exitOk at ex
    ok_split ex with hsp2 hpop2
    refine ⟨exit_ret (r := 1) rfl hmS1 (o := 48) (by decide) (hcf1.word_at (by simp [ws])) hpc2,
      exit_rsp hm2 rfl hsp2 (k := 56) (by
        rw [← sa48 m, BitVec.add_assoc, ← BitVec.ofNat_add]),
      fun b h1 h2 => absurd h2 (by omega), (hst1.trans hf2).mono fun p h => .inr (h.elim id fun h => ?_),
      exit_saved hm2 rfl hmS1 hpop2 (fun p hp => ?_) (fun q hq hn => ?_), hcf2.kept, hcf2.df⟩
    · obtain ⟨q, hq, h1, h2⟩ := h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      exact f_stack hpre ⟨by simp only at h1; omega, by simp only at h2; omega⟩
    · simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by decide, hcf1.word_at (by simp [ws])⟩
      · exact ⟨by decide, hcf1.word_at (by simp [ws])⟩
      · exact ⟨by decide, hcf1.word_at (by simp [ws])⟩
      · exact ⟨by decide, hcf1.word_at (by simp [ws])⟩
      · exact ⟨by decide, hcf1.word_at (by simp [ws])⟩
      · exact ⟨by decide, hcf1.word_at (by simp [ws])⟩
    · have := calleeSaved_mem hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd (by simp [pops]) hn
  · -- The first block's head.
    have hlt : sOf m < eOf m := by
      have := hcond _ hc2.1
      simp only [Bool.false_eq_true, false_iff, Nat.not_le] at this
      exact this
    obtain ⟨hf2, hcf2⟩ := hwP st2 hm2 hww2 (by decide) (by decide)
    have hW : ∀ o, o + 8 ≤ 3712 → fw m st2.data.dmem o = (loadSym wP.S1.mem 0 o 8).eval EP :=
      fun o ho => hm2.word hwfP (r := 0) (sz := 3712) (by rw [hrg2]; rfl) rfl ho
    have hrbp2 : st2.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40 := by
      have f := f1
      unfold frOk at f
      ok_split f with a1 a2
      exact (hm2.regs .rbp _ a2).trans (eval_ptr rfl 40)
    refine ⟨hpc2, Nat.le_refl _, hlt, ?_, ?_, ⟨hrbp2, hcf2, ?_, ?_, ?_, ?_, ?_⟩,
      fun b' h1 h2 => absurd h2 (by omega),
      (hst1.trans hf2).mono fun p h => .inr (h.elim id fun h => ?_)⟩
    · have f := f1
      unfold frOk at f
      ok_split f with a1 a2
      exact (hm2.regs .rsp _ a1).trans (eval_ptr rfl 128)
    · rw [hm2.regs .rcx _ rcx2, show (Sym.reg .rsi).eval EP = _ from hkp .rsi (by simp)]
      exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (m.regs.get64 .rsi).isLt).symm)
    · rw [hW 168 (by decide), s168]; exact hl1 24 (by decide)
    · rw [hW 176 (by decide), s176]; exact hl1 32 (by decide)
    · rw [hW 184 (by decide), s184]; exact hl1 16 (by decide)
    · rw [hW 192 (by decide), s192]; exact hl1 8 (by decide)
    · rw [hW 200 (by decide), s200]; exact hkp .rdx (by simp)
    · obtain ⟨q, hq, h1, h2⟩ := h
      have := List.all_eq_true.mp (show limIn [(0, 168, 208)] 0 3712 = true by decide) q hq
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
      exact f_stack hpre ⟨by omega, by omega⟩

end

end

end X86.Pilot.NC28Steps1

namespace X86.Pilot.NC28Steps2

open X86.Sym X86.Code.F.New_call_256db43a X86.Pilot.NC28Walks X86.Pilot.NC28Model X86.Pilot.NC28Kit
open X86.Pilot.EndRun (mapped_sub)

@[expose] public section

section
variable [XHostV]

/-- **A block's head**: the partial zeroed, `block(b, n, blocks)`. -/
theorem hstepW {k : Nat} (hp : Placed code k) (hbl : SpecW (Labels.label blockL) Block.Pre Block.Wt Block.Post)
  {m : MachineData}
    (hpre : Pre m) {b : Nat} (st : MachineState) (hH : H22 k m b st) : Eventually (X86.wstep (Wt m)) (A34 k m b) st :=
      by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hb : b ≤ eOf m := Nat.le_of_lt hH.lt
  have hlt := hH.lt
  have hk := hH.fx.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  have hmN := hpre.nMap.of_kept hk
  have hmB := hpre.bMap.of_kept hk
  have nN := hpre.nNw
  have nB' := hpre.bNw
  have aN := hpre.nK
  have aB := hpre.bK
  have aNB := hpre.nb
  unfold NoWrap at hnG hnS nN nB'
  unfold Apart at aN aB aNB
  let E := Env.ofMachine st.data [(G m, 3712), (SA m, 56), (nP m, 8), (bP m, 8)] (fun _ => 0)
    (Host.addrOf (k + 34)).toBitVec
  have hwf : E.WF := by
    show (Env.ofMachine st.data [(G m, 3712), (SA m, 56), (nP m, 8), (bP m, 8)] (fun _ => 0)
      (Host.addrOf (k + 34)).toBitVec).WF
    env_wf
  have hm : Match E SO st.data := by
    have h0 : Match E (init [3712, 56, 8, 8] (F0 ++ [])) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 128).symm,
        hH.fx.rbp.trans (eval_ptr rfl 40).symm, trivial⟩ trivial trivial trivial
    refine ((h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 3712) rfl]; omega)).withAlias
      ?_).withAlias ?_
    · exact alias_ld (r0 := 0) (r := 2) rfl hmG (by decide) rfl hH.fx.c192
    · exact alias_ld (r0 := 0) (r := 3) rfl hmG (by decide) rfl hH.fx.c184
  ok_split wO_ok with hc hdi hsi hdx h208 hz hww hrg
  refine walk_thenW hp wO hwf (by walk_ret)
    (allWithin_box (r := 0) (lo := 0) (hi := 3712) wO wO_w rfl (by decide) (covG hpre)) hH.pc hm
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  unfold callOk at hc
  ok_split hc with hsp hbp
  have hf1 := frW hm1 hwf hww (m := m) (sz := 3712) rfl (by decide)
  have hrbp1 : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp :=
    ((hm1.regs .rbp _ hbp).trans (eval_ptr rfl 40)).trans hH.fx.rbp.symm
  have hk1 := hm1.kept hwf
  have hF1 := fx_keep hpre hH.fx hf1 (limX (by decide) (by decide)) hrbp1 hm1.df hk1
  have hD1 := dn_keep hpre hb hH.dn hf1 (limI (by decide))
  have hw : ∀ o, o + 8 ≤ 3712 → fw m st1.data.dmem o = (loadSym wO.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 3712) (by rw [hrg]; rfl) rfl ho
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 120 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 120)
  have hnw : word st.data.dmem (nP m) = word m.dmem (nP m) := by
    have h0 := rdW hpre hb hH.dn.frame hpre.nNw hpre.nK hpre.nO (o := 0) (by decide)
    rwa [add0] at h0
  have hbw : word st.data.dmem (bP m) = word m.dmem (bP m) := by
    have h0 := rdW hpre hb hH.dn.frame hpre.bNw hpre.bK hpre.bO (o := 0) (by decide)
    rwa [add0] at h0
  have hrsi : st1.data.regs.get64 .rsi = word m.dmem (nP m) := by
    rw [hm1.regs .rsi _ hsi, show (Sym.load 2 0 8).eval E = E.load 2 0 8 from rfl, load_eq rfl hmN (by decide),
      BitVec.add_zero, hnw]
  have hrdx : st1.data.regs.get64 .rdx = word m.dmem (bP m) := by
    rw [hm1.regs .rdx _ hdx, show (Sym.load 3 0 8).eval E = E.load 3 0 8 from rfl, load_eq rfl hmB (by decide),
      BitVec.add_zero, hbw]
  have hrdi : st1.data.regs.get64 .rdi = BitVec.ofNat 64 b := (hm1.regs .rdi _ hdi).trans hH.rcx
  have hP : Block.Pre st1.data := by
    refine ⟨by rw [hrdx]; intro h; exact hpre.bPos (by unfold nB; rw [h]; rfl), ?_, ?_⟩
    · rw [hsp1]; exact (mapped_sub hmG hnG (by rw [g_add hpre (by decide)]; omega)
        (by rw [g_add hpre (by decide)]; omega)).of_kept hk1
    · unfold NoWrap; rw [hsp1, g_add hpre (by decide)]; omega
  refine CallFrame.stepW hF1.cf hpc1 hbl hP (fun _ h => h.elim) (X := fun _ => False)
    (fun d' hq => ⟨fun p _ => by rw [hq.2.2.1], hq.2.2.2⟩) (fun _ _ _ _ h => h)
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hax, hdx2, hd2, -⟩ := hq
  obtain ⟨-, -, hlo, hhi⟩ := bnd hpre hH.lt
  have heb : eOf m < 2 ^ 64 := (m.regs.get64 .rdx).isLt
  refine ⟨hpc2, by rw [rsp_back hsp1 hsp2], ?_, ?_,
    ⟨hH.ge, hH.lt, fx_eqd hF1 hd2 (hcs2 .rbp rfl) hcf2, ?_, by rw [hd2]; exact hD1⟩, ?_⟩
  · rw [hax, hrsi, hrdi, hrdx]; exact blk_lo _ _ (by omega) hlo
  · rw [hdx2, hrsi, hrdi, hrdx]; exact blk_hi _ _ (by omega) hhi
  · rw [hd2, hw 208 (by decide), h208]; exact hH.rcx
  · intro i hi cc hcc
    rw [hd2, hw (320 + 16 * i + 8 * cc) (by omega)]
    have := List.all_eq_true.mp hz (2 * i + cc) (List.mem_range.mpr (by omega))
    rw [show 320 + 8 * (2 * i + cc) = 320 + 16 * i + 8 * cc by omega] at this
    rw [beq_iff_eq.mp this]
    rfl

/-- **Back from `block`**: the first item's head, or the output of an empty block. -/
theorem bstepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {b : Nat} (st : MachineState)
    (hA : A34 k m b st) : Eventually (X86.wstep (Wt m)) (fun st' => I43 k m b (loB m b) st' ∨ S370 k m b st') st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hB := hA.bk
  have hb : b ≤ eOf m := Nat.le_of_lt hB.lt
  have hk := hB.fx.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  have hmF := hpre.fMap.of_kept hk
  have hmM : Mapped st.data.dmem (mP m) 8 := (mapped_sub hpre.mMap hpre.mNw (Nat.le_refl _) (by omega)).of_kept hk
  have nF := hpre.fNw
  have nM := hpre.mNw
  have aF := hpre.fK
  have aM := hpre.mK
  have aFM := hpre.fm
  unfold NoWrap at hnG hnS nF nM
  unfold Apart at aF aM aFM
  let E := Env.ofMachine st.data [(G m, 3712), (SA m, 56), (fcP m, 16), (mP m, 8)] (fun _ => 0) 0
  have hwf : E.WF := by
    show (Env.ofMachine st.data [(G m, 3712), (SA m, 56), (fcP m, 16), (mP m, 8)] (fun _ => 0) 0).WF
    env_wf
  have hfw : ∀ o, o + 8 ≤ 16 →
      word st.data.dmem (fcP m + BitVec.ofNat 64 o) = word m.dmem (fcP m + BitVec.ofNat 64 o) :=
    fun o ho => rdW hpre hb hB.dn.frame hpre.fNw hpre.fK hpre.fO ho
  have hm : Match E SB st.data := by
    have h0 : Match E (init [3712, 56, 16, 8] (F0 ++ [])) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 128).symm,
        hB.fx.rbp.trans (eval_ptr rfl 40).symm, trivial⟩ trivial trivial trivial
    refine ((h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 3712) rfl]; omega)).withAlias
      ?_).withAlias ?_
    · exact alias_ld (r0 := 0) (r := 2) rfl hmG (by decide) rfl hB.fx.c168
    · exact alias_ld (r0 := 2) (r := 3) rfl hmF (by decide) rfl (hfw 8 (by decide))
  obtain ⟨hl1, hh1, hlo, hhi⟩ := bnd hpre hB.lt
  have hcB : ∀ v : Bool, cB.eval E = v → (v = true ↔ hiB m b ≤ loB m b) := by
    intro v hv
    simp only [cB, SBool.eval, CmpOp.apply, low_W64] at hv
    rw [← hv, show (Sym.reg .rax).eval E = _ from hA.rax, show (Sym.reg .rdx).eval E = _ from hA.rdx,
      ult_ofNat (by omega) (by omega)]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
  ok_split wB_ok with r0 r1 f0 s224 ww0 f1 h14 s216 s160 s224' ww1
  refine walk_thenW hp wB hwf (by walk_ret)
    (allWithin_box (r := 0) (lo := 0) (hi := 3712) wB wB_w rfl (by decide) (covG hpre)) hA.pc hm
      ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ (.inr ?_),
    fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ (.inl ?_), trivial⟩
  · have hle := (hcB _ hc1.1).mp rfl
    unfold frOk at f0
    ok_split f0 with hsp hbp
    have hf1 := frW hm1 hwf ww0 (m := m) (sz := 3712) rfl (by decide)
    have hrbp1 : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp :=
      ((hm1.regs .rbp _ hbp).trans (eval_ptr rfl 40)).trans hB.fx.rbp.symm
    refine ⟨hpc1, (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 128),
      ⟨hB.ge, hB.lt, fx_keep hpre hB.fx hf1 (limX (by decide) (by decide)) hrbp1 hm1.df (hm1.kept hwf),
        (fwL hpre hf1 (lo := 208) (hi := 216) (by decide) (by omega) (by omega) (by omega)).trans hB.w208,
        dn_keep hpre hb hB.dn hf1 (limI (by decide))⟩, ?_⟩
    rw [show hiB m b - loB m b = 0 by omega]
    exact pw_keep hpre hA.pw hf1 (by decide)
  · have hlt : loB m b < hiB m b := by
      have := hcB _ hc1.1
      simp only [Bool.false_eq_true, false_iff, Nat.not_le] at this
      exact this
    unfold frOk at f1
    ok_split f1 with hsp hbp
    have hf1 := frW hm1 hwf ww1 (m := m) (sz := 3712) rfl (by decide)
    have hrbp1 : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp :=
      ((hm1.regs .rbp _ hbp).trans (eval_ptr rfl 40)).trans hB.fx.rbp.symm
    have hw : ∀ o, o + 8 ≤ 3712 → fw m st1.data.dmem o = (loadSym wB.S1.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (sz := 3712) (by rw [r1]; rfl) rfl ho
    refine ⟨hpc1, (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 128), (hm1.regs .r14 _ h14).trans hA.rax,
      ⟨⟨hB.ge, hB.lt, fx_keep hpre hB.fx hf1 (limX (by decide) (by decide)) hrbp1 hm1.df (hm1.kept hwf),
        (fwL hpre hf1 (lo := 208) (hi := 216) (by decide) (by omega) (by omega) (by omega)).trans hB.w208,
        dn_keep hpre hb hB.dn hf1 (limI (by decide))⟩, Nat.le_refl _, hlt, ?_, ?_, ?_, ?_⟩⟩
    · rw [hw 224 (by decide), s224']; exact hA.rdx
    · rw [hw 216 (by decide), s216, show (Sym.load 3 0 8).eval E = E.load 3 0 8 from rfl,
        load_eq rfl hmM (by decide)]
      exact rdW hpre hb hB.dn.frame hpre.mNw hpre.mK hpre.mO (by decide)
    · rw [hw 160 (by decide), s160, show (Sym.load 2 8 8).eval E = E.load 2 8 8 from rfl,
        load_eq rfl hmF (by decide)]
      exact hfw 8 (by decide)
    · rw [Nat.sub_self]
      exact pw_keep hpre hA.pw hf1 (by decide)

end

end

end X86.Pilot.NC28Steps2

namespace X86.Pilot.NC28Steps3

open X86.Sym X86.Code.F.New_call_256db43a X86.Pilot.NC28Walks X86.Pilot.NC28Model X86.Pilot.NC28Kit X86.Pilot.NC28Steps2
open X86.Pilot.EndRun (mapped_sub)

@[expose] public section

section
variable [XHostV]

/-- **An item's head**: `m = t / n_chunks`, `k = t % n_chunks`. -/
theorem istepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {b t : Nat} (st : MachineState)
    (hI : I43 k m b t st) : Eventually (X86.wstep (Wt m)) (D52 k m b t) st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hT := hI.it
  have hB := hT.bk
  have hb : b ≤ eOf m := Nat.le_of_lt hB.lt
  have hk := hB.fx.cf.kept
  obtain ⟨htl, hnT⟩ := tLt hpre hB.lt hT.lt
  obtain ⟨hmG, hnG⟩ := mapG hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  have hmC := hpre.ncMap.of_kept hk
  have nC := hpre.ncNw
  have aC := hpre.ncK
  unfold NoWrap at hnG hnS nC
  unfold Apart at aC
  let E := Env.ofMachine st.data [(G m, 3712), (SA m, 56), (ncP m, 8)] (fun _ => 0) 0
  have hwf : E.WF := by
    show (Env.ofMachine st.data [(G m, 3712), (SA m, 56), (ncP m, 8)] (fun _ => 0) 0).WF
    env_wf
  have hm : Match E SI st.data := by
    have h0 : Match E (init [3712, 56, 8] (F0 ++ [])) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hI.rsp.trans (eval_ptr rfl 128).symm,
        hB.fx.rbp.trans (eval_ptr rfl 40).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 3712) rfl]; omega)).withAlias ?_
    exact alias_ld (r0 := 0) (r := 2) rfl hmG (by decide) rfl hT.w216
  have hnc : (Sym.load 2 0 8).eval E = word m.dmem (ncP m) := by
    rw [show (Sym.load 2 0 8).eval E = E.load 2 0 8 from rfl, load_eq rfl hmC (by decide)]
    have h0 := rdW hpre hb hB.dn.frame hpre.ncNw hpre.ncK hpre.ncO (o := 0) (by decide)
    rw [add0] at h0 ⊢
    exact h0
  have hcn : (word m.dmem (ncP m)).toNat = nc m := rfl
  have hc0 : nc m ≠ 0 := hpre.ncPos hnT
  ok_split wI_ok with h_cx h_dx
  refine walk_thenW hp wI hwf (by walk_ret)
    (allWithin_box (r := 0) (lo := 0) (hi := 3712) wI wI_w rfl (by decide) (covG hpre)) hI.pc hm
      ⟨fun st' ⟨_, hc, _⟩ => absurd hc.1 ?_,
    fun ⟨d1, pc1⟩ ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  · intro h
    have h' : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((Sym.load 2 0 8).eval E) ((Sym.load 2 0 8).eval E))
        (BitVec.ofNat 64 0) = true := h
    rw [hnc, toN (word m.dmem (ncP m)), hcn, eqz (by have := (word m.dmem (ncP m)).isLt; omega)] at h'
    exact hc0 (of_decide_eq_true h')
  simp only [Stop.Ok] at hpc1
  subst hpc1
  have hcx1 : d1.regs.get64 .rcx = word m.dmem (ncP m) := (hm1.regs .rcx _ h_cx).trans hnc
  obtain ⟨S', hS'⟩ := Option.isSome_iff_exists.mp wI_ds
  have hdp : (divD .W64 .rcx :: b6.drop 4).IsInfixAt Host.prog (k + 51) :=
    List.IsInfixAt.trans (List.IsInfixAt.trans (show (divD .W64 .rcx :: b6.drop 4).IsInfixAt b6 3 from ⟨[], rfl⟩)
      b6_in_code (List.cons_ne_nil _ _)) hp.1 (List.cons_ne_nil _ _)
  refine Eventually.bindW (div_okW rfl hdp hwf hm1 hS' ?_ ?_
    (written_box (r := 0) (lo := 0) (hi := 3712) (wI_ww hS') rfl (by decide) (covG hpre))) fun ⟨d2, pc2⟩ ⟨hm2, hpc2⟩ =>
      .done _ ?_
  · rw [hm1.getR (r := Reg.low .rdx .W64) h_dx]; rfl
  · rw [get_low, hcx1, low_W64, hcn]; exact hc0
  have hd := wI_d
  rw [hS'] at hd
  simp only [Option.map_some, Option.some.injEq] at hd
  ok_split hd with d_ax d_dx d_fr d_232 d_ww d_rg
  unfold frOk at d_fr
  ok_split d_fr with d_sp d_bp
  have hr14 : (Sym.reg .r14).eval E = BitVec.ofNat 64 t := hI.r14
  have hf := frW (st' := ⟨d2, pc2⟩) hm2 hwf d_ww (m := m) (sz := 3712) rfl (by decide)
  have hrbp : d2.regs.get64 .rbp = st.data.regs.get64 .rbp :=
    ((hm2.regs .rbp _ d_bp).trans (eval_ptr rfl 40)).trans hB.fx.rbp.symm
  refine ⟨hpc2, (hm2.regs .rsp _ d_sp).trans (eval_ptr rfl 128), ?_, ?_,
    ⟨it_keep hpre hf (by decide) hrbp hm2.df (hm2.kept hwf) hT (by decide) (by decide), ?_⟩⟩
  · rw [hm2.regs .rax _ d_ax]
    show BinOp.apply .udiv .W64 ((Sym.reg .r14).eval E) ((Sym.load 2 0 8).eval E) = _
    rw [hr14, hnc, udivN htl, hcn]
    rfl
  · rw [hm2.regs .rdx _ d_dx]
    show BinOp.apply .umod .W64 ((Sym.reg .r14).eval E) ((Sym.load 2 0 8).eval E) = _
    rw [hr14, hnc, umodN htl, hcn]
    rfl
  · exact (hm2.word hwf (r := 0) (sz := 3712) (by rw [d_rg]; rfl) rfl (o := 232) (by decide)).trans
      (by rw [d_232]; exact hr14)

end

end

end X86.Pilot.NC28Steps3

namespace X86.Pilot.NC28Steps4

open X86.Sym X86.Code.F.New_call_256db43a X86.Pilot.NC28Walks X86.Pilot.NC28Model X86.Pilot.NC28Kit X86.Pilot.NC28Steps2
open X86.Pilot.NC28Steps3
open X86.Pilot.EndRun (mapped_sub)

@[expose] public section

section
variable [XHostV]

/-- **The first lane**: `f.lane(2 m)`. -/
theorem rstep1W {k : Nat} (hp : Placed code k) (hrow : SpecW (Labels.label rowL) WhirRow.Pre WhirRow.Wt WhirRow.Post)
    {m : MachineData} (hpre : Pre m) {b t : Nat} (st : MachineState) (hD : D52 k m b t st) :
    Eventually (X86.wstep (Wt m)) (R66 k m b t) st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hV := hD.iv
  have hT := hV.it
  have hB := hT.bk
  have hb : b ≤ eOf m := Nat.le_of_lt hB.lt
  have hk := hB.fx.cf.kept
  have htN := tN hpre hB.lt hT.lt
  obtain ⟨hmG, hnG⟩ := mapG hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  have hmM := hpre.mMap.of_kept hk
  have hmL := hpre.lMap.of_kept hk
  have nM := hpre.mNw
  have nL := hpre.lNw
  have aM := hpre.mK
  have aL := hpre.lK
  have aML := hpre.ml
  unfold NoWrap at hnG hnS nM nL
  unfold Apart at aM aL aML
  let E := Env.ofMachine st.data [(G m, 3712), (SA m, 56), (mP m, 40), (lnP m, 40)] (fun _ => 0)
    (Host.addrOf (k + 66)).toBitVec
  have hwf : E.WF := by env_auto
  have hmw : ∀ o, o + 8 ≤ 40 →
      word st.data.dmem (mP m + BitVec.ofNat 64 o) = word m.dmem (mP m + BitVec.ofNat 64 o) :=
    fun o ho => rdW hpre hb hB.dn.frame hpre.mNw hpre.mK hpre.mO ho
  have hlw : ∀ o, o + 8 ≤ 40 →
      (Sym.load 3 o 8).eval E = word m.dmem (lnP m + BitVec.ofNat 64 o) := fun o ho => by
    rw [show (Sym.load 3 o 8).eval E = E.load 3 o 8 from rfl, load_eq rfl hmL ho]
    exact rdW hpre hb hB.dn.frame hpre.lNw hpre.lK hpre.lO ho
  have hm : Match E SD st.data := by
    have h0 : Match E (init [3712, 56, 40, 40] (F0 ++ [])) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨hD.rsp.trans (eval_ptr rfl 128).symm,
        hB.fx.rbp.trans (eval_ptr rfl 40).symm, trivial⟩ trivial trivial trivial
    refine ((h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 3712) rfl]; omega)).withAlias
      ?_).withAlias ?_
    · exact alias_ld (r0 := 0) (r := 2) rfl hmG (by decide) rfl hT.w160
    · exact alias_ld (r0 := 2) (r := 3) rfl hmM (by decide) rfl (hmw 8 (by decide))
  ok_split wD_ok with hc hdi hsi hdx hcx h15 h12 h13 h14 s152 s144 s288 hww hrg
  refine walk_thenW hp wD hwf (by walk_ret)
    (allWithin_box (r := 0) (lo := 0) (hi := 3712) wD wD_w rfl (by decide) (covG hpre)) hD.pc hm
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  unfold callOk at hc
  ok_split hc with hsp hbp
  have hf1 := frW hm1 hwf hww (m := m) (sz := 3712) rfl (by decide)
  have hrbp1 : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp :=
    ((hm1.regs .rbp _ hbp).trans (eval_ptr rfl 40)).trans hB.fx.rbp.symm
  have hk1 := hm1.kept hwf
  have hV1 := iv_keep hpre hf1 (by decide) hrbp1 hm1.df hk1 hV (by decide) (by decide)
  have hw : ∀ o, o + 8 ≤ 3712 → fw m st1.data.dmem o = (loadSym wD.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 3712) (by rw [hrg]; rfl) rfl ho
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 120 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 120)
  have hrax : (Sym.reg .rax).eval E = BitVec.ofNat 64 (mm m t) := hD.rax
  have hm2 : (m2S).eval E = BitVec.ofNat 64 (2 * mm m t) := by
    show BinOp.apply .add .W64 ((Sym.reg .rax).eval E) ((Sym.reg .rax).eval E) = _
    rw [hrax, addN]
  have hrdi : st1.data.regs.get64 .rdi = coefP m := (hm1.regs .rdi _ hdi).trans (hlw 8 (by decide))
  have hrsi : st1.data.regs.get64 .rsi = BitVec.ofNat 64 (coefN m) :=
    ((hm1.regs .rsi _ hsi).trans (hlw 16 (by decide))).trans (toN _)
  have hrdx : st1.data.regs.get64 .rdx = BitVec.ofNat 64 (strd m) :=
    ((hm1.regs .rdx _ hdx).trans (hlw 32 (by decide))).trans (toN _)
  have hrcx : st1.data.regs.get64 .rcx = BitVec.ofNat 64 (2 * mm m t) := (hm1.regs .rcx _ hcx).trans hm2
  have hbad : WhirRow.bad st1.data = false := by
    unfold WhirRow.bad
    rw [hrcx, hrdx, hrsi]
    have hrf : (2 * mm m t + 2) * strd m ≤ coefN m := hpre.rowF t htN
    exact row_bad (word m.dmem (lnP m + BitVec.ofNat 64 32)).isLt
      (word m.dmem (lnP m + BitVec.ofNat 64 16)).isLt
      (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _)) hrf)
  have hP : WhirRow.Pre st1.data := by
    refine ⟨?_, ?_⟩
    · rw [hsp1]; exact (mapped_sub hmG hnG (by rw [g_add hpre (by decide)]; omega)
        (by rw [g_add hpre (by decide)]; omega)).of_kept hk1
    · unfold NoWrap; rw [hsp1, g_add hpre (by decide)]; omega
  refine CallFrame.stepW hV1.it.bk.fx.cf hpc1 hrow hP (fun _ h => h.elim) (X := fun _ => False)
    (fun d' hq => ⟨fun p _ => by rw [hq.2.2.1], hq.2.2.2⟩) (fun _ _ _ _ h => h)
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hax, hdx2, hd2, hsv2⟩ := hq
  rw [hbad] at hax hdx2
  simp only [Bool.false_eq_true, ↓reduceIte] at hax hdx2
  refine ⟨hpc2, by rw [rsp_back hsp1 hsp2], ?_, by rw [hdx2, hrdx], ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    iv_eqd hpre hV1 hd2 (hcs2 .rbp rfl) hsv2.2.2⟩
  · rw [hax, hrdi, hrcx, hrdx, shl4]; rfl
  · rw [hcs2 .r12 rfl, hm1.regs .r12 _ h12, show (Sym.load 0 160 8).eval E = E.load 0 160 8 from rfl,
      load_eq rfl hmG (by decide)]
    exact hT.w160
  · rw [hcs2 .r13 rfl, hm1.regs .r13 _ h13]; exact hrax
  · rw [hcs2 .r14 rfl, hm1.regs .r14 _ h14]; exact hD.rdx
  · rw [hcs2 .r15 rfl, hm1.regs .r15 _ h15]; exact hm2
  · rw [hd2, hw 152 (by decide), s152]; exact hlw 8 (by decide)
  · rw [hd2, hw 144 (by decide), s144, hlw 16 (by decide)]; exact toN _
  · rw [hd2, hw 288 (by decide), s288, hlw 32 (by decide)]; exact toN _

/-- **The second lane**: `f.lane(2 m + 1)`. -/
theorem rstep2W {k : Nat} (hp : Placed code k) (hrow : SpecW (Labels.label rowL) WhirRow.Pre WhirRow.Wt WhirRow.Post)
    {m : MachineData} (hpre : Pre m) {b t : Nat} (st : MachineState) (hR : R66 k m b t st) :
    Eventually (X86.wstep (Wt m)) (R74 k m b t) st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hV := hR.iv
  have hT := hV.it
  have hB := hT.bk
  have hk := hB.fx.cf.kept
  have htN := tN hpre hB.lt hT.lt
  obtain ⟨hmG, hnG⟩ := mapG hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  unfold NoWrap at hnG hnS
  let E := Env.ofMachine st.data [(G m, 3712), (SA m, 56)] (fun _ => 0) (Host.addrOf (k + 74)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E SR1 st.data := by
    have h0 : Match E (init [3712, 56] (F0 ++ [])) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hR.rsp.trans (eval_ptr rfl 128).symm,
        hB.fx.rbp.trans (eval_ptr rfl 40).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 3712) rfl]; omega)
  have hld : ∀ o, o + 8 ≤ 3712 → (Sym.load 0 o 8).eval E = fw m st.data.dmem o :=
    fun o ho => load_eq (r := 0) rfl hmG ho
  ok_split wR1_ok with hc hdi hsi hdx hcx h13 hbx hkp s272 hww hrg
  refine walk_thenW hp wR1 hwf (by walk_ret)
    (allWithin_box (r := 0) (lo := 0) (hi := 3712) wR1 wR1_w rfl (by decide) (covG hpre)) hR.pc hm
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  unfold callOk at hc
  ok_split hc with hsp hbp
  have hf1 := frW hm1 hwf hww (m := m) (sz := 3712) rfl (by decide)
  have hrbp1 : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp :=
    ((hm1.regs .rbp _ hbp).trans (eval_ptr rfl 40)).trans hB.fx.rbp.symm
  have hk1 := hm1.kept hwf
  have hV1 := iv_keep hpre hf1 (by decide) hrbp1 hm1.df hk1 hV (by decide) (by decide)
  have hw : ∀ o, o + 8 ≤ 3712 → fw m st1.data.dmem o = (loadSym wR1.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 3712) (by rw [hrg]; rfl) rfl ho
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 120 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 120)
  have hm21 : m21S.eval E = BitVec.ofNat 64 (2 * mm m t + 1) := by
    show BinOp.apply .add .W64 (BinOp.apply .mul .W64 ((Sym.reg .r13).eval E) (BitVec.ofNat 64 2))
      (BitVec.ofNat 64 1) = _
    rw [show (Sym.reg .r13).eval E = _ from hR.r13, m21N]
  have hrdi : st1.data.regs.get64 .rdi = coefP m := (hm1.regs .rdi _ hdi).trans ((hld 152 (by decide)).trans hR.w152)
  have hrsi : st1.data.regs.get64 .rsi = BitVec.ofNat 64 (coefN m) :=
    (hm1.regs .rsi _ hsi).trans ((hld 144 (by decide)).trans hR.w144)
  have hrdx : st1.data.regs.get64 .rdx = BitVec.ofNat 64 (strd m) :=
    (hm1.regs .rdx _ hdx).trans ((hld 288 (by decide)).trans hR.w288)
  have hrcx : st1.data.regs.get64 .rcx = BitVec.ofNat 64 (2 * mm m t + 1) := (hm1.regs .rcx _ hcx).trans hm21
  have hsl : strd m < 2 ^ 64 := (word m.dmem (lnP m + BitVec.ofNat 64 32)).isLt
  have hcl : coefN m < 2 ^ 64 := (word m.dmem (lnP m + BitVec.ofNat 64 16)).isLt
  have hbad : WhirRow.bad st1.data = false := by
    unfold WhirRow.bad
    rw [hrcx, hrdx, hrsi]
    exact row_bad hsl hcl (hpre.rowF t htN)
  have hP : WhirRow.Pre st1.data := by
    refine ⟨?_, ?_⟩
    · rw [hsp1]; exact (mapped_sub hmG hnG (by rw [g_add hpre (by decide)]; omega)
        (by rw [g_add hpre (by decide)]; omega)).of_kept hk1
    · unfold NoWrap; rw [hsp1, g_add hpre (by decide)]; omega
  refine CallFrame.stepW hV1.it.bk.fx.cf hpc1 hrow hP (fun _ h => h.elim) (X := fun _ => False)
    (fun d' hq => ⟨fun p _ => by rw [hq.2.2.1], hq.2.2.2⟩) (fun _ _ _ _ h => h)
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hax, hdx2, hd2, hsv2⟩ := hq
  rw [hbad] at hax hdx2
  simp only [Bool.false_eq_true, ↓reduceIte] at hax hdx2
  refine ⟨hpc2, by rw [rsp_back hsp1 hsp2], ?_, by rw [hdx2, hrdx], ?_, ?_, ?_, ?_, ?_, ?_,
    iv_eqd hpre hV1 hd2 (hcs2 .rbp rfl) hsv2.2.2⟩
  · rw [hax, hrdi, hrcx, hrdx, shl4]; rfl
  · rw [hcs2 .rbx rfl, hm1.regs .rbx _ hbx]; exact hR.rdx
  · rw [hcs2 .r12 rfl, kp_reg hm1 hkp (by simp)]; exact hR.r12
  · rw [hcs2 .r13 rfl, hm1.regs .r13 _ h13]; exact hm21
  · rw [hcs2 .r14 rfl, kp_reg hm1 hkp (by simp)]; exact hR.r14
  · rw [hcs2 .r15 rfl, kp_reg hm1 hkp (by simp)]; exact hR.r15
  · rw [hd2, hw 272 (by decide), s272]; exact hR.rax

end

end

end X86.Pilot.NC28Steps4
