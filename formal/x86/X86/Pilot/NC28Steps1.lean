module

public import X86.Pilot.NC28Kit

/-!
# `Dense::table`'s pool task (`New_call_28`): the prologue

From the entry through the pushes and the frame's alignment (`wE`) and the closure's words (`wP`) to the first
block's head, or the return for an empty range.
-/

namespace X86.Pilot.NC28Steps1

open X86.Sym X86.Code.F.New_call_28 X86.Pilot.NC28Walks X86.Pilot.NC28Model X86.Pilot.NC28Kit
open X86.Pilot.EndRun (mapped_sub)

@[expose] public section

section
variable [Host]

/-- **The prologue**: the first block's head, or the return. -/
theorem entry {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (step1 Host.exe) (fun st => H22 k m (sOf m) st ∨ Ret m st) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  obtain ⟨hsa, hg, ht⟩ := geo hpre.kLo
  obtain ⟨hmS, hnS⟩ := mapSA hpre (Kept.refl m.dmem)
  unfold NoWrap at hnS
  let E0 := Env.ofMachine m [(SA m, 56)] (fun _ => 0) 0
  have hwf0 : E0.WF := Env.wf_of ⟨⟨hmS, hnS⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match E0 SE m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 48).trans (sa48 m)).symm, trivial⟩ trivial trivial trivial
  ok_split wE_ok with hsp1 hbp1 hkp1 hsv1 hww1 hrg1
  refine walk_then hp wE hwf0 (by walk_ret) rfl hm0 ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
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
  refine walk_then hp wP hwfP (by walk_ret) hpc1 hmP ⟨fun st2 ⟨hm2, hc2, hpc2⟩ => .done _ (.inr ?_),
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
