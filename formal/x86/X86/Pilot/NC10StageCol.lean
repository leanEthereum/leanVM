module

public import X86.Pilot.NC10StageCols

/-!
# `New_call_10`'s stage: a column's head through the division to its rows loop (`w414`, `DIV`, `w428`)

The division is `staged`'s length by the width (`chunks(width)`'s count, 64): its count is the stage's rows.
-/

namespace X86.Pilot.NC10StageCol

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_10 X86.Pilot.NC10Model X86.Pilot.NC10StageModel
open X86.Pilot.NC10Entry X86.Pilot.NC10StageKit X86.Pilot.NC10StageWalks X86.Pilot.NC10StageCols

@[expose] public section

variable [AllocModel] [Host]

/-- The column walk's environment: the frame, column `q`'s chunk entry, the width. -/
abbrev EC (d m : MachineData) (t q : Nat) : Env :=
  Env.ofMachine d [(G m, 392), (chP m t + BitVec.ofNat 64 (16 * q), 16), (widthP m, 8)] (fun _ => 0) 0

/-- The rows `w428` copies: the stage's rows, capped by the chunk count. -/
def ax428 : Sym := .ite (.cmp .ult .W64 (.load 0 56 8) qS) (.load 0 56 8) qS

/-- **A column's head** (414) to its rows loop's first turn. -/
theorem s414 {k : Nat} (hp : Placed code k) {cv : Cv} {m : MachineData} (hpre : Pre m) (hb : BPc m) {t j : Nat}
    {c p : BitVec 64} {q : Nat} {st : MachineState} (h : At414 k cv m t j c p q st) :
    Eventually (step1 Host.exe) (At440 k cv m t j c p q 0) st := by
  have hB := h.base
  have ht : InT m t := ⟨hB.lo, hB.hi⟩
  obtain ⟨g1, g2, g3⟩ := geoN hpre
  obtain ⟨sl1, sl2, sl3⟩ := sl_le hB.jlt
  have hw0 := hb.wPos
  have wb := hpre.wBig
  have hcl := hpre.colLen t ht q h.qlt
  have hnq := h.qlt
  have hk := h.cf.kept
  have fm : Mapped st.data.dmem (G m) 392 := (frame_ok hpre).1.of_kept hk
  have fn := (frame_ok hpre).2
  have cN := hpre.chNw t ht
  unfold NoWrap at cN
  have e16 : (chP m t + BitVec.ofNat 64 (16 * q)).toNat = (chP m t).toNat + 16 * q :=
    toNat_add_ofNat _ _ (by omega_only [cN, hnq])
  have cM : Mapped st.data.dmem (chP m t + BitVec.ofNat 64 (16 * q)) 16 :=
    mapped_sub ((hpre.chMap t ht).of_kept hk) (hpre.chNw t ht) (by omega_only [e16]) (by omega_only [e16, hnq])
  have cN' : NoWrap (chP m t + BitVec.ofNat 64 (16 * q)) 16 := by unfold NoWrap; omega_only [e16, cN, hnq]
  have wN := hpre.wNw
  unfold NoWrap at wN
  have aGC := g_apart hpre (hpre.fCh t ht)
  have aGW := g_apart hpre hpre.fW
  have aCW := hb.chW t ht
  unfold Apart at aCW
  have hwf : (EC st.data m t q).WF := by
    env_with [⟨fm, fn⟩, ⟨cM, cN'⟩, ⟨hpre.wMap.of_kept hk, hpre.wNw⟩] [g2, e16, cN, hnq, wN, aGC, aGW, aCW]
  have hm : Match (EC st.data m t q) S414 st.data := by
    match_with using [S414] [hB.rsp, h.r8, h.r13] [g2]
  have hw := h.cf.words
  have hL : ∀ o, o + 8 ≤ 392 → (EC st.data m t q).load 0 o 8 = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq rfl fm ho
  have hC : ∀ o, o + 8 ≤ 16 → (EC st.data m t q).load 1 o 8 =
      word m.dmem (chP m t + BitVec.ofNat 64 (16 * q + o)) := fun o ho => by
    rw [load_eq (r := 1) rfl cM ho, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact ch_keep hpre hB.frame (by have := hB.hi; omega) ht (by omega_only [ho, hnq])
  have l16 : (EC st.data m t q).load 0 16 8 = BitVec.ofNat 64 (64 * widthOf m) := by
    rw [hL 16 (by decide)]
    exact hw (16, BitVec.ofNat 64 (64 * widthOf m)) (by simp [wsJ])
  have lw : (EC st.data m t q).load 2 0 8 = BitVec.ofNat 64 (widthOf m) := by
    rw [load_eq (r := 2) rfl (hpre.wMap.of_kept hk) (by decide), BitVec.add_zero,
      w_keep hpre hB.frame (by have := hB.hi; omega)]
    exact (BitVec.ofNat_toNat _ _).trans (BitVec.setWidth_eq _) |>.symm
  have lc8 : (EC st.data m t q).load 1 8 8 = BitVec.ofNat 64 (colN m t q) := by
    rw [hC 8 (by decide)]
    exact (BitVec.ofNat_toNat _ _).trans (BitVec.setWidth_eq _) |>.symm
  have hrax : st.data.regs.get64 .rax = BitVec.ofNat 64 (64 * j) := h.rax
  have hrcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 (64 * j + sl m t j) := h.rcx
  have cB : colN m t q < 2 ^ 64 := BitVec.isLt _
  have cL := hb.chLt t ht
  have hr8 : st.data.regs.get64 .r8 = chP m t + BitVec.ofNat 64 (16 * q) := h.r8
  ok_split w414_ok with a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
    d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 e0 e1 e2 e3 e4 e5 e6
  walk_open hp w414 hwf h.pc hm [hrax, hrcx, hr8, l16, lw, lc8]
    [sl1, sl2, hcl, hw0, wb, cB, e16, cL, hnq] as st1 hm1 hc1 hpc1
  obtain ⟨d1, pc1⟩ := st1
  simp only [Stop.Ok] at hpc1
  subst hpc1
  have hdp : (divD .W64 .r9 :: b75.drop 4).IsInfixAt Host.prog (k + 427) :=
    List.IsInfixAt.trans (List.IsInfixAt.trans (show (divD .W64 .r9 :: b75.drop 4).IsInfixAt b75 3 from ⟨[], rfl⟩)
      b75_in_code (List.cons_ne_nil _ _)) hp.1 (List.cons_ne_nil _ _)
  have hdv := w414_div
  simp only [Bool.and_eq_true] at hdv
  obtain ⟨S', hS'⟩ := Option.isSome_iff_exists.mp hdv.1
  have hdv2 := hdv.2
  rw [hS'] at hdv2
  simp only [Option.all_some, Bool.and_eq_true, beq_iff_eq] at hdv2
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨sc, sww⟩, -⟩, ssp⟩, sax⟩, sdx⟩, skp⟩, s9⟩, s10⟩ := hdv2
  refine Eventually.bind (div_ok rfl hdp hwf hm1 hS' ?_ ?_) fun st2 ⟨hm2, hpc2⟩ => ?_
  · rw [get_low, reg_of hm1 e1]
    rfl
  · rw [get_low, reg_of hm1 e3]
    show ((EC st.data m t q).load 2 0 8).toNat ≠ 0
    rw [lw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_only [wb])]
    omega_only [hw0]
  have hf2 : SameOutside st.data.dmem st2.data.dmem (InRange (G m) 384) :=
    (hm2.sameOutside_within hwf sww).mono fun _ ⟨_, hq, _⟩ => absurd hq List.not_mem_nil
  have hcf2 := CallFrame.walk h.cf hm2 hwf sww (r := 0) rfl rfl fun q hq => absurd hq List.not_mem_nil
  have fm2 : Mapped st2.data.dmem (G m) 392 := (frame_ok hpre).1.of_kept hcf2.kept
  have hwf2 : (EG st2.data m).WF := by env_with [⟨fm2, fn⟩] [g2]
  have hsp2 : rspOf st2.data = G m + BitVec.ofNat 64 8 := by reg_fast [] []
  have hm2' : Match (EG st2.data m) S428 st2.data := by match_with using [S428] [hsp2] [g2]
  have hw2 := hcf2.words
  have hL2 : ∀ o, o + 8 ≤ 392 → (EG st2.data m).load 0 o 8 = word st2.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq rfl fm2 ho
  have l56 : (EG st2.data m).load 0 56 8 = BitVec.ofNat 64 (sl m t j) := by
    rw [hL2 56 (by decide)]
    exact hw2 (56, BitVec.ofNat 64 (sl m t j)) (by simp [wsC])
  have r2ax : st2.data.regs.get64 .rax = BitVec.ofNat 64 64 := by
    rw [reg_of hm2 sax]
    show BinOp.apply .udiv .W64 ((EC st.data m t q).load 0 16 8) ((EC st.data m t q).load 2 0 8) = _
    rw [l16, lw, udivN (by omega_only [wb]), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show widthOf m < 2 ^ 64 by omega_only [wb]), Nat.mul_div_cancel _ hw0]
  have r2dx : st2.data.regs.get64 .rdx = BitVec.ofNat 64 0 := by
    rw [reg_of hm2 sdx]
    show BinOp.apply .umod .W64 ((EC st.data m t q).load 0 16 8) ((EC st.data m t q).load 2 0 8) = _
    rw [l16, lw]
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_umod, BitVec.toNat_ofNat, Nat.reducePow]
    rw [Nat.mod_eq_of_lt (show 64 * widthOf m < 18446744073709551616 by omega_only [wb]),
      Nat.mod_eq_of_lt (show widthOf m < 18446744073709551616 by omega_only [wb]), Nat.mul_mod_left]
  have hqS : qS.eval (EG st2.data m) = BitVec.ofNat 64 64 := by
    simp only [qS, Sym.eval, SBool.eval, Env.ofMachine_regs, r2ax, r2dx]
    decide
  have hA : ax428.eval (EG st2.data m) = BitVec.ofNat 64 (sl m t j) := by
    show (if CmpOp.apply .ult .W64 ((EG st2.data m).load 0 56 8) (qS.eval (EG st2.data m)) = true then
      (EG st2.data m).load 0 56 8 else qS.eval (EG st2.data m)) = _
    rw [hqS, l56]
    rcases Nat.lt_or_ge (sl m t j) 64 with hs | hs
    · have hc : CmpOp.apply .ult .W64 (BitVec.ofNat 64 (sl m t j)) (BitVec.ofNat 64 64) = true := by
        show (BitVec.ofNat 64 (sl m t j)).ult (BitVec.ofNat 64 64) = true
        simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]
        omega_only [hs]
      simp only [hc, ↓reduceIte]
    · rw [show sl m t j = 64 by omega_only [hs, sl3], ite_self]
  have hA0 : (SBool.cmp .eq .W64 (.bin .and .W64 ax428 ax428) (.lit 0)).eval (EG st2.data m) = false := by
    show (low .W64 (BinOp.apply .and .W64 (ax428.eval _) (ax428.eval _)) == low .W64 (BitVec.ofNat 64 0)) = false
    rw [hA]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_eq_false_iff_ne, ne_eq]
    intro he
    have he' := congrArg BitVec.toNat he
    simp only [BitVec.toNat_ofNat] at he'
    omega
  ok_split w428_ok with f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 g0 g1' g2' g3' g4 g5 g6 g7 g8 g9 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
    i0
  walk_open hp w428 hwf2 hpc2 hm2' [r2ax, r2dx, l56] [sl2, sl3] as st3 hm3 hc3 hpc3
  · exact absurd (show (SBool.cmp .eq .W64 (.bin .and .W64 ax428 ax428) (.lit 0)).eval (EG st2.data m) = true
      from hc3.2.1) (by rw [hA0]; decide)
  iterate 2
    · exact absurd (show (SBool.cmp .eq .W64 (.bin .and .W64 ax428 ax428) (.lit 0)).eval (EG st2.data m) = true
        from hc3.2.2.1) (by rw [hA0]; decide)
  have ww := w428_ww
  simp only [Bool.and_eq_true] at ww
  have hf : SameOutside st.data.dmem st3.data.dmem (InRange (G m) 384) :=
    (hf2.trans ((hm3.sameOutside_within hwf2 ww.1).mono fun _ ⟨_, hq, _⟩ => absurd hq List.not_mem_nil)).mono
      fun _ h => h.elim id id
  have hcf3 := CallFrame.walk hcf2 hm3 hwf2 ww.1 (r := 0) rfl rfl fun q hq => absurd hq List.not_mem_nil
  have hw3 := hcf3.words
  have k3 : ∀ r ∈ [Reg64.rcx, .rsi, .rdi, .rbp, .r8, .r9, .r12, .r13],
      st3.data.regs.get64 r = st2.data.regs.get64 r := fun r hr => kreg hm3 ww.2 hr
  have k2 : ∀ r ∈ [Reg64.rcx, .rsi, .rdi, .r8, .r11], st2.data.regs.get64 r = st.data.regs.get64 r :=
    fun r hr => kreg hm2 skp hr
  have c2 : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = st.data.regs.get64 r :=
    fun r hr => hm2.calleeSaved sc r hr
  have r9 : st2.data.regs.get64 .r9 = BitVec.ofNat 64 (widthOf m) := (reg_of hm2 s9).trans lw
  refine .done _ ⟨hpc3, hB.step hpre hf ((hm2.kept hwf).trans (hm3.kept hwf2)) (by reg_fast [] [])
    ((k3 .rbp (by simp)).trans ((c2 .rbp rfl).trans hB.rbp)), hnq, sl2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, hcf3, Staged.keep hb ht hB.stg sl3 (fun _ h => g_some hpre h) hf h.stgd,
    cols_G hpre hf ht sl1 (Nat.le_of_lt hnq) h.cols, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  · show st3.data.regs.get64 .rax = _
    rw [reg_of hm3 (beq_iff_eq.mp w428_rax)]
    exact hA
  · exact (k3 .rcx (by simp)).trans ((k2 .rcx (by simp)).trans h.rcx)
  · show st3.data.regs.get64 .rbx = _
    rw [reg_of hm3 h3, Nat.mul_zero, Nat.zero_add]
    exact (k2 .rsi (by simp)).trans h.rsi
  · show st3.data.regs.get64 .rdx = _
    rw [reg_of hm3 h4]
    show BinOp.apply .mul .W64 (st2.data.regs.get64 .r9) (BitVec.ofNat 64 8) = _
    rw [r9, mulN, Nat.mul_comm]
  · exact (k3 .rsi (by simp)).trans ((k2 .rsi (by simp)).trans h.rsi)
  · exact (k3 .rdi (by simp)).trans ((k2 .rdi (by simp)).trans h.rdi)
  · exact (k3 .r8 (by simp)).trans ((k2 .r8 (by simp)).trans h.r8)
  · exact (k3 .r9 (by simp)).trans r9
  · show st3.data.regs.get64 .r10 = _
    rw [reg_of hm3 h6]
    show BinOp.apply .add .W64 ((EG st2.data m).load 0 112 8) (st2.data.regs.get64 .r10) = _
    rw [reg_of hm2 s10, hL2 112 (by decide), hw2 (112, BitVec.ofNat 64 (512 * j)) (by simp [wsJ])]
    show BitVec.ofNat 64 (512 * j) + (EC st.data m t q).load 1 0 8 = _
    rw [hC 0 (by decide), Nat.add_zero, BitVec.add_comm]
    rfl
  · show st3.data.regs.get64 .r11 = _
    rw [reg_of hm3 h7, Nat.mul_zero, Nat.sub_zero]
    show (EG st2.data m).load 0 16 8 = _
    rw [hL2 16 (by decide)]
    exact hw2 (16, BitVec.ofNat 64 (64 * widthOf m)) (by simp [wsJ])
  · exact (k3 .r12 (by simp)).trans ((c2 .r12 rfl).trans h.r12)
  · exact (k3 .r13 (by simp)).trans ((c2 .r13 rfl).trans h.r13)
  · show st3.data.regs.get64 .r14 = _
    rw [reg_of hm3 h8]
    rfl

end

end X86.Pilot.NC10StageCol
