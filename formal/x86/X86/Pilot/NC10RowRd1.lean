module

public import X86.Pilot.NC10RowRd

/-!
# `New_call_10`'s row: a read's entry and page lookup (`w335`, `w348`)
-/

namespace X86.Pilot.NC10RowRd1

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_10 X86.Pilot.NC10Model X86.Pilot.NC10StageModel
open X86.Pilot.NC10Entry X86.Pilot.NC10StageKit X86.Pilot.NC10StageCols X86.Pilot.NC10RowModel X86.Pilot.NC10RowCuts
open X86.Pilot.NC10RowKit X86.Pilot.NC10RowPre X86.Pilot.NC10RowCall X86.Pilot.NC10RowTab X86.Pilot.NC10Stage2Kit
open X86.Pilot.NC10RowTrace X86.Pilot.NC10RowCnt X86.Pilot.NC10RowDWalks X86.Pilot.NC10RowDKit X86.Pilot.NC10RowDisp
open X86.Pilot.NC10RowRd

@[expose] public section

variable [AllocModel] [XHost]

/-- The entry's environment: the frame, the entry, `mem`. -/
abbrev E335 (d m : MachineData) (e : Nat) : Env :=
  Env.ofMachine d [(G m, 392), (anA (rdN (tabOf m)) + BitVec.ofNat 64 (24 * e), 17), (fw m 8, 24)] (fun _ => 0) 0

/-- The page's environment: the frame, `mem`, the page. -/
abbrev E348 (d m : MachineData) (q : Nat) : Env :=
  Env.ofMachine d [(G m, 392), (fw m 8, 24), (pageE m q, 24)] (fun _ => 0) 0

section
variable {m : MachineData} (hpre : Pre m) (hb : BPc m) (hr : BPr m) (hbt : BPt m) {k t j : Nat} {c p : BitVec 64}
  {i e : Nat} {st : MachineState} (h : At335 k rcv m t j c p i e st)
include hpre hb hr hbt h

omit hb in
theorem wf335 : (E335 st.data m e).WF := by
  have hk := h.cf.kept
  have he := h.elt
  obtain ⟨rR, -, rA⟩ := rd_obj hr hbt h.tab
  obtain ⟨-, -, -, -, -, elen, -, -⟩ := rd_ent h.tab.1 h.tab.2 e he
  have rE := rR.sub (o := 24 * e) (w := 17) (by omega) (by decide)
  have eE := part_nat rR.nw (o := 24 * e) (by omega)
  have rM := hr.memR
  have a01 := g_apart hpre rE.win
  have a02 := g_apart hpre rM.win
  unfold Apart at rA
  have p12 : Apart (anA (rdN (tabOf m)) + BitVec.ofNat 64 (24 * e)) 17 (fw m 8) 24 :=
    ap_num eE rfl (by omega_only [rA, he])
  refine Env.wf_of ?_ ?_
  · simp only [Env.ofMachine_regions, Env.ofMachine_mem0, AllOf]
    exact ⟨⟨(frame_ok hpre).1.of_kept hk, (frame_ok hpre).2⟩, ⟨rE.map.of_kept hk, rE.nw⟩,
      ⟨rM.map.of_kept hk, rM.nw⟩, trivial⟩
  simp only [Env.ofMachine_regions, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
  exact ⟨⟨a01, a02⟩, p12⟩

omit hb in
/-- The entry's words, `mem`'s, the operand's offset. -/
theorem ld335 : (E335 st.data m e).load 1 0 8 = BitVec.ofNat 64 (ent (tabOf m) e).1 ∧
    (E335 st.data m e).load 1 8 8 = BitVec.ofNat 64 (ent (tabOf m) e).2.1 ∧
    (E335 st.data m e).load 1 16 1 = BitVec.ofNat 64 (bothN (tabOf m) e) ∧
    (E335 st.data m e).load 2 16 8 = BitVec.ofNat 64 (pagesN m) ∧
    (E335 st.data m e).load 0 (276 + (BinOp.apply .mul .W64 (BitVec.ofNat 64 (ent (tabOf m) e).1)
      (BitVec.ofNat 64 4)).toNat) 4 = BitVec.ofNat 64 (offs m (rowOf t j i) (ent (tabOf m) e).1) := by
  have hk := h.cf.kept
  have he := h.elt
  have heo : t + 1 ≤ eOf m := h.fix.hi
  obtain ⟨rR, rB, -⟩ := rd_obj hr hbt h.tab
  obtain ⟨o3, eo, ec, eb, e24, elen, l3, l2⟩ := rd_ent h.tab.1 h.tab.2 e he
  have rE := rR.sub (o := 24 * e) (w := 17) (by omega) (by decide)
  have rM := hr.memR
  have fm : Mapped st.data.dmem (G m) 392 := (frame_ok hpre).1.of_kept hk
  have lt8 : ∀ o', o' + 8 ≤ 17 → (E335 st.data m e).load 1 o' 8 =
      BitVec.ofNat 64 (nb (rdB (tabOf m)) (24 * e + o') 8) := fun o' ho => by
    rw [load_eq (r := 1) rfl (rE.map.of_kept hk) (by omega), ← add_ofNat_add,
      rR.word hpre heo h.fix.frame (by omega)]
    exact wordN_bytes rB (by omega)
  refine ⟨by rw [lt8 0 (by decide), Nat.add_zero, eo], by rw [lt8 8 (by decide), ec], ?_, ?_, ?_⟩
  · rw [load_eqN (r := 1) rfl (rE.map.of_kept hk) (by decide), ← add_ofNat_add,
      rR.wordN hpre heo h.fix.frame (by omega), wordN_bytes rB (by omega)]
    exact congrArg (BitVec.ofNat 64) eb
  · rw [load_eq (r := 2) rfl (rM.map.of_kept hk) (by decide), rM.word hpre heo h.fix.frame (by decide)]
    exact wN _ _ _
  · rw [mulN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_only [o3]),
      load_eqN (r := 0) rfl fm (by omega_only [o3]), show (ent (tabOf m) e).1 * 4 = 4 * (ent (tabOf m) e).1 by omega]
    exact h.ofs _ o3

omit hpre hb hr hbt in
/-- The cell's number, as the walk computes it. -/
theorem cell335 : BinOp.apply .add .W32 (st.data.regs.get64 .rax)
    (BitVec.ofNat 64 (offs m (rowOf t j i) (ent (tabOf m) e).1)) = BitVec.ofNat 64 (cellE m (rowOf t j i) e) := by
  rw [show st.data.regs.get64 .rax = BitVec.ofNat 64 (fpOf m (rowOf t j i)) from h.rax, add32]
  rfl

/-- **One read's entry** (335): its cell's page, or the zero cell past the pages. -/
theorem s335 (hp : Placed code k) :
    Eventually (stepX) (fun st' => At348 k rcv m t j c p i e st' ∨ At357 k rcv m t j c p i e st') st := by
  have hF := h.fix
  have hRn := h.lt
  have htab := h.tab
  have he := h.elt
  obtain ⟨g1, g2, g3⟩ := geoN hpre
  obtain ⟨o3, -, -, -, -, -, -, -⟩ := rd_ent htab.1 htab.2 e he
  have hwf := wf335 hpre hr hbt h
  obtain ⟨l10, l18, l116, l216, lx⟩ := ld335 hpre hr hbt h
  have ca := cell335 h
  have hx32 : cellE m (rowOf t j i) e < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have cs := shr16 hx32
  have hrdi : st.data.regs.get64 .rdi = anA (rdN (tabOf m)) + BitVec.ofNat 64 (24 * e) := by
    rw [show st.data.regs.get64 .rdi = _ from h.rdi, rdL_eq]
  have hrsi : st.data.regs.get64 .rsi = fw m 8 := h.rsi
  have hm : Match (E335 st.data m e) S335 st.data := by
    match_with using [S335] [hF.rsp] [g2]
    all_goals first
      | (show ((E335 st.data m e).load 1 0 8).toNat < 3
         rw [l10, BitVec.toNat_ofNat]
         omega_only [o3])
      | skip
  have q1 : (SBool.cmp .ult .W64 (.load 1 0 8) (.lit 3)).eval (E335 st.data m e) = true := by
    simp only [SBool.eval, Sym.eval, l10]
    simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by simp only [Width.bits]; omega_only [o3]), Nat.mod_eq_of_lt (by decide)]
    simp only [decide_eq_true_eq]
    exact o3
  have q2 : (SBool.cmp .ult .W64 (.bin .shr .W32 cellS (.lit 16)) (.load 2 16 8)).eval (E335 st.data m e) =
      decide (cellE m (rowOf t j i) e / 65536 < pagesN m) := by
    simp only [SBool.eval, Sym.eval, l10, lx, l216, Env.ofMachine_regs, ca, cs]
    have := BitVec.isLt (word m.dmem (fw m 8 + BitVec.ofNat 64 16))
    simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by simp only [Width.bits]; omega_only [hx32]),
      Nat.mod_eq_of_lt (by unfold pagesN; simp only [Width.bits]; omega_only [this])]
  have n1 : (SBool.not (SBool.cmp .ult .W64 (.load 1 0 8) (.lit 3))).eval (E335 st.data m e) = false := by
    show (!(SBool.cmp .ult .W64 (.load 1 0 8) (.lit 3)).eval (E335 st.data m e)) = false
    rw [q1]; rfl
  have n2 : (SBool.not (SBool.cmp .ult .W64 (.bin .shr .W32 cellS (.lit 16)) (.load 2 16 8))).eval
      (E335 st.data m e) = !decide (cellE m (rowOf t j i) e / 65536 < pagesN m) := by
    show (!(SBool.cmp .ult .W64 (.bin .shr .W32 cellS (.lit 16)) (.load 2 16 8)).eval (E335 st.data m e)) = _
    rw [q2]
  have hrax : st.data.regs.get64 .rax = BitVec.ofNat 64 (fpOf m (rowOf t j i)) := h.rax
  have ca' : BinOp.apply .add .W32 (BitVec.ofNat 64 (fpOf m (rowOf t j i)))
      (BitVec.ofNat 64 (offs m (rowOf t j i) (ent (tabOf m) e).1)) = BitVec.ofNat 64 (cellE m (rowOf t j i) e) :=
    add32 _ _
  have nP : pagesN m < 2 ^ 64 := BitVec.isLt _
  have nQ : cellE m (rowOf t j i) e / 65536 < 2 ^ 64 := by omega_only [hx32]
  ok_split w335_ok with a0 a1 a2 a3 a4 a5 a6 a7 a8
  walk_open hp w335 hwf h.pc hm [l10, lx, hrax, ca', cs, l216] [o3, hx32, nP, nQ] as st1 hm1 hc1 hpc1
  all_goals
    have hdm : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf a7
    have hF1 : Fix rcv m t j c p i st1 := hF.slots hpre hb (k0 := 0) (n := 0) (by omega) (fun _ _ => by rw [hdm])
      (fun q hq => by rw [hdm]; exact hq) (by reg_fast [] [])
    have hB : RdB k rcv m t j c p i e st1 := ⟨hF1, hRn, htab, he, (kreg hm1 a0 (by simp)).trans h.rdi,
      (kreg hm1 a0 (by simp)).trans h.rdx, (kreg hm1 a0 (by simp)).trans h.rsi, (kreg hm1 a0 (by simp)).trans h.rax,
      (kreg hm1 a0 (by simp)).trans h.rcx, (kreg hm1 a0 (by simp)).trans h.rbx, (kreg hm1 a0 (by simp)).trans h.rbp,
      (kreg hm1 a0 (by simp)).trans h.r12, (kreg hm1 a0 (by simp)).trans h.r13, (kreg hm1 a0 (by simp)).trans h.r14,
      CallFrame.walk1 h.cf hm1 hwf (lim := []) (by simp only [writesWithin, a7, List.all_nil]) (r := 0) rfl rfl rfl,
      fun q hq => by rw [hdm]; exact h.ofs q hq, fun k' hkw hk' => by rw [hdm]; exact h.vals k' hkw hk',
      (reg_of hm1 a1).trans l18, ⟨st.data.regs.get64 .r9, (reg_of hm1 a2).trans (by
        show BinOp.apply .merge .W8 (st.data.regs.get64 .r9)
          (UnOp.apply .trunc .W8 ((E335 st.data m e).load 1 16 1)) = _
        rw [l116])⟩⟩
  · -- past the pages: the zero cell
    have hq : ¬cellE m (rowOf t j i) e / 65536 < pagesN m := by
      leaf_only hc1 [l10, lx, hrax, ca', cs, l216] [o3, hx32, nP, nQ]
    refine .done _ (.inr ⟨hpc1, hB, ?_⟩)
    show st1.data.regs.get64 .r15 = _
    rw [reg_of hm1 a5]
    show UnOp.apply .trunc .W32 (anA "33") = _
    rw [trunc32 (hr.lab "33" (by simp))]
    unfold cellP
    simp only [hq, ↓reduceIte]
  · -- the page
    have hq : cellE m (rowOf t j i) e / 65536 < pagesN m := by
      leaf_only hc1 [l10, lx, hrax, ca', cs, l216] [o3, hx32, nP, nQ]
    refine .done _ (.inl ⟨hpc1, hB, ?_, ?_, hq⟩)
    · show st1.data.regs.get64 .r10 = _
      rw [reg_of hm1 a3]
      show BinOp.apply .add .W32 (st.data.regs.get64 .rax) ((E335 st.data m e).load 0 (276 +
        (BinOp.apply .mul .W64 ((E335 st.data m e).load 1 0 8) (BitVec.ofNat 64 4)).toNat) 4) = _
      rw [l10, lx, ca]
    · show st1.data.regs.get64 .r11 = _
      rw [reg_of hm1 a4]
      show BinOp.apply .shr .W32 (BinOp.apply .add .W32 (st.data.regs.get64 .rax) ((E335 st.data m e).load 0 (276 +
        (BinOp.apply .mul .W64 ((E335 st.data m e).load 1 0 8) (BitVec.ofNat 64 4)).toNat) 4)) (BitVec.ofNat 64 16) = _
      rw [l10, lx, ca, cs]

end

section
variable {m : MachineData} (hpre : Pre m) (hb : BPc m) (hr : BPr m) {k t j : Nat} {c p : BitVec 64}
  {i e : Nat} {st : MachineState} (h : At348 k rcv m t j c p i e st)
include hpre hb hr h

/-- **A read's page** (348) to its cell. -/
theorem s348 (hp : Placed code k) : Eventually (stepX) (At357 k rcv m t j c p i e) st := by
  have hB := h.b
  have hF := hB.fix
  obtain ⟨g1, g2, g3⟩ := geoN hpre
  have heo : t + 1 ≤ eOf m := hF.hi
  have hk := hB.cf.kept
  have hpg := h.pg
  have hx32 : cellE m (rowOf t j i) e < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hin := cell_in hr hB.lt hB.tab hB.elt hpg
  have rG := hr.pages.sub (o := 24 * (cellE m (rowOf t j i) e / 65536)) (w := 24) (by omega) (by decide)
  have eG := part_nat hr.pages.nw (o := 24 * (cellE m (rowOf t j i) e / 65536)) (by omega)
  have rM := hr.memR
  have q1 := hr.apart 17 18 (by decide) (by simp [objs])
  simp only [objs, List.getElem_cons_succ, List.getElem_cons_zero, Apart] at q1
  have hwf : (E348 st.data m (cellE m (rowOf t j i) e / 65536)).WF := by
    have a01 := g_apart hpre rM.win
    have a02 := g_apart hpre rG.win
    have p12 : Apart (fw m 8) 24 (pageE m (cellE m (rowOf t j i) e / 65536)) 24 :=
      ap_num rfl eG (by omega_only [q1, hpg])
    refine Env.wf_of ?_ ?_
    · simp only [Env.ofMachine_regions, Env.ofMachine_mem0, AllOf]
      exact ⟨⟨(frame_ok hpre).1.of_kept hk, (frame_ok hpre).2⟩, ⟨rM.map.of_kept hk, rM.nw⟩,
        ⟨rG.map.of_kept hk, rG.nw⟩, trivial⟩
    simp only [Env.ofMachine_regions, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
    exact ⟨⟨a01, a02⟩, p12⟩
  have l18 : (E348 st.data m (cellE m (rowOf t j i) e / 65536)).load 1 8 8 = pagesP m := by
    rw [load_eq (r := 1) rfl (rM.map.of_kept hk) (by decide), rM.word hpre heo hF.frame (by decide)]
    rfl
  have l216 : (E348 st.data m (cellE m (rowOf t j i) e / 65536)).load 2 16 8 =
      BitVec.ofNat 64 (cellsN m (cellE m (rowOf t j i) e / 65536)) := by
    rw [load_eq (r := 2) rfl (rG.map.of_kept hk) (by decide), rG.word hpre heo hF.frame (by decide)]
    exact wN _ _ _
  have l28 : (E348 st.data m (cellE m (rowOf t j i) e / 65536)).load 2 8 8 =
      word m.dmem (pageE m (cellE m (rowOf t j i) e / 65536) + BitVec.ofNat 64 8) := by
    rw [load_eq (r := 2) rfl (rG.map.of_kept hk) (by decide), rG.word hpre heo hF.frame (by decide)]
    rfl
  have hr10 : st.data.regs.get64 .r10 = BitVec.ofNat 64 (cellE m (rowOf t j i) e) := h.r10
  have hr11 : st.data.regs.get64 .r11 = BitVec.ofNat 64 (cellE m (rowOf t j i) e / 65536) := h.r11
  have hrsi : st.data.regs.get64 .rsi = fw m 8 := hB.rsi
  have hm : Match (E348 st.data m (cellE m (rowOf t j i) e / 65536)) S348 st.data := by
    match_with using [S348] [hF.rsp] [g2]
    show BinOp.apply .add .W64 ((E348 st.data m (cellE m (rowOf t j i) e / 65536)).load 1 8 8)
      (BinOp.apply .shl .W32 (BinOp.apply .add .W64 (st.data.regs.get64 .r11) (BinOp.apply .mul .W64
        (st.data.regs.get64 .r11) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 3)) = _ + BitVec.ofInt 64 0
    rw [l18, hr11, pg_eval (by omega_only [hx32]), BitVec.ofInt_ofNat, BitVec.add_zero, Env.base_eq (r := 2) rfl]
    rfl
  have z16 := zext16 hx32
  have nC : cellsN m (cellE m (rowOf t j i) e / 65536) < 2 ^ 64 := BitVec.isLt _
  have nX : cellE m (rowOf t j i) e % 65536 < 2 ^ 64 := by omega_only [hx32]
  ok_split w348_ok with a0 a1 a2 a3 a4
  walk_open hp w348 hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    have hc' := hc1
    simp -failIfUnchanged only [CondsOk, AllOf, SBool.eval, Sym.eval, and_true] at hc'
    simp +zetaDelta -failIfUnchanged only [Env.ofMachine_regs, hr10, z16, l216] at hc'
    simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt nX, Nat.mod_eq_of_lt nC,
      Bool.not_eq_true', decide_eq_false_iff_not] at hc'
    exact hc' hin
  refine .done _ ⟨hpc1, hB.keep hpre hb hm1 hwf a0 a3 (by reg_fast [] []), ?_⟩
  show st1.data.regs.get64 .r15 = _
  rw [reg_of hm1 a1]
  show BinOp.apply .add .W64 ((E348 st.data m (cellE m (rowOf t j i) e / 65536)).load 2 8 8)
    (BinOp.apply .shl .W32 (BinOp.apply .add .W64 (UnOp.apply (.zext .W16) .W32 (st.data.regs.get64 .r10))
      (BinOp.apply .mul .W64 (UnOp.apply (.zext .W16) .W32 (st.data.regs.get64 .r10)) (BitVec.ofNat 64 2)))
      (BitVec.ofNat 64 3)) = _
  rw [l28, hr10, z16, pg_eval (Nat.mod_lt _ (by decide))]
  unfold cellP cellA
  simp only [hpg, ↓reduceIte]
  simp only [BinOp.apply, low_W64, ext_W64]

end

end

end X86.Pilot.NC10RowRd1
