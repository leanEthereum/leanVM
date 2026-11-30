module

public import X86.Cfg.SpecWNC10RowA

/-!
# `FillCtx::fill`'s pool task, every step's writes confined: the dispatch, the reads, `JUMP`

The pilot's `s217`, `s335`, `s348`, `s357`, `s380`, `jcall` (`F64::inv`'s window: its red zone in the frame) over
`wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC10RowDisp

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_10 X86.Pilot.NC10Model X86.Pilot.NC10StageModel
open X86.Pilot.NC10Entry X86.Pilot.NC10StageKit X86.Pilot.NC10StageCols X86.Pilot.NC10RowModel X86.Pilot.NC10RowCuts
open X86.Pilot.NC10RowKit X86.Pilot.NC10RowPre X86.Pilot.NC10RowCall X86.Pilot.NC10RowTab X86.Pilot.NC10Stage2Kit
open X86.Pilot.NC10RowTrace X86.Pilot.NC10RowCnt X86.Pilot.NC10RowDWalks X86.Pilot.NC10RowDKit

section
variable [AllocModel] [XHost]
variable {m : MachineData} (hpre : Pre m) (hb : BPc m) (hr : BPr m) {k t j : Nat} {c p : BitVec 64} {i : Nat}
  {st : MachineState} (h : At217 k rcv m t j c p i st)
include hpre hb hr h

/-- **The dispatch** (217): `SET` to the row's tail, the reads tables to read 0, `KECCAK` to 232. -/
theorem s217W (hp : Placed code k) : Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => (tabOf m = 2 ∧
    At393 k rcv m t j c p i st') ∨ At335 k rcv m t j c p i 0 st' ∨ At232 k rcv m t j c p i st') st := by
  have hF := h.fix
  have hRn := h.lt
  have ht : InT m t := ⟨hF.lo, hF.hi⟩
  have htab := hr.tab
  have hpc := hr.pcLt _ hRn
  have nL : plen m < 2 ^ 64 := BitVec.isLt _
  have nP : pcOf m (rowOf t j i) < 2 ^ 64 := by omega
  have hwf := wf217 hpre hr h
  have hm := m217 hpre hr h
  obtain ⟨f224, f32, f40, -⟩ := fr217 hpre h
  obtain ⟨l116, l18, l28, l30⟩ := ld217 hpre hr h
  have rO := roOp hr h
  have tg : opTag m (rowOf t j i) < 256 := byte_lt rO.map (by decide)
  have zt := zext8 _ tg
  have htg : tabOf m = 5 ∨ tabOf m = 2 ∨ (opTag m (rowOf t j i) ≤ 4 ∧ opTag m (rowOf t j i) ≠ 2) := by
    have := hr.tag _ hRn
    unfold TagOk at this
    split at this <;> omega
  have c5 : CmpOp.apply .eq .W32 (BitVec.ofNat 64 (tabOf m)) (BitVec.ofNat 64 5) = decide (tabOf m = 5) :=
    eq32 (by omega) (by decide)
  have c4 : CmpOp.apply .ult .W32 (BitVec.ofNat 64 (opTag m (rowOf t j i))) (BitVec.ofNat 64 4) =
      decide (opTag m (rowOf t j i) < 4) := ult32 (by omega) (by decide)
  have c4' : CmpOp.apply .eq .W32 (BitVec.ofNat 64 (opTag m (rowOf t j i))) (BitVec.ofNat 64 4) =
      decide (opTag m (rowOf t j i) = 4) := eq32 (by omega) (by decide)
  have c2 : CmpOp.apply .eq .W32 (BitVec.ofNat 64 (opTag m (rowOf t j i))) (BitVec.ofNat 64 2) =
      decide (opTag m (rowOf t j i) = 2) := eq32 (by omega) (by decide)
  have c3 : CmpOp.apply .eq .W32 (BitVec.ofNat 64 (tabOf m)) (BitVec.ofNat 64 3) = decide (tabOf m = 3) :=
    eq32 (by omega) (by decide)
  have hrdi : st.data.regs.get64 .rdi = BitVec.ofNat 64 (pcOf m (rowOf t j i)) := h.rdi
  have hrcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 (tabOf m) := h.rcx
  ok_split w217_ok with a0 a1 a2 a3 a4 a5 a6 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
    x11 x12 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 e0 e1 e2 e3 e4 e5 e6 e7 e8
  walk_openWX hp w217 hwf (allWithin_box w217 w217_w (r := 0) (lo := 0) (hi := 384) rfl (by decide) (covG hpre)) h.pc
      hm [l116, hrdi, hrcx, l30, zt, c5, c4, c4', c2, c3] [hpc, nL, nP, htg, htab]
    as st1 hm1 hc1 hpc1
  · -- SET
    have h2 : tabOf m = 2 := by leaf_only hc1 [l116, hrdi, hrcx, l30, zt, c5, c4, c4', c2, c3] [hpc, nL, nP, htab]
    have hdm : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf a5
    have hF1 : Fix rcv m t j c p i st1 := hF.slots hpre hb (k0 := 0) (n := 0) (by omega) (fun _ _ => by rw [hdm])
      (fun q hq => by rw [hdm]; exact hq) (by reg_fast [] [])
    have hs : SlotsW rcv m (rowOf t j i) (vP m p i) (fun _ => True) st1.data.dmem := fun k' hkw _ => by
      rw [hdm]
      refine h.vals k' hkw ?_
      rcases slot_all (tab := tabOf m) (by omega) k' (by rw [← hr.width]; exact hkw) with h1 | h1 | h1 | h1
      · exact .inl h1
      · exact .inr h1
      · exact absurd h2 h1.1
      · omega
    refine .done _ (.inl ⟨h2, hpc1, hF1, (reg_of hm1 a3).trans f40, (kreg hm1 a0 (by simp)).trans h.r13,
      (kreg hm1 a0 (by simp)).trans h.r14, (reg_of hm1 a1).trans f224, (reg_of hm1 a2).trans f32,
      cf_wsW (CallFrame.walk1 h.cf hm1 hwf (lim := []) (by simp only [writesWithin, a5, List.all_nil]) (r := 0) rfl rfl
        rfl), staged_next hb ht hF1.stgd hs⟩)
  · -- JUMP
    have h4 : tabOf m = 4 := by leaf_only hc1 [l116, hrdi, hrcx, l30, zt, c5, c4, c4', c2, c3] [hpc, nL, nP, htab]
    exact .done _ (.inr (.inl (to335 hpre hb hr h hm1 hpc1 (by omega) (n := "38") (by rw [rdL_eq, h4]; rfl)
      (by rw [h4]; decide) (hr.lab "38" (by simp)) b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12)))
  · -- XOR, MUL
    have h01 : tabOf m < 2 := by leaf_only hc1 [l116, hrdi, hrcx, l30, zt, c5, c4, c4', c2, c3] [hpc, nL, nP, htab]
    exact .done _ (.inr (.inl (to335 hpre hb hr h hm1 hpc1 (by omega) (n := "39")
      (by rw [rdL_eq]; unfold rdN; simp only [show tabOf m ≠ 3 by omega, show tabOf m ≠ 4 by omega, ↓reduceIte])
      (by unfold readsT; simp only [show tabOf m ≠ 3 by omega, show tabOf m ≠ 4 by omega, ↓reduceIte]; rfl)
      (hr.lab "39" (by simp)) x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12)))
  · -- DEREF
    have h3 : tabOf m = 3 := by leaf_only hc1 [l116, hrdi, hrcx, l30, zt, c5, c4, c4', c2, c3] [hpc, nL, nP, htab]
    exact .done _ (.inr (.inl (to335 hpre hb hr h hm1 hpc1 (by omega) (n := "37") (by rw [rdL_eq, h3]; rfl)
      (by rw [h3]; decide) (hr.lab "37" (by simp)) d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12)))
  · -- KECCAK
    have h5 : tabOf m = 5 := by leaf_only hc1 [l116, hrdi, hrcx, l30, zt, c5, c4, c4', c2, c3] [hpc, nL, nP, htab]
    have hdm : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf e7
    have hF1 : Fix rcv m t j c p i st1 := hF.slots hpre hb (k0 := 0) (n := 0) (by omega) (fun _ _ => by rw [hdm])
      (fun q hq => by rw [hdm]; exact hq) (by reg_fast [] [])
    refine .done _ (.inr (.inr ⟨hpc1, hF1, hRn, h5, ?_, (reg_of hm1 e4).trans l28,
      (kreg hm1 e0 (by simp)).trans h.rax, (reg_of hm1 e1).trans f224, (reg_of hm1 e2).trans f32,
      (reg_of hm1 e3).trans f40, (kreg hm1 e0 (by simp)).trans h.r13, (kreg hm1 e0 (by simp)).trans h.r14,
      CallFrame.walk1 h.cf hm1 hwf (lim := []) (by simp only [writesWithin, e7, List.all_nil]) (r := 0) rfl rfl rfl,
      fun k' hkw hk' => by rw [hdm]; exact h.vals k' hkw hk'⟩))
    show st1.data.regs.get64 .rdi = _
    rw [reg_of hm1 e5]
    show BinOp.apply .add .W64 ((E217 st.data m (rowOf t j i)).load 1 8 8) (BinOp.apply .shl .W64
      (BinOp.apply .add .W64 (st.data.regs.get64 .rdi) (BinOp.apply .mul .W64 (st.data.regs.get64 .rdi)
        (BitVec.ofNat 64 4))) (BitVec.ofNat 64 3)) = _
    rw [l18, hrdi, op_eval]
    rfl

end

end X86.Pilot.NC10RowDisp

namespace X86.Pilot.NC10RowRd1

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_10 X86.Pilot.NC10Model X86.Pilot.NC10StageModel
open X86.Pilot.NC10Entry X86.Pilot.NC10StageKit X86.Pilot.NC10StageCols X86.Pilot.NC10RowModel X86.Pilot.NC10RowCuts
open X86.Pilot.NC10RowKit X86.Pilot.NC10RowPre X86.Pilot.NC10RowCall X86.Pilot.NC10RowTab X86.Pilot.NC10Stage2Kit
open X86.Pilot.NC10RowTrace X86.Pilot.NC10RowCnt X86.Pilot.NC10RowDWalks X86.Pilot.NC10RowDKit X86.Pilot.NC10RowDisp
open X86.Pilot.NC10RowRd

section
variable [AllocModel] [XHost]
variable {m : MachineData} (hpre : Pre m) (hb : BPc m) (hr : BPr m) (hbt : BPt m) {k t j : Nat} {c p : BitVec 64}
  {i e : Nat} {st : MachineState} (h : At335 k rcv m t j c p i e st)
include hpre hb hr hbt h

/-- **One read's entry** (335): its cell's page, or the zero cell past the pages. -/
theorem s335W (hp : Placed code k) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => At348 k rcv m t j c p i e st' ∨ At357 k rcv m t j c p i e st') st
        := by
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
  walk_openWX hp w335 hwf (allWithin_box w335 w335_w (r := 0) (lo := 0) (hi := 384) rfl (by decide) (covG hpre)) h.pc
      hm [l10, lx, hrax, ca', cs, l216] [o3, hx32, nP, nQ] as st1 hm1 hc1 hpc1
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

end X86.Pilot.NC10RowRd1

namespace X86.Pilot.NC10RowRd1

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_10 X86.Pilot.NC10Model X86.Pilot.NC10StageModel
open X86.Pilot.NC10Entry X86.Pilot.NC10StageKit X86.Pilot.NC10StageCols X86.Pilot.NC10RowModel X86.Pilot.NC10RowCuts
open X86.Pilot.NC10RowKit X86.Pilot.NC10RowPre X86.Pilot.NC10RowCall X86.Pilot.NC10RowTab X86.Pilot.NC10Stage2Kit
open X86.Pilot.NC10RowTrace X86.Pilot.NC10RowCnt X86.Pilot.NC10RowDWalks X86.Pilot.NC10RowDKit X86.Pilot.NC10RowDisp
open X86.Pilot.NC10RowRd

section
variable [AllocModel] [XHost]
variable {m : MachineData} (hpre : Pre m) (hb : BPc m) (hr : BPr m) {k t j : Nat} {c p : BitVec 64}
  {i e : Nat} {st : MachineState} (h : At348 k rcv m t j c p i e st)
include hpre hb hr h

/-- **A read's page** (348) to its cell. -/
theorem s348W (hp : Placed code k) : Eventually (wstepX Alloc.Reg (Wt m)) (At357 k rcv m t j c p i e) st := by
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
  walk_openWX hp w348 hwf (allWithin_box w348 w348_w (r := 0) (lo := 0) (hi := 384) rfl (by decide) (covG hpre)) h.pc
      hm [] [] as st1 hm1 hc1 hpc1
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

end X86.Pilot.NC10RowRd1

namespace X86.Pilot.NC10RowRd3

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_10 X86.Pilot.NC10Model X86.Pilot.NC10StageModel
open X86.Pilot.NC10Entry X86.Pilot.NC10StageKit X86.Pilot.NC10StageCols X86.Pilot.NC10RowModel X86.Pilot.NC10RowCuts
open X86.Pilot.NC10RowKit X86.Pilot.NC10RowPre X86.Pilot.NC10RowCall X86.Pilot.NC10RowTab X86.Pilot.NC10Stage2Kit
open X86.Pilot.NC10RowTrace X86.Pilot.NC10RowCnt X86.Pilot.NC10RowDWalks X86.Pilot.NC10RowDKit X86.Pilot.NC10RowDisp
open X86.Pilot.NC10RowRd X86.Pilot.NC10RowRd2

section
variable [AllocModel] [XHost]
variable {m : MachineData} (hpre : Pre m) (hb : BPc m) (hr : BPr m) (hbt : BPt m) {k t j : Nat} {c p : BitVec 64}
  {i e : Nat} {st : MachineState} (h : At357 k rcv m t j c p i e st)
include hpre hb hr hbt h

/-- **One read's slots** (357), but `JUMP`'s last: to the next read or the row's tail. -/
theorem s357W (hp : Placed code k) (hj : ¬(tabOf m = 4 ∧ e = 2)) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => At335 k rcv m t j c p i (e + 1) st' ∨ At393 k rcv m t j c p i st')
        st := by
  have hB := h.b
  have hF := hB.fix
  have hRn := hB.lt
  have htab := hB.tab
  have he := hB.elt
  have ht : InT m t := ⟨hF.lo, hF.hi⟩
  obtain ⟨g1, g2, g3⟩ := geoN hpre
  obtain ⟨hcw, de, dle, -, -⟩ := geo357 hb hr h
  have hwf := wf357 hpre hb hr h
  have hm := m357 hpre h
  have hl3 := (rd_len (tabOf m)).2
  have hlen4 : tabOf m = 4 → (readsT (tabOf m)).length = 3 := fun h4 => by rw [h4]; rfl
  have hbN : bothN (tabOf m) e < 2 := by unfold bothN; split <;> omega
  obtain ⟨x9, h9⟩ := hB.r9
  have hr9 : st.data.regs.get64 .r9 = _ := h9
  have t8 := test8 x9 hbN
  have hrdi : st.data.regs.get64 .rdi = _ := hB.rdi
  have hrdx : st.data.regs.get64 .rdx = _ := hB.rdx
  have te := lab_eq (Labels.label (rdL (tabOf m))).toBitVec he hl3
  have hrcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 (tabOf m) := hB.rcx
  have t4 : CmpOp.apply .eq .W32 (BitVec.ofNat 64 (tabOf m)) (BitVec.ofNat 64 4) = decide (tabOf m = 4) :=
    eq32 (by omega) (by decide)
  have hr14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (widthOf m) := hB.r14
  have hr8 : st.data.regs.get64 .r8 = BitVec.ofNat 64 (ent (tabOf m) e).2.1 := hB.r8
  have wb := hpre.wBig
  have hA : (Labels.label (rdL (tabOf m))).toBitVec.toNat < 2 ^ 32 := by
    rw [rdL_eq]
    refine hr.lab _ ?_
    unfold rdN
    split
    · simp
    · split <;> simp
  ok_split w357_ok with a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 c0 c1 c2 c3 c4 c5 c6 d0 d1 d2 d3 d4 d5 d6
  walk_openWX hp w357 hwf (cov2 w357 w357_w (b1 := vP m p i + BitVec.ofNat 64 (8 * (ent (tabOf m) e).2.1)) rfl rfl
      (covG hpre)
      (covStg hF.stg (stg_c hF.stg hb.wPos) (by rw [de]; omega_only []) (by rw [de]; omega_only [dle]))) h.pc hm [hr9,
          t8, hrdi, hrdx, te, hrcx, t4, hr14, hr8]
    [hcw, wb, hj, hlen4, hbN, he, hA, hl3] as st1 hm1 hc1 hpc1
  · -- one limb, the next read
    have hbo : bothN (tabOf m) e = 0 ∧ e + 1 < (readsT (tabOf m)).length := by
      leaf_only hc1 [hr9, t8, hrdi, hrdx, te, hrcx, t4, hr14, hr8] [hcw, wb, hj, hlen4, hbN, he, hA, hl3]
    have hb0 : (ent (tabOf m) e).2.2 = false := by
      have := hbo.1; unfold bothN at this; split at this <;> simp_all
    obtain ⟨hF1, hcf, hofs, hs⟩ := post357 hpre hb hr h hbt hm1 (nW := 1) (by rw [hb0]; rfl) a4 a5 a3
      (fun h' => absurd h' (by rw [hb0]; decide)) (by reg_fast [] [])
    refine .done _ (.inl ⟨hpc1, hF1, hRn, htab, hbo.2, ?_, (kreg hm1 a0 (by simp)).trans hB.rdx,
      (kreg hm1 a0 (by simp)).trans hB.rsi, (kreg hm1 a0 (by simp)).trans hB.rax,
      (kreg hm1 a0 (by simp)).trans hB.rcx, (kreg hm1 a0 (by simp)).trans hB.rbx,
      (kreg hm1 a0 (by simp)).trans hB.rbp, (kreg hm1 a0 (by simp)).trans hB.r12,
      (kreg hm1 a0 (by simp)).trans hB.r13, (kreg hm1 a0 (by simp)).trans hB.r14, hcf, hofs, hs⟩)
    show st1.data.regs.get64 .rdi = _
    rw [reg_of hm1 a1]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (st.data.regs.get64 .rdi) = _
    rw [hrdi, add24]
  · -- one limb, the last read
    have hbo : bothN (tabOf m) e = 0 ∧ e + 1 = (readsT (tabOf m)).length ∧ tabOf m ≠ 4 := by
      leaf_only hc1 [hr9, t8, hrdi, hrdx, te, hrcx, t4, hr14, hr8] [hcw, wb, hj, hlen4, hbN, he, hA, hl3]
    have hb0 : (ent (tabOf m) e).2.2 = false := by
      have := hbo.1; unfold bothN at this; split at this <;> simp_all
    obtain ⟨hF1, hcf, -, hs⟩ := post357 hpre hb hr h hbt hm1 (nW := 1) (by rw [hb0]; rfl) b4 b5 b3
      (fun h' => absurd h' (by rw [hb0]; decide)) (by reg_fast [] [])
    refine .done _ (.inr ⟨hpc1, hF1, (reg_of hm1 b1).trans ?_, (kreg hm1 b0 (by simp)).trans hB.r13,
      (kreg hm1 b0 (by simp)).trans hB.r14, (kreg hm1 b0 (by simp)).trans hB.rbx,
      (kreg hm1 b0 (by simp)).trans hB.rbp, cf_wsW hcf,
      staged_next hb ht hF1.stgd (all_last hr htab hbo.2.2 hbo.2.1 hs)⟩)
    show (E357 st.data m p i (rowOf t j i) e).load 0 40 8 = _
    rw [load_eq (r := 0) rfl ((frame_ok hpre).1.of_kept hB.cf.kept) (by decide)]
    exact hB.cf.words (40, BitVec.ofNat 64 (sl m t j - i)) (by simp [wsP])
  · -- both limbs, the next read
    have hbo : bothN (tabOf m) e ≠ 0 ∧ e + 1 < (readsT (tabOf m)).length := by
      leaf_only hc1 [hr9, t8, hrdi, hrdx, te, hrcx, t4, hr14, hr8] [hcw, wb, hj, hlen4, hbN, he, hA, hl3]
    have hb1 : (ent (tabOf m) e).2.2 = true := by
      have := hbo.1; unfold bothN at this; split at this <;> simp_all
    obtain ⟨hF1, hcf, hofs, hs⟩ := post357 hpre hb hr h hbt hm1 (nW := 2) (by rw [hb1]; rfl) c5 c6 c3
      (fun _ => c4) (by reg_fast [] [])
    refine .done _ (.inl ⟨hpc1, hF1, hRn, htab, hbo.2, ?_, (kreg hm1 c0 (by simp)).trans hB.rdx,
      (kreg hm1 c0 (by simp)).trans hB.rsi, (kreg hm1 c0 (by simp)).trans hB.rax,
      (kreg hm1 c0 (by simp)).trans hB.rcx, (kreg hm1 c0 (by simp)).trans hB.rbx,
      (kreg hm1 c0 (by simp)).trans hB.rbp, (kreg hm1 c0 (by simp)).trans hB.r12,
      (kreg hm1 c0 (by simp)).trans hB.r13, (kreg hm1 c0 (by simp)).trans hB.r14, hcf, hofs, hs⟩)
    show st1.data.regs.get64 .rdi = _
    rw [reg_of hm1 c1]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (st.data.regs.get64 .rdi) = _
    rw [hrdi, add24]
  · -- both limbs, the last read
    have hbo : bothN (tabOf m) e ≠ 0 ∧ e + 1 = (readsT (tabOf m)).length ∧ tabOf m ≠ 4 := by
      leaf_only hc1 [hr9, t8, hrdi, hrdx, te, hrcx, t4, hr14, hr8] [hcw, wb, hj, hlen4, hbN, he, hA, hl3]
    have hb1 : (ent (tabOf m) e).2.2 = true := by
      have := hbo.1; unfold bothN at this; split at this <;> simp_all
    obtain ⟨hF1, hcf, -, hs⟩ := post357 hpre hb hr h hbt hm1 (nW := 2) (by rw [hb1]; rfl) d5 d6 d3
      (fun _ => d4) (by reg_fast [] [])
    refine .done _ (.inr ⟨hpc1, hF1, (reg_of hm1 d1).trans ?_, (kreg hm1 d0 (by simp)).trans hB.r13,
      (kreg hm1 d0 (by simp)).trans hB.r14, (kreg hm1 d0 (by simp)).trans hB.rbx,
      (kreg hm1 d0 (by simp)).trans hB.rbp, cf_wsW hcf,
      staged_next hb ht hF1.stgd (all_last hr htab hbo.2.2 hbo.2.1 hs)⟩)
    show (E357 st.data m p i (rowOf t j i) e).load 0 40 8 = _
    rw [load_eq (r := 0) rfl ((frame_ok hpre).1.of_kept hB.cf.kept) (by decide)]
    exact hB.cf.words (40, BitVec.ofNat 64 (sl m t j - i)) (by simp [wsP])

end

end X86.Pilot.NC10RowRd3

namespace X86.Pilot.NC10RowJmp

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_10 X86.Pilot.NC10Model X86.Pilot.NC10StageModel
open X86.Pilot.NC10Entry X86.Pilot.NC10StageKit X86.Pilot.NC10StageCols X86.Pilot.NC10RowModel X86.Pilot.NC10RowCuts
open X86.Pilot.NC10RowKit X86.Pilot.NC10RowPre X86.Pilot.NC10RowCall X86.Pilot.NC10RowTab X86.Pilot.NC10Stage2Kit
open X86.Pilot.NC10RowTrace X86.Pilot.NC10RowCnt X86.Pilot.NC10RowDWalks X86.Pilot.NC10RowDKit X86.Pilot.NC10RowDisp
open X86.Pilot.NC10RowRd X86.Pilot.NC10RowRd2 X86.Pilot.NC10RowRd3

section
variable [AllocModel] [XHost]

/-- **`w` and `b`** (380) to the row's tail. -/
theorem s380W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hb : BPc m) (hr : BPr m) {t j : Nat}
    {c p : BitVec 64} {i : Nat} {st : MachineState} (h : At380 k m t j c p i st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (At393 k rcv m t j c p i) st := by
  have hF := h.fix
  have hRn := h.lt
  have ht : InT m t := ⟨hF.lo, hF.hi⟩
  obtain ⟨g1, g2, g3⟩ := geoN hpre
  have wg := win_ge
  have hW : widthOf m = 14 := by rw [hr.width, h.tab]; rfl
  have hi : i < 64 := by have := hF.ilt; have := sl_le hF.jlt; omega
  have hS := hF.stg
  have hc := stg_c hS hb.wPos
  obtain ⟨de, dle, dN, dM⟩ := slots_nat hS hc hi (k0 := 12) (n := 2) (by omega) (by omega)
  have s0 := stg_apart hS hc hpre.fMap (by omega)
  unfold Apart at s0
  have a10 : Apart (vP m p i + BitVec.ofNat 64 (8 * 12)) 16 (G m) 392 := ap_num de rfl (by omega_only [s0, g1, dle, wg])
  have hk := h.cf.kept
  have fm : Mapped st.data.dmem (G m) 392 := (frame_ok hpre).1.of_kept hk
  have hwf : (E380 st.data m p i).WF := by
    refine Env.wf_of ?_ ?_
    · simp only [Env.ofMachine_regions, Env.ofMachine_mem0, AllOf]
      exact ⟨⟨fm, (frame_ok hpre).2⟩, ⟨dM, by unfold NoWrap; omega_only [de, dle, dN]⟩, trivial⟩
    simp only [Env.ofMachine_regions, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
    exact ap_num rfl de (by omega_only [s0, g1, dle, wg])
  have hr13 : st.data.regs.get64 .r13 = vP m p i := h.r13
  have hm : Match (E380 st.data m p i) S380 st.data := by
    match_with using [S380] [hF.rsp] [g2]
    show st.data.regs.get64 .r13 = _ + BitVec.ofInt 64 (-96)
    rw [hr13, Env.base_eq (r := 1) rfl, BitVec.add_assoc,
      show BitVec.ofNat 64 (8 * 12) + BitVec.ofInt 64 (-96) = BitVec.ofNat 64 0 by decide, BitVec.add_zero]
  have hr14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (widthOf m) := h.r14
  have nW : widthOf m < 2 ^ 64 := by omega
  ok_split w380_ok with a0 a1 a2 a3 a4 a5 a6 a7
  walk_openWX hp w380 hwf (cov2 w380 w380_w (b1 := vP m p i + BitVec.ofNat 64 (8 * 12)) rfl rfl (covG hpre)
      (covStg hS hc (by rw [de]; omega_only []) (by rw [de]; omega_only [dle]))) h.pc hm [hr14] [hW, nW] as st1 hm1 hc1
          hpc1
  have dE : (p + BitVec.ofNat 64 (8 * (widthOf m * i) + 8 * 12)).toNat = p.toNat + (8 * (widthOf m * i) + 8 * 12) := by
    rw [add_ofNat_add, ← Nat.mul_add]
    exact de
  have hf : SameOutside st.data.dmem st1.data.dmem (XS m p i 12 2) := by
    frame_only [hm1.sameOutside_within hwf a6] [de, dE, dle, dN, g2] using [XS, exists_eq', true_and]
  have hF1 := hF.slots hpre hb (k0 := 12) (n := 2) (by omega) hf (hm1.kept hwf) (by reg_fast [] [])
  have hcf : CallFrame m (G m) (wsP m t c p j i) st1.data :=
    CallFrame.walkA h.cf hm1 hwf a6 (r := 0) rfl rfl (by simp only [AllOf]; exact ⟨.inr a10, trivial⟩)
  obtain ⟨o5, c8, n4, hlow⟩ := jmp_low
  obtain ⟨w12, b13, -, -, -, -⟩ := slot_jmp
  have hs : SlotsW rcv m (rowOf t j i) (vP m p i) (fun _ => True) st1.data.dmem := fun k' hkw _ => by
    by_cases h12 : k' = 12
    · subst h12
      have e0 := hm1.word hwf (r := 1) (sz := 16) (by rw [a7]; rfl) rfl (o := 0) (by decide)
      rw [BitVec.add_zero, a4] at e0
      rw [e0, rcv_row hRn, h.tab, w12]
      exact h.rax
    by_cases h13 : k' = 13
    · subst h13
      have e8 := hm1.word hwf (r := 1) (sz := 16) (by rw [a7]; rfl) rfl (o := 8) (by decide)
      rw [a5, ← add_ofNat_add] at e8
      rw [e8, rcv_row hRn, h.tab, b13]
      show BinOp.apply .merge .W8 (BitVec.ofNat 64 0) (UnOp.apply .trunc .W8 (BinOp.apply .merge .W8
        (st.data.regs.get64 .rdx) (if (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (st.data.regs.get64 .rbp)
          (st.data.regs.get64 .rbp)) (BitVec.ofNat 64 0)) = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))) = _
      rw [b_eval, show st.data.regs.get64 .rbp = condV m (rowOf t j i) from h.rbp]
      rfl
    refine SlotsW.keep hpre hF hb (k0 := 12) (n := 2) (by omega) hf
      (D := fun k => k < tget opEndT (tabOf m) ∨ (csOf (tabOf m) ≤ k ∧ k < csOf (tabOf m) + cntN (tabOf m)) ∨
        ReadsW (tabOf m) 3 k) (fun k hk => .inl ?_) h.vals k' hkw ?_
    · rw [h.tab] at hk
      rcases hk with hk | hk | ⟨e', he', o, col, both, hget, hk⟩
      · omega
      · omega
      · have hl : e' < (readsT 4).length := by
          rcases Nat.lt_or_ge e' (readsT 4).length with h' | h'
          · exact h'
          · rw [List.getElem?_eq_none h'] at hget; exact absurd hget (by simp)
        have := hlow e' (by have : (readsT 4).length = 3 := rfl; omega)
        have he : ent 4 e' = (o, col, both) := by
          simp only [ent, List.getD_eq_getElem?_getD, hget, Option.getD_some]
        rw [he] at this
        obtain ⟨h1, h2⟩ := this
        subst h2
        dsimp only at h1
        simp at hk
        omega
    · rw [h.tab]
      rcases slot_all (tab := 4) (by decide) k' (by rw [← h.tab, ← hr.width]; exact hkw) with
        h1 | h1 | ⟨-, e', he', h1⟩ | h1
      · exact .inl h1
      · exact .inr (.inl h1)
      · exact .inr (.inr (readsW_of (by have : (readsT 4).length = 3 := rfl; omega) he' h1))
      · omega
  refine .done _ ⟨hpc1, hF1, (reg_of hm1 a2).trans ?_, (kreg hm1 a0 (by simp)).trans h.r13,
    (kreg hm1 a0 (by simp)).trans h.r14, (kreg hm1 a0 (by simp)).trans h.rbx, (reg_of hm1 a1).trans ?_, cf_wsW hcf,
    staged_next hb ht hF1.stgd hs⟩
  · show (E380 st.data m p i).load 0 40 8 = _
    rw [load_eq (r := 0) rfl fm (by decide)]
    exact h.cf.words (40, BitVec.ofNat 64 (sl m t j - i)) (by simp [wsP])
  · show (E380 st.data m p i).load 0 32 8 = _
    rw [load_eq (r := 0) rfl fm (by decide)]
    exact h.cf.words (32, chE m t) (by simp [wsP, wsW, wsJ, wsS, chE])

end

end X86.Pilot.NC10RowJmp

namespace X86.Pilot.NC10RowJmp2

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_10 X86.Pilot.NC10Model X86.Pilot.NC10StageModel
open X86.Pilot.NC10Entry X86.Pilot.NC10StageKit X86.Pilot.NC10StageCols X86.Pilot.NC10RowModel X86.Pilot.NC10RowCuts
open X86.Pilot.NC10RowKit X86.Pilot.NC10RowPre X86.Pilot.NC10RowCall X86.Pilot.NC10RowTab X86.Pilot.NC10Stage2Kit
open X86.Pilot.NC10RowTrace X86.Pilot.NC10RowCnt X86.Pilot.NC10RowDWalks X86.Pilot.NC10RowDKit X86.Pilot.NC10RowDisp
open X86.Pilot.NC10RowRd X86.Pilot.NC10RowRd2 X86.Pilot.NC10RowRd3 X86.Pilot.NC10RowJmp

section
variable [AllocModel] [XHost]
variable {m : MachineData} (hpre : Pre m) (hb : BPc m) (hr : BPr m) (hbt : BPt m) {k t j : Nat} {c p : BitVec 64}
  {i : Nat} {st : MachineState} (h : At357 k rcv m t j c p i 2 st) (h4 : tabOf m = 4)
include hpre hb hr hbt h h4

/-- **`JUMP`'s last read and `F64::inv`** (357) to 380. -/
theorem jcallW (hp : Placed code k) (hinv : SpecWX Alloc.Reg (Labels.label invL) F64Inv.Pre F64Inv.Wt F64Inv.Post) :
    Eventually (wstepX Alloc.Reg (Wt m)) (At380 k m t j c p i) st := by
  have hB := h.b
  have hF := hB.fix
  have hRn := hB.lt
  have htab := hB.tab
  have he := hB.elt
  have heo : t + 1 ≤ eOf m := hF.hi
  obtain ⟨g1, g2, g3⟩ := geoN hpre
  have wg := win_ge
  obtain ⟨-, -, -, hent0, hent2, hlen3⟩ := slot_jmp
  have hcol : (ent (tabOf m) 2).2.1 = 7 := by rw [h4, hent2]
  have hbo : (ent (tabOf m) 2).2.2 = false := by rw [h4, hent2]
  have hbN : bothN (tabOf m) 2 = 0 := by unfold bothN; rw [hbo]; rfl
  have hW : widthOf m = 14 := by rw [hr.width, h4]; rfl
  have hi : i < 64 := by have := hF.ilt; have := sl_le hF.jlt; omega
  have hS := hF.stg
  have hc := stg_c hS hb.wPos
  obtain ⟨hcw, de, dle, dN, dM⟩ := geo357 hb hr h
  obtain ⟨de5, dle5, dN5, dM5⟩ := slots_nat hS hc hi (k0 := 5) (n := 1) (by omega) (by omega)
  have hk := hB.cf.kept
  have rC := cell_ro hr (cell_in hr hRn htab he)
  have s0 := stg_apart hS hc hpre.fMap (by omega)
  have s1 := stg_apart hS hc rC.map (by decide)
  unfold Apart at s0 s1
  have a20 : Apart (vP m p i + BitVec.ofNat 64 (8 * (ent (tabOf m) 2).2.1)) 16 (G m) 392 :=
    ap_num de rfl (by omega_only [s0, g1, dle, wg])
  have a28 : Apart (vP m p i + BitVec.ofNat 64 (8 * (ent (tabOf m) 2).2.1)) 8 (G m) 392 :=
    ap_num de rfl (by omega_only [s0, g1, dle, wg])
  have hwf : (E357j k st.data m p i (rowOf t j i) 2).WF := by
    have a01 := g_apart hpre rC.win
    refine Env.wf_of ?_ ?_
    · simp only [Env.ofMachine_regions, Env.ofMachine_mem0, AllOf]
      exact ⟨⟨(frame_ok hpre).1.of_kept hk, (frame_ok hpre).2⟩, ⟨rC.map.of_kept hk, rC.nw⟩,
        ⟨dM, by unfold NoWrap; omega_only [de, dle, dN]⟩, ⟨dM5, by unfold NoWrap; omega_only [de5, dle5, dN5]⟩, trivial⟩
    simp only [Env.ofMachine_regions, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
    exact ⟨⟨a01, ap_num rfl de (by omega_only [s0, g1, dle, wg]), ap_num rfl de5 (by omega_only [s0, g1, dle5, wg])⟩,
      ⟨ap_num rfl de (by omega_only [s1, dle]), ap_num rfl de5 (by omega_only [s1, dle5])⟩,
      ap_num de de5 (by omega_only [hcol])⟩
  have hr15 : st.data.regs.get64 .r15 = cellP m (cellE m (rowOf t j i) 2) := h.r15
  have hr13 : st.data.regs.get64 .r13 = vP m p i := hB.r13
  have hr8 : st.data.regs.get64 .r8 = BitVec.ofNat 64 (ent (tabOf m) 2).2.1 := hB.r8
  have hm : Match (E357j k st.data m p i (rowOf t j i) 2) S357j st.data := by
    match_with using [S357j] [hF.rsp] [g2]
    · show BinOp.apply .add .W64 (st.data.regs.get64 .r13) (BinOp.apply .mul .W64 (st.data.regs.get64 .r8)
        (BitVec.ofNat 64 8)) = _ + BitVec.ofInt 64 0
      rw [hr13, hr8, mulN, BitVec.ofInt_ofNat, BitVec.add_zero, Env.base_eq (r := 2) rfl, Nat.mul_comm]
      simp only [BinOp.apply, low_W64, ext_W64]
    · show st.data.regs.get64 .r13 = _ + BitVec.ofInt 64 (-40)
      rw [hr13, Env.base_eq (r := 3) rfl, BitVec.add_assoc,
        show BitVec.ofNat 64 (8 * 5) + BitVec.ofInt 64 (-40) = BitVec.ofNat 64 0 by decide, BitVec.add_zero]
  have hl3 := (rd_len (tabOf m)).2
  have hlen : (readsT (tabOf m)).length = 3 := by rw [h4]; rfl
  obtain ⟨x9, h9⟩ := hB.r9
  have hr9 : st.data.regs.get64 .r9 = _ := h9
  have t8 := test8 x9 (b := bothN (tabOf m) 2) (by omega)
  have hrdi : st.data.regs.get64 .rdi = _ := hB.rdi
  have hrdx : st.data.regs.get64 .rdx = _ := hB.rdx
  have te := lab_eq (Labels.label (rdL (tabOf m))).toBitVec he hl3
  have hrcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 (tabOf m) := hB.rcx
  have t4 : CmpOp.apply .eq .W32 (BitVec.ofNat 64 (tabOf m)) (BitVec.ofNat 64 4) = decide (tabOf m = 4) :=
    eq32 (by omega) (by decide)
  have hr14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (widthOf m) := hB.r14
  have hA : (Labels.label (rdL (tabOf m))).toBitVec.toNat < 2 ^ 32 := by
    rw [rdL_eq, h4]
    exact hr.lab _ (by decide)
  ok_split w357j_ok with a0 a1 a2 a3 a4 a5 a6 a7
  walk_openWX hp w357j hwf (cov2 w357j w357j_w (b1 := vP m p i + BitVec.ofNat 64 (8 * (ent (tabOf m) 2).2.1)) rfl rfl
      (covG hpre)
      (covStg hS hc (by rw [de]; omega_only []) (by rw [de]; omega_only [dle]))) h.pc hm [hr9, t8, hrdi, hrdx, te,
          hrcx, t4, hr14, hr8]
    [hcw, hW, h4, hlen, hbN, hA, hl3, hcol] as st1 hm1 hc1 hpc1
  -- the call
  have hk1 : Kept m.dmem st1.data.dmem := hk.trans (hm1.kept hwf)
  have hsp1 : rspOf st1.data = G m := by reg_fast [] []
  have hz : (G m - BitVec.ofNat 64 72).toNat = (G m).toNat - 72 := toNat_below (by omega_only [g1, wg])
  have hso := hm1.sameOutside_within hwf a6
  have hf1 : SameOutside st.data.dmem st1.data.dmem (XW m p i (ent (tabOf m) 2).2.1 1) :=
    hso.mono fun x ⟨q, hq, b, sz, hb', h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · simp only [Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb'
        obtain ⟨rfl, -⟩ := hb'
        exact .inl ((inRange_iff (by omega_only [g3])).mpr ⟨by omega_only [h1, g1], by omega_only [h2, g1]⟩)
      · simp only [Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hb'
        obtain ⟨rfl, -⟩ := hb'
        exact .inr ((inRange_iff (by omega_only [de, dle, dN])).mpr ⟨by omega_only [h1], by omega_only [h2]⟩)
  have hfr1 : SameOutside m.dmem st1.data.dmem (XT m (t + 1)) :=
    (hF.frame.trans hf1).mono fun x hx => hx.elim id fun hx =>
      (xw_none hS hc hi (by omega_only [hcw]) hx).elim .inl fun h' => .inr (.inr (.inl h'))
  have hcf1 : CallFrame m (G m) (wsP m t c p j i) st1.data :=
    CallFrame.walkA hB.cf hm1 hwf a6 (r := 0) rfl rfl (by simp only [AllOf]; exact ⟨.inl trivial, .inr a28, trivial⟩)
  have rT := hr.invR
  have tW := rT.win
  unfold Apart at tW
  have hP : F64Inv.Pre st1.data := by
    have fk : F64Inv.Fk st1.data = G m - BitVec.ofNat 64 72 := by unfold F64Inv.Fk; rw [hsp1]
    refine ⟨?_, ?_, fun i' hi' => ?_, rT.nw, ?_⟩
    · rw [fk]
      exact (mapped_sub hpre.fMap hpre.fNw (by omega_only [hz, g1, wg]) (by omega_only [hz, g1, g3])).of_kept hk1
    · rw [fk]; unfold NoWrap; omega_only [hz, g2]
    · unfold F64Inv.T
      rw [hfr1 _ (NC10TaskKit.obj_notXT hpre rT.nw rT.map rT.win rT.reg rT.col heo
        (by rw [F64Inv.stepBytes_length] at hi'; exact hi'))]
      exact hbt.inv i' hi'
    · rw [fk]; unfold Apart F64Inv.T; omega_only [tW, hz, g1, wg]
  have hX : ∀ q ∈ wsP m t c p j i, ∀ j' < 8,
      ¬InRange (F64Inv.Fk st1.data) 72 (G m + BitVec.ofNat 64 q.1 + BitVec.ofNat 64 j') := by
    intro q hq j' hj' hx
    have hq8 := wsP_off m t c p j i q hq
    have fk : F64Inv.Fk st1.data = G m - BitVec.ofNat 64 72 := by unfold F64Inv.Fk; rw [hsp1]
    rw [fk, inRange_iff (by omega_only [hz, g2]), hz, toNat_add_ofNat _ _ (by
      rw [toNat_add_ofNat _ _ (by omega_only [g2, hq8])]; omega_only [g2, hq8, hj']),
      toNat_add_ofNat _ _ (by omega_only [g2, hq8])] at hx
    omega_only [hx, g1, wg]
  refine CallFrame.stepWX hcf1 hpc1 hinv hP
    (fun q hq => wtIn hpre (a := G m - BitVec.ofNat 64 72) (n := 72) (by unfold NoWrap; omega_only [hz, g2])
      (by omega_only [hz, g1, wg]) (by omega_only [hz, g1, wg])
      (by unfold F64Inv.Wt at hq; rwa [show F64Inv.Fk st1.data = G m - BitVec.ofNat 64 72 by
        unfold F64Inv.Fk; rw [hsp1]] at hq)) (X := InRange (F64Inv.Fk st1.data) 72) (fun d' hq => ⟨hq.2.1, hq.2.2⟩) hX
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hax, hf12, hsv⟩ := hq
  have fk : F64Inv.Fk st1.data = G m - BitVec.ofNat 64 72 := by unfold F64Inv.Fk; rw [hsp1]
  rw [fk] at hf12
  have hsp2' : rspOf st2.data = G m + BitVec.ofNat 64 8 := by rw [hsp2, hsp1]
  have hf2 : SameOutside st.data.dmem st2.data.dmem (XW m p i (ent (tabOf m) 2).2.1 1) :=
    (hf1.trans hf12).mono fun x hx => hx.elim id fun hx => .inl ((inRange_iff (by omega_only [g3])).mpr (by
      rw [inRange_iff (by omega_only [hz, g2]), hz] at hx
      omega_only [hx, g1, wg]))
  have hk2 : Kept st.data.dmem st2.data.dmem := (hm1.kept hwf).trans hsv.2.1
  have hF2 := hF.slotsW hpre hb (k0 := (ent (tabOf m) 2).2.1) (n := 1) (by omega_only [hcw]) hf2 hk2 hsp2'
  -- v[V_COND], read 0's slot
  obtain ⟨-, hrd0, -⟩ := slot_rd htab.1 htab.2 0 (by omega)
  have hv5 : word st.data.dmem (vP m p i + BitVec.ofNat 64 (8 * 5)) = condV m (rowOf t j i) := by
    have e5 := hB.vals 5 (by omega) (.inr (.inr (readsW_of (e' := 0) (by decide) (by omega) (.inl (by
      rw [h4, hent0])))))
    rw [e5, rcv_row hRn, show (5 : Nat) = (ent (tabOf m) 0).2.1 by rw [h4, hent0], hrd0]
    rw [show (ent (tabOf m) 0).1 = 0 by rw [h4, hent0]]
    rfl
  have hcv : st1.data.regs.get64 .rdi = condV m (rowOf t j i) := by
    rw [reg_of hm1 a1]
    show (E357j k st.data m p i (rowOf t j i) 2).load 3 0 8 = _
    rw [load_eq (r := 3) rfl (dM5.of_kept (Kept.refl _)) (by decide), BitVec.add_zero]
    exact hv5
  -- the slots
  obtain ⟨lc0, -⟩ := lc357 hpre hr h hbt
  obtain ⟨-, hrd, -⟩ := slot_rd htab.1 htab.2 2 he
  have hs : SlotsW rcv m (rowOf t j i) (vP m p i) (fun k' => k' < tget opEndT (tabOf m) ∨
      (csOf (tabOf m) ≤ k' ∧ k' < csOf (tabOf m) + cntN (tabOf m)) ∨ ReadsW (tabOf m) 3 k') st2.data.dmem :=
    fun k' hkw hk' => by
    by_cases h0 : k' = (ent (tabOf m) 2).2.1
    · subst h0
      have e0 := hm1.word hwf (r := 2) (sz := 16) (by rw [a7]; rfl) rfl (o := 0) (by decide)
      rw [BitVec.add_zero, a5] at e0
      have e2 : word st2.data.dmem (vP m p i + BitVec.ofNat 64 (8 * (ent (tabOf m) 2).2.1)) =
          word st1.data.dmem (vP m p i + BitVec.ofNat 64 (8 * (ent (tabOf m) 2).2.1)) :=
        word_keep hf12 fun x hx hx' => by
          rw [inRange_iff (by omega_only [hz, g2]), hz] at hx
          rw [inRange_iff (by omega_only [de, dle, dN]), de] at hx'
          omega_only [hx, hx', s0, g1, dle, wg]
      rw [e2, e0]
      show (E357j k st.data m p i (rowOf t j i) 2).load 1 0 8 = _
      have : (E357j k st.data m p i (rowOf t j i) 2).load 1 0 8 = (E357 st.data m p i (rowOf t j i) 2).load 1 0 8 := rfl
      rw [this, lc0, rcv_row hRn, hrd]
      rfl
    have hold : k' < tget opEndT (tabOf m) ∨ (csOf (tabOf m) ≤ k' ∧ k' < csOf (tabOf m) + cntN (tabOf m)) ∨
        ReadsW (tabOf m) 2 k' := by
      rcases hk' with hk' | hk' | hk'
      · exact .inl hk'
      · exact .inr (.inl hk')
      · rcases readsW_succ he hk' with hk' | hk' | hk'
        · exact .inr (.inr hk')
        · exact absurd hk' h0
        · rw [hbo] at hk'; exact absurd hk'.1 (by decide)
    exact SlotsW.keepW hpre hF hb (k0 := (ent (tabOf m) 2).2.1) (n := 1) (by omega_only [hcw]) hf2
      (D := fun k => (k < tget opEndT (tabOf m) ∨ (csOf (tabOf m) ≤ k ∧ k < csOf (tabOf m) + cntN (tabOf m)) ∨
        ReadsW (tabOf m) 2 k) ∧ k ≠ (ent (tabOf m) 2).2.1) (fun k hk => by omega_only [hk.2])
      (fun k hkw hk => hB.vals k hkw hk.1) k' hkw ⟨hold, h0⟩
  refine ⟨hpc2, hF2, hRn, h4, ?_, ?_, (hcs2 .rbx rfl).trans ((kreg hm1 a0 (by simp)).trans hB.rbx),
    (hcs2 .r13 rfl).trans ((kreg hm1 a0 (by simp)).trans hB.r13),
    (hcs2 .r14 rfl).trans ((kreg hm1 a0 (by simp)).trans hB.r14), hcf2, hs⟩
  · show st2.data.regs.get64 .rax = _
    rw [hax]
    unfold F64Inv.xOf
    rw [hcv]
  · show st2.data.regs.get64 .rbp = _
    rw [hcs2 .rbp rfl, reg_of hm1 a2]
    show (E357j k st.data m p i (rowOf t j i) 2).load 3 0 8 = _
    rw [load_eq (r := 3) rfl (dM5.of_kept (Kept.refl _)) (by decide), BitVec.add_zero]
    exact hv5

end

end X86.Pilot.NC10RowJmp2

end
