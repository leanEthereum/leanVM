module

public import X86.Pilot.NC10RowKec1

/-!
# `New_call_10`'s row: `KECCAK`'s free limb (`w255`, `w264`)

The cell in its page (`w255`), the free limb written to `v[FREE]` (`w264`, `At272`).
-/

namespace X86.Pilot.NC10RowKec2

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_10 X86.Pilot.NC10Model X86.Pilot.NC10StageModel
open X86.Pilot.NC10Entry X86.Pilot.NC10StageKit X86.Pilot.NC10StageCols X86.Pilot.NC10RowModel X86.Pilot.NC10RowCuts
open X86.Pilot.NC10RowKit X86.Pilot.NC10RowPre X86.Pilot.NC10RowCall X86.Pilot.NC10RowTab X86.Pilot.NC10Stage2Kit
open X86.Pilot.NC10RowTrace X86.Pilot.NC10RowCnt X86.Pilot.NC10RowDWalks X86.Pilot.NC10RowDKit X86.Pilot.NC10RowDisp
open X86.Pilot.NC10RowRd X86.Pilot.NC10RowKec

@[expose] public section

variable [AllocModel] [XHost]

/-- **At 272**: the free limb written. -/
structure At272 (k : Nat) (m : MachineData) (t j : Nat) (c p : BitVec 64) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 272)
  b : KB k m t j c p i st
  r8 : reg st.data .r8 = BitVec.ofNat 64 (rowOf t j i)
  s14 : word st.data.dmem (vP m p i + BitVec.ofNat 64 (8 * 14)) = rcv m (rowOf t j i) 14

/-- The free limb's cell is in its page. -/
theorem free_in {m : MachineData} (hr : BPr m) {R : Nat} (hR : R < nRows m) (h5 : tabOf m = 5) :
    InPage m (freeCell m R) :=
  hr.cellOk R hR _ (by unfold cellsRead; simp only [h5, ↓reduceIte, List.mem_singleton])

/-- The page's environment: the frame, `mem`, the page. -/
abbrev E255 (d m : MachineData) (q : Nat) : Env :=
  Env.ofMachine d [(G m, 392), (fw m 8, 24), (pageE m q, 24)] (fun _ => 0) 0

/-- **`KECCAK`'s page** (255) to its cell. -/
theorem k255 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hb : BPc m) (hr : BPr m) {t j : Nat}
    {c p : BitVec 64} {i : Nat} {st : MachineState} (h : At255 k m t j c p i st) :
    Eventually (stepX) (At264 k m t j c p i) st := by
  have hB := h.b
  have hF := hB.fix
  obtain ⟨g1, g2, g3⟩ := geoN hpre
  have heo : t + 1 ≤ eOf m := hF.hi
  have hk := hB.cf.kept
  have hpg := h.pg
  have hx32 : freeCell m (rowOf t j i) < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hin := free_in hr hB.lt hB.tab hpg
  have rG := hr.pages.sub (o := 24 * (freeCell m (rowOf t j i) / 65536)) (w := 24) (by omega) (by decide)
  have eG := part_nat hr.pages.nw (o := 24 * (freeCell m (rowOf t j i) / 65536)) (by omega)
  have rM := hr.memR
  have q1 := hr.apart 17 18 (by decide) (by simp [objs])
  simp only [objs, List.getElem_cons_succ, List.getElem_cons_zero, Apart] at q1
  have hwf : (E255 st.data m (freeCell m (rowOf t j i) / 65536)).WF := by
    refine Env.wf_of ?_ ?_
    · simp only [Env.ofMachine_regions, Env.ofMachine_mem0, AllOf]
      exact ⟨⟨(frame_ok hpre).1.of_kept hk, (frame_ok hpre).2⟩, ⟨rM.map.of_kept hk, rM.nw⟩,
        ⟨rG.map.of_kept hk, rG.nw⟩, trivial⟩
    simp only [Env.ofMachine_regions, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
    exact ⟨⟨g_apart hpre rM.win, g_apart hpre rG.win⟩, ap_num rfl eG (by omega_only [q1, hpg])⟩
  have l18 : (E255 st.data m (freeCell m (rowOf t j i) / 65536)).load 1 8 8 = pagesP m := by
    rw [load_eq (r := 1) rfl (rM.map.of_kept hk) (by decide), rM.word hpre heo hF.frame (by decide)]
    rfl
  have l216 : (E255 st.data m (freeCell m (rowOf t j i) / 65536)).load 2 16 8 =
      BitVec.ofNat 64 (cellsN m (freeCell m (rowOf t j i) / 65536)) := by
    rw [load_eq (r := 2) rfl (rG.map.of_kept hk) (by decide), rG.word hpre heo hF.frame (by decide)]
    exact wN _ _ _
  have l28 : (E255 st.data m (freeCell m (rowOf t j i) / 65536)).load 2 8 8 =
      word m.dmem (pageE m (freeCell m (rowOf t j i) / 65536) + BitVec.ofNat 64 8) := by
    rw [load_eq (r := 2) rfl (rG.map.of_kept hk) (by decide), rG.word hpre heo hF.frame (by decide)]
    rfl
  have hrax : st.data.regs.get64 .rax = BitVec.ofNat 64 (freeCell m (rowOf t j i)) := h.rax
  have hrdi : st.data.regs.get64 .rdi = BitVec.ofNat 64 (freeCell m (rowOf t j i) / 65536) := h.rdi
  have hrsi : st.data.regs.get64 .rsi = fw m 8 := hB.rsi
  have hm : Match (E255 st.data m (freeCell m (rowOf t j i) / 65536)) S255 st.data := by
    match_with using [S255] [hF.rsp] [g2]
    show BinOp.apply .add .W64 ((E255 st.data m (freeCell m (rowOf t j i) / 65536)).load 1 8 8)
      (BinOp.apply .shl .W32 (BinOp.apply .add .W64 (st.data.regs.get64 .rdi) (BinOp.apply .mul .W64
        (st.data.regs.get64 .rdi) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 3)) = _ + BitVec.ofInt 64 0
    rw [l18, hrdi, pg_eval (by omega_only [hx32]), BitVec.ofInt_ofNat, BitVec.add_zero, Env.base_eq (r := 2) rfl]
    rfl
  have z16 := zext16 hx32
  have nC : cellsN m (freeCell m (rowOf t j i) / 65536) < 2 ^ 64 := BitVec.isLt _
  have nX : freeCell m (rowOf t j i) % 65536 < 2 ^ 64 := by omega_only [hx32]
  ok_split w255_ok with a0 a1 a2 a3 a4
  walk_open hp w255 hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    have hc' := hc1
    simp -failIfUnchanged only [CondsOk, AllOf, SBool.eval, Sym.eval, and_true] at hc'
    simp +zetaDelta -failIfUnchanged only [Env.ofMachine_regs, hrax, z16, l216] at hc'
    simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt nX, Nat.mod_eq_of_lt nC,
      Bool.not_eq_true', decide_eq_false_iff_not] at hc'
    exact hc' hin
  refine .done _ ⟨hpc1, hB.keep hpre hb hm1 hwf a3 (by reg_fast [] []) (kreg hm1 a0 (by simp))
    (kreg hm1 a0 (by simp)) (kreg hm1 a0 (by simp)) (kreg hm1 a0 (by simp)) (kreg hm1 a0 (by simp))
    (kreg hm1 a0 (by simp)) (kreg hm1 a0 (by simp)), ?_, (kreg hm1 a0 (by simp)).trans h.r8⟩
  show st1.data.regs.get64 .rdx = _
  rw [reg_of hm1 a1]
  show BinOp.apply .add .W64 ((E255 st.data m (freeCell m (rowOf t j i) / 65536)).load 2 8 8)
    (BinOp.apply .shl .W32 (BinOp.apply .add .W64 (UnOp.apply (.zext .W16) .W32 (st.data.regs.get64 .rax))
      (BinOp.apply .mul .W64 (UnOp.apply (.zext .W16) .W32 (st.data.regs.get64 .rax)) (BitVec.ofNat 64 2)))
      (BitVec.ofNat 64 3)) = _
  rw [l28, hrax, z16, pg_eval (Nat.mod_lt _ (by decide))]
  unfold cellP cellA
  simp only [hpg, ↓reduceIte]
  simp only [BinOp.apply, low_W64, ext_W64]

/-- The free limb's environment: the frame, the cell, `v[FREE]`. -/
abbrev E264 (d m : MachineData) (p : BitVec 64) (i R : Nat) : Env :=
  Env.ofMachine d [(G m, 392), (cellP m (freeCell m R), 16), (vP m p i + BitVec.ofNat 64 (8 * 14), 8)]
    (fun _ => 0) 0

/-- **`KECCAK`'s free limb** (264) to `v[FREE]`. -/
theorem k264 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hb : BPc m) (hr : BPr m)
    (hbt : BPt m) {t j : Nat} {c p : BitVec 64} {i : Nat} {st : MachineState} (h : At264 k m t j c p i st) :
    Eventually (stepX) (At272 k m t j c p i) st := by
  have hB := h.b
  have hF := hB.fix
  have hRn := hB.lt
  have h5 := hB.tab
  obtain ⟨g1, g2, g3⟩ := geoN hpre
  have wg := win_ge
  have heo : t + 1 ≤ eOf m := hF.hi
  have hk := hB.cf.kept
  have hW : widthOf m = 67 := by rw [hr.width, h5]; rfl
  have hi : i < 64 := by have := hF.ilt; have := sl_le hF.jlt; omega
  have hS := hF.stg
  have hc := stg_c hS hb.wPos
  obtain ⟨de, dle, dN, dM⟩ := slots_nat hS hc hi (k0 := 14) (n := 1) (by omega) (by omega)
  have rC := cell_ro hr (free_in hr hRn h5)
  have s0 := stg_apart hS hc hpre.fMap (by omega)
  have s1 := stg_apart hS hc rC.map (by decide)
  unfold Apart at s0 s1
  have a20 : Apart (vP m p i + BitVec.ofNat 64 (8 * 14)) 8 (G m) 392 := ap_num de rfl (by omega_only [s0, g1, dle, wg])
  have hwf : (E264 st.data m p i (rowOf t j i)).WF := by
    refine Env.wf_of ?_ ?_
    · simp only [Env.ofMachine_regions, Env.ofMachine_mem0, AllOf]
      exact ⟨⟨(frame_ok hpre).1.of_kept hk, (frame_ok hpre).2⟩, ⟨rC.map.of_kept hk, rC.nw⟩,
        ⟨dM, by unfold NoWrap; omega_only [de, dle, dN]⟩, trivial⟩
    simp only [Env.ofMachine_regions, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
    exact ⟨⟨g_apart hpre rC.win, ap_num rfl de (by omega_only [s0, g1, dle, wg])⟩,
      ap_num rfl de (by omega_only [s1, dle])⟩
  have hrdx : st.data.regs.get64 .rdx = cellP m (freeCell m (rowOf t j i)) := h.rdx
  have hr13 : st.data.regs.get64 .r13 = vP m p i := hB.r13
  have hm : Match (E264 st.data m p i (rowOf t j i)) S264 st.data := by
    match_with using [S264] [hF.rsp] [g2]
    show st.data.regs.get64 .r13 = _ + BitVec.ofInt 64 (-112)
    rw [hr13, Env.base_eq (r := 2) rfl, BitVec.add_assoc,
      show BitVec.ofNat 64 (8 * 14) + BitVec.ofInt 64 (-112) = BitVec.ofNat 64 0 by decide, BitVec.add_zero]
  have hr14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (widthOf m) := hB.r14
  have nW : widthOf m < 2 ^ 64 := by omega
  ok_split w264_ok with a0 a1 a2 a3 a4
  walk_open hp w264 hwf h.pc hm [hr14] [hW, nW] as st1 hm1 hc1 hpc1
  have dE : (p + BitVec.ofNat 64 (8 * (widthOf m * i) + 8 * 14)).toNat = p.toNat + (8 * (widthOf m * i) + 8 * 14) := by
    rw [add_ofNat_add, ← Nat.mul_add]
    exact de
  have hf : SameOutside st.data.dmem st1.data.dmem (XS m p i 14 1) := by
    frame_only [hm1.sameOutside_within hwf a3] [de, dE, dle, dN, g2] using [XS, exists_eq', true_and]
  have hF1 := hF.slots hpre hb (k0 := 14) (n := 1) (by omega) hf (hm1.kept hwf) (by reg_fast [] [])
  obtain ⟨x, hx⟩ := hB.rcx
  obtain ⟨sf, -, -, so, cs, -⟩ := slot_kec
  have hhi : hiN m (rowOf t j i) < 2 := by unfold hiN; split <;> omega
  refine .done _ ⟨hpc1, ⟨hF1, hRn, h5, ⟨x, (kreg hm1 a0 (by simp)).trans hx⟩, (kreg hm1 a0 (by simp)).trans hB.rsi,
    (kreg hm1 a0 (by simp)).trans hB.rbx, (kreg hm1 a0 (by simp)).trans hB.rbp,
    (kreg hm1 a0 (by simp)).trans hB.r12, (kreg hm1 a0 (by simp)).trans hB.r13,
    (kreg hm1 a0 (by simp)).trans hB.r14,
    CallFrame.walkA hB.cf hm1 hwf a3 (r := 0) rfl rfl (by simp only [AllOf]; exact ⟨.inr a20, trivial⟩),
    SlotsW.keep hpre hF hb (k0 := 14) (n := 1) (by omega) hf (fun k hk => by
      rw [h5, so, cs] at hk; omega) hB.vals⟩, (kreg hm1 a0 (by simp)).trans h.r8, ?_⟩
  have e0 := hm1.word hwf (r := 2) (sz := 8) (by rw [a4]; rfl) rfl (o := 0) (by decide)
  rw [BitVec.add_zero, a2] at e0
  rw [e0, rcv_row hRn, h5, sf]
  have t1 := test1 x hhi
  show (if CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (st.data.regs.get64 .rcx) (BitVec.ofNat 64 1))
    (BitVec.ofNat 64 0) = true then (E264 st.data m p i (rowOf t j i)).load 1 0 8
      else (E264 st.data m p i (rowOf t j i)).load 1 8 8) = _
  rw [show st.data.regs.get64 .rcx = _ from hx, t1]
  rw [load_eq (r := 1) rfl (rC.map.of_kept hk) (by decide), load_eq (r := 1) rfl (rC.map.of_kept hk) (by decide),
    rC.word hpre heo hF.frame (by decide), rC.word hpre heo hF.frame (by decide)]
  have v0 := cell_val hbt (freeCell m (rowOf t j i)) false
  have v1 := cell_val hbt (freeCell m (rowOf t j i)) true
  simp only [Bool.false_eq_true, ↓reduceIte] at v0 v1
  show _ = memW m (freeCell m (rowOf t j i)) (freeLimb (inOdd m (rowOf t j i))).2
  unfold hiN
  cases (freeLimb (inOdd m (rowOf t j i))).2
  · simp only [Bool.false_eq_true, ↓reduceIte, decide_true]
    exact v0
  · simp only [↓reduceIte, Nat.one_ne_zero, decide_false, Bool.false_eq_true]
    exact v1

end

end X86.Pilot.NC10RowKec2
