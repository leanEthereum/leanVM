module

public import X86.Cfg.SpecWNC10RowB

/-!
# `FillCtx::fill`'s pool task, every step's writes confined: `KECCAK`'s row

The pilot's `k232`, `k248`, `k255`, `k264`, `k272` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC10RowKec1

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_10 X86.Pilot.NC10Model X86.Pilot.NC10StageModel
open X86.Pilot.NC10Entry X86.Pilot.NC10StageKit X86.Pilot.NC10StageCols X86.Pilot.NC10RowModel X86.Pilot.NC10RowCuts
open X86.Pilot.NC10RowKit X86.Pilot.NC10RowPre X86.Pilot.NC10RowCall X86.Pilot.NC10RowTab X86.Pilot.NC10Stage2Kit
open X86.Pilot.NC10RowTrace X86.Pilot.NC10RowCnt X86.Pilot.NC10RowDWalks X86.Pilot.NC10RowDKit X86.Pilot.NC10RowDisp
open X86.Pilot.NC10RowRd X86.Pilot.NC10RowKec

section
variable [AllocModel] [XHost]
variable {m : MachineData} (hpre : Pre m) (hb : BPc m) (hr : BPr m) (hbt : BPt m) {k t j : Nat} {c p : BitVec 64}
  {i : Nat} {st : MachineState} (h : At232 k rcv m t j c p i st)
include hpre hb hr hbt h

/-- **`KECCAK`'s tables** (232): to 248. -/
theorem k232W (hp : Placed code k) : Eventually (wstepX Alloc.Reg (Wt m)) (At248 k m t j c p i) st := by
  have hF := h.fix
  have hRn := h.lt
  have h5 := h.tab
  obtain ⟨g1, g2, g3⟩ := geoN hpre
  have heo : t + 1 ≤ eOf m := hF.hi
  have hk := h.cf.kept
  have ho := hr.odd h5 _ hRn
  have hwf := wf232 hpre hr h
  obtain ⟨rO, -, -, -, -⟩ := obj232 hr h
  obtain ⟨l10, l12, l20, l30, l40, l50⟩ := ld232 hpre hr h hbt
  have hrdi : st.data.regs.get64 .rdi = opA m (rowOf t j i) := h.rdi
  have hm : Match (E232 st.data m (rowOf t j i)) S232 st.data := by
    match_with using [S232] [hF.rsp] [g2]
    · show BinOp.apply .add .W64 (BinOp.apply .shl .W32 (UnOp.apply (.zext .W8) .W32
        ((E232 st.data m (rowOf t j i)).load 1 2 1)) (BitVec.ofNat 64 4)) (anA "36") = _ + BitVec.ofInt 64 0
      rw [l12, odd_eval (by omega), BitVec.ofInt_ofNat, BitVec.add_zero, Env.base_eq (r := 2) rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact BitVec.add_comm _ _
    · show BinOp.apply .add .W64 (BinOp.apply .shl .W32 (UnOp.apply (.zext .W8) .W32
        ((E232 st.data m (rowOf t j i)).load 1 2 1)) (BitVec.ofNat 64 4))
          (BinOp.apply .add .W64 (anA "36") (BitVec.ofNat 64 8)) = _ + BitVec.ofInt 64 0
      rw [l12, odd_eval (by omega), BitVec.ofInt_ofNat, BitVec.add_zero, Env.base_eq (r := 3) rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact acomm _ _ _
    · show BinOp.apply .add .W64 (BinOp.apply .shl .W64 ((E232 st.data m (rowOf t j i)).load 2 0 8)
        (BitVec.ofNat 64 4)) (anA "34") = _ + BitVec.ofInt 64 0
      rw [l20, shl4, BitVec.ofInt_ofNat, BitVec.add_zero, Env.base_eq (r := 4) rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact BitVec.add_comm _ _
    · show BinOp.apply .add .W64 (BinOp.apply .shl .W64 ((E232 st.data m (rowOf t j i)).load 2 0 8)
        (BitVec.ofNat 64 4)) (BinOp.apply .add .W64 (anA "34") (BitVec.ofNat 64 8)) = _ + BitVec.ofInt 64 0
      rw [l20, shl4, BitVec.ofInt_ofNat, BitVec.add_zero, Env.base_eq (r := 5) rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact acomm _ _ _
  ok_split w232_ok with a0 a1 a2 a3 a4 a5 a6 a7 a8
  walk_openWX hp w232 hwf (allWithin_box w232 w232_w (r := 0) (lo := 0) (hi := 384) rfl (by decide) (covG hpre)) h.pc
      hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    have hc' := hc1
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, and_true, l10] at hc'
    exact absurd hc' (by decide)
  have hf : SameOutside st.data.dmem st1.data.dmem (InRange (G m) 384) := by
    frame_only [hm1.sameOutside_within hwf a7] [g2]
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 8 := by reg_fast [] []
  obtain ⟨hF1, hv1⟩ := frame_step hpre hb hF hf (hm1.kept hwf) hsp1 h.vals
  have hB : KB k m t j c p i st1 := ⟨hF1, hRn, h5, ⟨BinOp.apply .shl .W32 (UnOp.apply (.zext .W8) .W32
      ((E232 st.data m (rowOf t j i)).load 1 2 1)) (BitVec.ofNat 64 4), (reg_of hm1 a3).trans (by
        show BinOp.apply .merge .W8 _ (UnOp.apply .trunc .W8 ((E232 st.data m (rowOf t j i)).load 3 0 1)) = _
        rw [l30]
        rfl)⟩, (kreg hm1 a0 (by simp)).trans h.rsi, (kreg hm1 a0 (by simp)).trans h.rbx,
    (kreg hm1 a0 (by simp)).trans h.rbp, (kreg hm1 a0 (by simp)).trans h.r12, (kreg hm1 a0 (by simp)).trans h.r13,
    (kreg hm1 a0 (by simp)).trans h.r14, CallFrame.walk1 h.cf hm1 hwf a7 (r := 0) rfl rfl rfl, hv1⟩
  have m4 : ∀ o, o + 8 ≤ 40 → Mapped st.data.dmem (opA m (rowOf t j i) + BitVec.ofNat 64 o) 8 := fun o ho x hx => by
    rw [← add_ofNat_add]; exact rO.map.of_kept hk (o + x) (by omega)
  refine .done _ ⟨hpc1, hB, (reg_of hm1 a1).trans l40, (reg_of hm1 a2).trans ?_, ?_⟩
  · show BinOp.apply .add .W32 ((E232 st.data m (rowOf t j i)).load 5 0 4) (st.data.regs.get64 .rax) = _
    rw [l50, show st.data.regs.get64 .rax = BitVec.ofNat 64 (fpOf m (rowOf t j i)) from h.rax, add32, Nat.add_comm]
  · rcases ko_cases ho with ⟨-, -, ho5⟩ | ⟨-, -, ho0⟩
    · rw [ho5]
      show wordN _ (G m + BitVec.ofNat 64 296) 4 = _
      rw [match_wordN hm1 hwf (r := 0) (by rw [a8]; rfl) rfl (o := 296) (by decide) (by decide), a6]
      show UnOp.apply (.bytes 4 4) .W64 ((E232 st.data m (rowOf t j i)).load 1 20 8) = _
      rw [load_eq (r := 1) rfl (rO.map.of_kept hk) (by decide), bytes_word (m4 20 (by decide)) (by decide),
        ← add_ofNat_add, rO.wordN hpre heo hF.frame (by decide)]
      exact wN _ _ _
    · rw [ho0]
      show wordN _ (G m + BitVec.ofNat 64 276) 4 = _
      rw [match_wordN hm1 hwf (r := 0) (by rw [a8]; rfl) rfl (o := 276) (by decide) (by decide), a5]
      show UnOp.apply (.bytes 0 4) .W64 ((E232 st.data m (rowOf t j i)).load 1 4 8) = _
      rw [load_eq (r := 1) rfl (rO.map.of_kept hk) (by decide), bytes_word (m4 4 (by decide)) (by decide),
        BitVec.add_zero, rO.wordN hpre heo hF.frame (by decide)]
      exact wN _ _ _

end

end X86.Pilot.NC10RowKec1

namespace X86.Pilot.NC10RowKec1

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_10 X86.Pilot.NC10Model X86.Pilot.NC10StageModel
open X86.Pilot.NC10Entry X86.Pilot.NC10StageKit X86.Pilot.NC10StageCols X86.Pilot.NC10RowModel X86.Pilot.NC10RowCuts
open X86.Pilot.NC10RowKit X86.Pilot.NC10RowPre X86.Pilot.NC10RowCall X86.Pilot.NC10RowTab X86.Pilot.NC10Stage2Kit
open X86.Pilot.NC10RowTrace X86.Pilot.NC10RowCnt X86.Pilot.NC10RowDWalks X86.Pilot.NC10RowDKit X86.Pilot.NC10RowDisp
open X86.Pilot.NC10RowRd X86.Pilot.NC10RowKec

section
variable [AllocModel] [XHost]
variable {m : MachineData} (hpre : Pre m) (hb : BPc m) (hr : BPr m) {k t j : Nat} {c p : BitVec 64}
  {i : Nat} {st : MachineState} (h : At248 k m t j c p i st)
include hpre hb hr h

/-- **`KECCAK`'s cell** (248): its page, or the zero cell past the pages. -/
theorem k248W (hp : Placed code k) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => At264 k m t j c p i st' ∨ At255 k m t j c p i st') st := by
  have hB := h.b
  have hF := hB.fix
  have hRn := hB.lt
  obtain ⟨g1, g2, g3⟩ := geoN hpre
  have heo : t + 1 ≤ eOf m := hF.hi
  have hk := hB.cf.kept
  have ho := hr.odd hB.tab _ hRn
  have hko6 : ko m (rowOf t j i) < 6 := by rcases ko_cases ho with ⟨-, -, h'⟩ | ⟨-, -, h'⟩ <;> omega
  have rM := hr.memR
  have fm : Mapped st.data.dmem (G m) 392 := (frame_ok hpre).1.of_kept hk
  have hwf : (E248 st.data m).WF := by
    refine Env.wf_of ?_ ?_
    · simp only [Env.ofMachine_regions, Env.ofMachine_mem0, AllOf]
      exact ⟨⟨fm, (frame_ok hpre).2⟩, ⟨rM.map.of_kept hk, rM.nw⟩, trivial⟩
    simp only [Env.ofMachine_regions, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
    exact g_apart hpre rM.win
  have hrdi : st.data.regs.get64 .rdi = BitVec.ofNat 64 (ko m (rowOf t j i)) := h.rdi
  have hrsi : st.data.regs.get64 .rsi = fw m 8 := hB.rsi
  have hm : Match (E248 st.data m) S248 st.data := by
    match_with using [S248] [hF.rsp] [g2]
    show (st.data.regs.get64 .rdi).toNat < 6
    rw [hrdi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [Width.bits]; omega_only [hko6])]
    exact hko6
  have lx : (E248 st.data m).load 0 (276 + (BinOp.apply .mul .W64 (BitVec.ofNat 64 (ko m (rowOf t j i)))
      (BitVec.ofNat 64 4)).toNat) 4 = BitVec.ofNat 64 (offs m (rowOf t j i) (ko m (rowOf t j i))) := by
    rw [mulN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_only [hko6]),
      load_eqN (r := 0) rfl fm (by omega_only [hko6]), show ko m (rowOf t j i) * 4 = 4 * ko m (rowOf t j i) by omega]
    exact h.ofs
  have hrax : st.data.regs.get64 .rax = BitVec.ofNat 64 ((fpOf m (rowOf t j i) + ks m (rowOf t j i)) % 2 ^ 32) := h.rax
  have ck : BinOp.apply .add .W32 (BitVec.ofNat 64 (offs m (rowOf t j i) (ko m (rowOf t j i))))
      (BitVec.ofNat 64 ((fpOf m (rowOf t j i) + ks m (rowOf t j i)) % 2 ^ 32)) =
      BitVec.ofNat 64 (freeCell m (rowOf t j i)) := by
    rw [add32]
    show BitVec.ofNat 64 ((offs m (rowOf t j i) (ko m (rowOf t j i)) + (fpOf m (rowOf t j i) +
      ks m (rowOf t j i)) % 2 ^ 32) % 2 ^ 32) = BitVec.ofNat 64 ((fpOf m (rowOf t j i) +
        offs m (rowOf t j i) (ko m (rowOf t j i)) + ks m (rowOf t j i)) % 2 ^ 32)
    congr 1
    omega
  have hx32 : freeCell m (rowOf t j i) < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have cs := shr16 hx32
  have l116 : (E248 st.data m).load 1 16 8 = BitVec.ofNat 64 (pagesN m) := by
    rw [load_eq (r := 1) rfl (rM.map.of_kept hk) (by decide), rM.word hpre heo hF.frame (by decide)]
    exact wN _ _ _
  have nP : pagesN m < 2 ^ 64 := BitVec.isLt _
  have nQ : freeCell m (rowOf t j i) / 65536 < 2 ^ 64 := by omega_only [hx32]
  have l0232 : (E248 st.data m).load 0 232 8 = BitVec.ofNat 64 (rowOf t j i) := by
    rw [load_eq (r := 0) rfl fm (by decide)]
    exact hB.cf.words (232, BitVec.ofNat 64 (rowOf t j i)) (by simp [wsP])
  ok_split w248_ok with a0 a1 a2 a3 a4 a5 a6 a7
  walk_openWX hp w248 hwf (allWithin_box w248 w248_w (r := 0) (lo := 0) (hi := 384) rfl (by decide) (covG hpre)) h.pc
      hm [hrdi, lx, hrax, ck, cs, l116] [hx32, nP, nQ] as st1 hm1 hc1 hpc1
  all_goals
    have hB1 := hB.keep hpre hb hm1 hwf a6 (by reg_fast [] []) (kreg hm1 a0 (by simp)) (kreg hm1 a0 (by simp))
      (kreg hm1 a0 (by simp)) (kreg hm1 a0 (by simp)) (kreg hm1 a0 (by simp)) (kreg hm1 a0 (by simp))
      (kreg hm1 a0 (by simp))
  · -- past the pages: the zero cell
    have hq : ¬freeCell m (rowOf t j i) / 65536 < pagesN m := by
      leaf_only hc1 [hrdi, lx, hrax, ck, cs, l116] [hx32, nP, nQ]
    refine .done _ (.inl ⟨hpc1, hB1, ?_, (reg_of hm1 a4).trans l0232⟩)
    show st1.data.regs.get64 .rdx = _
    rw [reg_of hm1 a2]
    show UnOp.apply .trunc .W32 (anA "33") = _
    rw [trunc32 (hr.lab "33" (by simp))]
    unfold cellP
    simp only [hq, ↓reduceIte]
  · -- the page
    have hq : freeCell m (rowOf t j i) / 65536 < pagesN m := by
      leaf_only hc1 [hrdi, lx, hrax, ck, cs, l116] [hx32, nP, nQ]
    refine .done _ (.inr ⟨hpc1, hB1, ?_, ?_, (reg_of hm1 a4).trans l0232, hq⟩)
    · show st1.data.regs.get64 .rdi = _
      rw [reg_of hm1 a3]
      show BinOp.apply .shr .W32 (BinOp.apply .add .W32 ((E248 st.data m).load 0 (276 +
        (BinOp.apply .mul .W64 (st.data.regs.get64 .rdi) (BitVec.ofNat 64 4)).toNat) 4)
          (st.data.regs.get64 .rax)) (BitVec.ofNat 64 16) = _
      rw [hrdi, lx, hrax, ck, cs]
    · show st1.data.regs.get64 .rax = _
      rw [reg_of hm1 a1]
      show BinOp.apply .add .W32 ((E248 st.data m).load 0 (276 +
        (BinOp.apply .mul .W64 (st.data.regs.get64 .rdi) (BitVec.ofNat 64 4)).toNat) 4)
          (st.data.regs.get64 .rax) = _
      rw [hrdi, lx, hrax, ck]

end

end X86.Pilot.NC10RowKec1

namespace X86.Pilot.NC10RowKec2

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_10 X86.Pilot.NC10Model X86.Pilot.NC10StageModel
open X86.Pilot.NC10Entry X86.Pilot.NC10StageKit X86.Pilot.NC10StageCols X86.Pilot.NC10RowModel X86.Pilot.NC10RowCuts
open X86.Pilot.NC10RowKit X86.Pilot.NC10RowPre X86.Pilot.NC10RowCall X86.Pilot.NC10RowTab X86.Pilot.NC10Stage2Kit
open X86.Pilot.NC10RowTrace X86.Pilot.NC10RowCnt X86.Pilot.NC10RowDWalks X86.Pilot.NC10RowDKit X86.Pilot.NC10RowDisp
open X86.Pilot.NC10RowRd X86.Pilot.NC10RowKec

section
variable [AllocModel] [XHost]

/-- **`KECCAK`'s page** (255) to its cell. -/
theorem k255W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hb : BPc m) (hr : BPr m) {t j : Nat}
    {c p : BitVec 64} {i : Nat} {st : MachineState} (h : At255 k m t j c p i st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (At264 k m t j c p i) st := by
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
  walk_openWX hp w255 hwf (allWithin_box w255 w255_w (r := 0) (lo := 0) (hi := 384) rfl (by decide) (covG hpre)) h.pc
      hm [] [] as st1 hm1 hc1 hpc1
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

end

end X86.Pilot.NC10RowKec2

namespace X86.Pilot.NC10RowKec2

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_10 X86.Pilot.NC10Model X86.Pilot.NC10StageModel
open X86.Pilot.NC10Entry X86.Pilot.NC10StageKit X86.Pilot.NC10StageCols X86.Pilot.NC10RowModel X86.Pilot.NC10RowCuts
open X86.Pilot.NC10RowKit X86.Pilot.NC10RowPre X86.Pilot.NC10RowCall X86.Pilot.NC10RowTab X86.Pilot.NC10Stage2Kit
open X86.Pilot.NC10RowTrace X86.Pilot.NC10RowCnt X86.Pilot.NC10RowDWalks X86.Pilot.NC10RowDKit X86.Pilot.NC10RowDisp
open X86.Pilot.NC10RowRd X86.Pilot.NC10RowKec

section
variable [AllocModel] [XHost]

/-- **`KECCAK`'s free limb** (264) to `v[FREE]`. -/
theorem k264W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hb : BPc m) (hr : BPr m)
    (hbt : BPt m) {t j : Nat} {c p : BitVec 64} {i : Nat} {st : MachineState} (h : At264 k m t j c p i st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (At272 k m t j c p i) st := by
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
  walk_openWX hp w264 hwf (cov2 w264 w264_w (b1 := vP m p i + BitVec.ofNat 64 (8 * 14)) rfl rfl (covG hpre)
      (covStg hS hc (by rw [de]; omega_only []) (by rw [de]; omega_only [dle]))) h.pc hm [hr14] [hW, nW] as st1 hm1 hc1
          hpc1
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

namespace X86.Pilot.NC10RowKec3

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_10 X86.Pilot.NC10Model X86.Pilot.NC10StageModel
open X86.Pilot.NC10Entry X86.Pilot.NC10StageKit X86.Pilot.NC10StageCols X86.Pilot.NC10RowModel X86.Pilot.NC10RowCuts
open X86.Pilot.NC10RowKit X86.Pilot.NC10RowPre X86.Pilot.NC10RowCall X86.Pilot.NC10RowTab X86.Pilot.NC10Stage2Kit
open X86.Pilot.NC10RowTrace X86.Pilot.NC10RowCnt X86.Pilot.NC10RowDWalks X86.Pilot.NC10RowDKit X86.Pilot.NC10RowDisp
open X86.Pilot.NC10RowRd X86.Pilot.NC10RowKec X86.Pilot.NC10RowKec2 X86.Pilot.NC10RowWalks X86.Pilot.NC10RowJmp2

section
variable [AllocModel] [XHost]

/-- **`KECCAK`'s outputs** (272) to the row's tail. -/
theorem k272W {k : Nat} (hp : Placed code k) (hmc : SpecWX Alloc.Reg (Labels.label "memcpy") Memcpy.Pre Memcpy.Wt
    Memcpy.Post)
    {m : MachineData} (hpre : Pre m) (hb : BPc m) (hr : BPr m) (hal : (rspOf m).toNat % 16 = 8) {t j : Nat}
    {c p : BitVec 64} {i : Nat} {st : MachineState} (h : At272 k m t j c p i st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (At393 k rcv m t j c p i) st := by
  have hB := h.b
  have hF := hB.fix
  have hRn := hB.lt
  have h5 := hB.tab
  have ht : InT m t := ⟨hF.lo, hF.hi⟩
  obtain ⟨g1, g2, g3⟩ := geoN hpre
  have hW : widthOf m = 67 := by rw [hr.width, h5]; rfl
  have hk := hB.cf.kept
  have fm : Mapped st.data.dmem (G m) 392 := (frame_ok hpre).1.of_kept hk
  have hwf : (E272 k st.data m).WF := by env_with [⟨fm, (frame_ok hpre).2⟩] [g2]
  have hm : Match (E272 k st.data m) S272 st.data := by match_with using [S272] [hF.rsp] [g2]
  have hr14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (widthOf m) := hB.r14
  have hr8 : st.data.regs.get64 .r8 = BitVec.ofNat 64 (rowOf t j i) := h.r8
  have hout := hr.outLen h5 _ hRn
  have l192 : (E272 k st.data m).load 0 192 8 = BitVec.ofNat 64 (outN m) := by
    rw [load_eq (r := 0) rfl fm (by decide)]
    exact (hB.cf.words (192, cw m 40) (by simp [wsP, wsW, wsJ, wsS, wsT, wsE])).trans
      ((BitVec.ofNat_toNat _ _).trans (BitVec.setWidth_eq _)).symm
  have l184 : (E272 k st.data m).load 0 184 8 = cw m 32 := by
    rw [load_eq (r := 0) rfl fm (by decide)]
    exact hB.cf.words (184, cw m 32) (by simp [wsP, wsW, wsJ, wsS, wsT, wsE])
  have nW : widthOf m < 2 ^ 64 := by omega
  have nO : outN m < 2 ^ 64 := BitVec.isLt _
  have nR : rowOf t j i < 2 ^ 64 := by omega
  ok_split w272_ok with a0 a1 a2 a3 a4 a5 a6 a7
  walk_openWX hp w272 hwf (allWithin_box w272 w272_w (r := 0) (lo := 0) (hi := 384) rfl (by decide) (covG hpre)) h.pc
      hm [hr14, hr8, l192] [hW, nW, hout, nO, nR] as st1 hm1 hc1 hpc1
  have hf0 : SameOutside st.data.dmem st1.data.dmem (InRange (G m) 384) := by
    frame_only [hm1.sameOutside_within hwf a6] [g2]
  have hcf1 := CallFrame.walk1 hB.cf hm1 hwf a6 (r := 0) rfl rfl rfl
  have ha := hr.outs.sub (o := 200 * rowOf t j i) (w := 8 * 25) (by unfold outN at hout ⊢; omega) (by decide)
  refine mc_slotsW hmc hpre hb hal hF hf0 (hm1.kept hwf) hcf1 (wsP_off m t c p j i) hpc1 (by reg_fast [] [])
    (k0 := 15) (n := 25) (by omega) (by omega) ha ?_ ?_ ?_ fun st3 hpc3 hsp3 hcs3 hcf3 hF3 hf3 hv3 => ?_
  · rw [reg_of hm1 a3]
    show BinOp.apply .add .W64 (st.data.regs.get64 .r13) (BitVec.ofNat 64 120) = _
    rw [show st.data.regs.get64 .r13 = vP m p i from hB.r13]
    simp only [BinOp.apply, low_W64, ext_W64]
  · rw [reg_of hm1 a2]
    show BinOp.apply .add .W64 ((E272 k st.data m).load 0 184 8) (BinOp.apply .mul .W64 (st.data.regs.get64 .r8)
      (BitVec.ofNat 64 200)) = _
    rw [l184, hr8, mulN, Nat.mul_comm (rowOf t j i) 200]
    simp only [BinOp.apply, low_W64, ext_W64]
  · rw [reg_of hm1 a1]
    rfl
  -- after the copy
  have hk3 := hcf3.kept
  have hwf3 : (EG st3.data m).WF := by env_with [⟨(frame_ok hpre).1.of_kept hk3, (frame_ok hpre).2⟩] [g2]
  have hm3 : Match (EG st3.data m) S282 st3.data := by match_with using [S282] [hF3.rsp] [g2]
  have hpc3' : st3.pc = Host.addrOf (k + 282) := hpc3
  ok_split w282_ok with r0 r1 r2 r3 r4
  walk_openWX hp w282 hwf3 (allWithin_box w282 w282_w (r := 0) (lo := 0) (hi := 384) rfl (by decide) (covG hpre)) hpc3'
      hm3 [] [] as st4 hm4 hc4 hpc4
  have hd4 : st4.data.dmem = st3.data.dmem := hm4.dmem_eq hwf3 r3
  have hF4 := hF3.slots hpre hb (k0 := 0) (n := 0) (by omega) (fun _ _ => by rw [hd4])
    (fun q hq => by rw [hd4]; exact hq) (by reg_fast [] [])
  obtain ⟨sf, sout, -, so, cs, cn⟩ := slot_kec
  have hs0 : SlotsW rcv m (rowOf t j i) (vP m p i) (fun k' => k' < 15 ∨ 40 ≤ k') st.data.dmem := fun k' hkw hk' => by
    by_cases h14 : k' = 14
    · subst h14; exact h.s14
    · refine hB.vals k' hkw ?_
      rw [h5, so, cs, cn]
      omega
  have hs0' := SlotsW.keepW hpre hF hb (k0 := 15) (n := 25) (by omega) hf3 (fun k' hk' => hk') hs0
  have hs : SlotsW rcv m (rowOf t j i) (vP m p i) (fun _ => True) st4.data.dmem := fun k' hkw _ => by
    rw [hd4]
    by_cases hk' : k' < 15 ∨ 40 ≤ k'
    · exact hs0' k' hkw hk'
    · obtain ⟨q, rfl⟩ : ∃ q, k' = 15 + q := ⟨k' - 15, by omega⟩
      rw [hv3 q (by omega), rcv_row hRn, h5, sout q (by omega), ← add_ofNat_add]
      rfl
  refine .done _ ⟨hpc4, hF4, (reg_of hm4 r2).trans ?_, ?_, ?_, ?_, ?_,
    cf_wsW (CallFrame.walk1 hcf3 hm4 hwf3 (lim := []) (by simp only [writesWithin, r3, List.all_nil]) (r := 0) rfl rfl
      rfl), staged_next hb ht hF4.stgd hs⟩
  · show (EG st3.data m).load 0 40 8 = _
    rw [load_eq (r := 0) rfl ((frame_ok hpre).1.of_kept hk3) (by decide)]
    exact hcf3.words (40, BitVec.ofNat 64 (sl m t j - i)) (by simp [wsP])
  · exact (kreg hm4 r0 (by simp)).trans ((hcs3 .r13 rfl).trans ((kreg hm1 a0 (by simp)).trans hB.r13))
  · exact (kreg hm4 r0 (by simp)).trans ((hcs3 .r14 rfl).trans ((kreg hm1 a0 (by simp)).trans hB.r14))
  · exact (kreg hm4 r0 (by simp)).trans ((hcs3 .rbx rfl).trans ((kreg hm1 a0 (by simp)).trans hB.rbx))
  · exact (kreg hm4 r0 (by simp)).trans ((hcs3 .rbp rfl).trans ((kreg hm1 a0 (by simp)).trans hB.rbp))

end

end X86.Pilot.NC10RowKec3

end
