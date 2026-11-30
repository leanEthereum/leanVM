module

public import X86.Pilot.NC10RowKec

/-!
# `New_call_10`'s row: `KECCAK`'s tables (`w232`) and its cell's page (`w248`)
-/

namespace X86.Pilot.NC10RowKec1

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_10 X86.Pilot.NC10Model X86.Pilot.NC10StageModel
open X86.Pilot.NC10Entry X86.Pilot.NC10StageKit X86.Pilot.NC10StageCols X86.Pilot.NC10RowModel X86.Pilot.NC10RowCuts
open X86.Pilot.NC10RowKit X86.Pilot.NC10RowPre X86.Pilot.NC10RowCall X86.Pilot.NC10RowTab X86.Pilot.NC10Stage2Kit
open X86.Pilot.NC10RowTrace X86.Pilot.NC10RowCnt X86.Pilot.NC10RowDWalks X86.Pilot.NC10RowDKit X86.Pilot.NC10RowDisp
open X86.Pilot.NC10RowRd X86.Pilot.NC10RowKec

@[expose] public section

theorem acomm (A : BitVec 64) (x y : Nat) :
    BitVec.ofNat 64 x + (A + BitVec.ofNat 64 y) = A + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.ofNat_add]
  ac_rfl

variable [AllocModel] [XHost]

section
variable {m : MachineData} (hpre : Pre m) (hb : BPc m) (hr : BPr m) (hbt : BPt m) {k t j : Nat} {c p : BitVec 64}
  {i : Nat} {st : MachineState} (h : At232 k rcv m t j c p i st)
include hpre hb hr hbt h

/-- **`KECCAK`'s tables** (232): to 248. -/
theorem k232 (hp : Placed code k) : Eventually (stepX) (At248 k m t j c p i) st := by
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
  walk_open hp w232 hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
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

/-- The page lookup's environment: the frame, `mem`. -/
abbrev E248 (d m : MachineData) : Env := Env.ofMachine d [(G m, 392), (fw m 8, 24)] (fun _ => 0) 0

section
variable {m : MachineData} (hpre : Pre m) (hb : BPc m) (hr : BPr m) {k t j : Nat} {c p : BitVec 64}
  {i : Nat} {st : MachineState} (h : At248 k m t j c p i st)
include hpre hb hr h

/-- **`KECCAK`'s cell** (248): its page, or the zero cell past the pages. -/
theorem k248 (hp : Placed code k) :
    Eventually (stepX) (fun st' => At264 k m t j c p i st' ∨ At255 k m t j c p i st') st := by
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
  walk_open hp w248 hwf h.pc hm [hrdi, lx, hrax, ck, cs, l116] [hx32, nP, nQ] as st1 hm1 hc1 hpc1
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

end

end X86.Pilot.NC10RowKec1
