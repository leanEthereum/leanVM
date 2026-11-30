module

public import X86.Cfg.SpecWNC10StageA

/-!
# `FillCtx::fill`'s pool task, every step's writes confined: the column rows and one stage

The pilot's `s440` (a column's slot, `covCol`) and the stage's loops over `wstepX Alloc.Reg (Wt m)`, given one row
(`RowOkW`).
-/

@[expose] public section

namespace X86.Pilot.NC10Stage2Col

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_10 X86.Pilot.NC10Model X86.Pilot.NC10StageModel
open X86.Pilot.NC10Entry X86.Pilot.NC10StageKit X86.Pilot.NC10StageWalks X86.Pilot.NC10StageCols
open X86.Pilot.NC10Stage2Kit

section
variable [AllocModel] [XHost]

/-- **A turn of a column's rows loop** (440): the next row, the next column, the next stage or the tail. -/
theorem s440W {k : Nat} (hp : Placed code k) {cv : Cv} {m : MachineData} (hpre : Pre m) (hb : BPc m) {t j : Nat}
    {c p : BitVec 64} {q i : Nat} {st : MachineState} (h : At440 k cv m t j c p q i st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => At440 k cv m t j c p q (i + 1) st' ∨ At414 k cv m t j c p (q + 1)
        st' ∨
      At86 k cv m t (j + 1) c p st' ∨ At464 k cv m t c p st') st := by
  have hB := h.base
  have ht : InT m t := ⟨hB.lo, hB.hi⟩
  obtain ⟨g1, g2, g3⟩ := geoN hpre
  obtain ⟨sl1, sl2, sl3⟩ := sl_le hB.jlt
  have hw0 := hb.wPos
  have wb := hpre.wBig
  have hnq := h.qlt
  have hil := h.ilt
  have hjl := hB.jlt
  have hnW := hb.nchW t ht
  have hcl := hpre.colLen t ht q hnq
  have hci : 64 * j + i < colN m t q := by omega
  have hk := h.cf.kept
  have fm : Mapped st.data.dmem (G m) 392 := (frame_ok hpre).1.of_kept hk
  have fn := (frame_ok hpre).2
  have hS := hB.stg
  have hc0 := stg_c hS hw0
  obtain ⟨-, pN, pM, -, -, -⟩ := hS.blk hc0
  have cg := hS.ge
  have pN' := pN
  unfold NoWrap at pN'
  have hwi : widthOf m * (i + 1) ≤ widthOf m * 64 := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_add (widthOf m) i 1, Nat.mul_one] at hwi
  have es : (sA m p i q).toNat = p.toNat + 8 * (widthOf m * i + q) := toNat_add_ofNat _ _ (by omega)
  have sM : Mapped st.data.dmem (sA m p i q) 8 := mapped_sub pM pN (by rw [es]; omega) (by rw [es]; omega)
  have sNw : NoWrap (sA m p i q) 8 := by unfold NoWrap; rw [es]; omega
  obtain ⟨ec0, nc⟩ := col_nat hpre ht hnq hci
  have ec : (cA m t q j i).toNat = (colP m t q).toNat + 8 * (64 * j + i) := ec0
  have cM : Mapped st.data.dmem (cA m t q j i) 8 :=
    mapped_sub ((hpre.colMap t ht q hnq).of_kept hk) (hpre.colNw t ht q hnq) (by rw [ec]; omega) (by rw [ec]; omega)
  have cNw := cnw hpre ht hnq hci
  have aSG := stg_apart hS hc0 (frame_ok hpre).1 (by decide)
  have aSC := stg_apart hS hc0 (hpre.colMap t ht q hnq) (by omega)
  have aCGa : Apart (cA m t q j i) 8 (G m) 392 := col_g hpre ht hnq hci
  have aCG := aCGa
  unfold Apart at aSG aSC aCG
  have hwf : (E440 st.data m t q j i p).WF := by
    env_with [⟨fm, fn⟩, ⟨sM, sNw⟩, ⟨cM, cNw⟩] [g2, es, ec, nc, pN', aSG, aSC, aCG, hwi, cg, hci, hnq, hnW]
  have hrbx : st.data.regs.get64 .rbx = sA m p i q := h.rbx
  have hr10 : st.data.regs.get64 .r10 = colP m t q + BitVec.ofNat 64 (512 * j) := h.r10
  have hr14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 i := h.r14
  have hm : Match (E440 st.data m t q j i p) S440 st.data := by
    match_with using [S440] [hB.rsp, hrbx] [g2]
    show BinOp.apply .add .W64 (st.data.regs.get64 .r10) (BinOp.apply .mul .W64 (st.data.regs.get64 .r14)
      (BitVec.ofNat 64 8)) = cA m t q j i + BitVec.ofInt 64 0
    rw [hr10, hr14, mulN, show (BitVec.ofInt 64 0 : BitVec 64) = BitVec.ofNat 64 0 from rfl, BitVec.add_zero]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 512 * j + i * 8 = 8 * (64 * j + i) by omega]
  have hw := h.cf.words
  have hL : ∀ o, o + 8 ≤ 392 → (E440 st.data m t q j i p).load 0 o 8 = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq rfl fm ho
  have l96 : (E440 st.data m t q j i p).load 0 96 8 = BitVec.ofNat 64 (j + 1) := by
    rw [hL 96 (by decide)]
    exact hw (96, BitVec.ofNat 64 (j + 1)) (by simp [wsC])
  have l176 : (E440 st.data m t q j i p).load 0 176 8 = BitVec.ofNat 64 (nst m t) := by
    rw [hL 176 (by decide)]
    exact hw (176, BitVec.ofNat 64 (nst m t)) (by simp [wsJ, wsS])
  have l64 : (E440 st.data m t q j i p).load 0 64 8 = BitVec.ofNat 64 (64 * j) := by
    rw [hL 64 (by decide)]
    exact hw (64, BitVec.ofNat 64 (64 * j)) (by simp [wsC])
  have l80 : (E440 st.data m t q j i p).load 0 80 8 = BitVec.ofNat 64 (16384 * t + 256 * j) := by
    rw [hL 80 (by decide)]
    exact hw (80, BitVec.ofNat 64 (16384 * t + 256 * j)) (by simp [wsJ])
  have l112 : (E440 st.data m t q j i p).load 0 112 8 = BitVec.ofNat 64 (512 * j) := by
    rw [hL 112 (by decide)]
    exact hw (112, BitVec.ofNat 64 (512 * j)) (by simp [wsJ])
  have hval : (E440 st.data m t q j i p).load 1 0 8 = cv m (4096 * t + 64 * j + i) q := by
    rw [load_eq (r := 1) rfl sM (by decide), BitVec.add_zero]
    exact h.stgd i hil q hnq
  have cL := hb.chLt t ht
  have hlen : lenOf m t < 2 ^ 64 := BitVec.isLt _
  have hns : nst m t ≤ lenOf m t := by unfold nst at hjl ⊢; omega
  have hrax : st.data.regs.get64 .rax = BitVec.ofNat 64 (sl m t j) := h.rax
  have hrdi : st.data.regs.get64 .rdi = BitVec.ofNat 64 q := h.rdi
  have hrdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 (8 * widthOf m) := h.rdx
  have hrsi : st.data.regs.get64 .rsi = p + BitVec.ofNat 64 (8 * q) := h.rsi
  have hr8 : st.data.regs.get64 .r8 = chP m t + BitVec.ofNat 64 (16 * q) := h.r8
  have hr9 : st.data.regs.get64 .r9 = BitVec.ofNat 64 (widthOf m) := h.r9
  have hr11 : st.data.regs.get64 .r11 = BitVec.ofNat 64 (64 * widthOf m - widthOf m * i) := h.r11
  have hr8n : st.data.regs.get64 .r8 = BitVec.ofNat 64 ((chP m t).toNat + 16 * q) := hr8.trans (ofN _ _ (by omega))
  have hrbpn : st.data.regs.get64 .rbp = BitVec.ofNat 64 ((chP m t).toNat + 16 * nch m t) :=
    hB.rbp.trans (ofN _ _ cL)
  have hc15 : c15.eval (E440 st.data m t q j i p) = BitVec.ofNat 64 (widthOf m) := by
    have hcn : (SBool.cmp .ult .W64 (.reg .r11) (.reg .r9)).eval (E440 st.data m t q j i p) = false := by
      show CmpOp.apply .ult .W64 (st.data.regs.get64 .r11) (st.data.regs.get64 .r9) = false
      rw [hr11, hr9, ultN, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
      exact decide_eq_false (by omega)
    show (if (!(SBool.cmp .ult .W64 (.reg .r11) (.reg .r9)).eval (E440 st.data m t q j i p)) = true then
      st.data.regs.get64 .r9 else st.data.regs.get64 .r11) = _
    rw [hcn]
    exact hr9
  have hlt15 : (SBool.cmp .ult .W64 (.reg .rdi) c15).eval (E440 st.data m t q j i p) = true := by
    show CmpOp.apply .ult .W64 (st.data.regs.get64 .rdi) (c15.eval (E440 st.data m t q j i p)) = true
    rw [hrdi, hc15, ultN, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    exact decide_eq_true (by omega)
  have hsk : ∀ x, X2 m t q j i x → (m.dmem.get? x).isSome := fun _ hx => x2_some hpre ht hnq hci hx
  ok_split w440_ok with a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 b6 b7 b8 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12
    d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14
  have fin3 : ∀ {st1 : MachineState}, Match (E440 st.data m t q j i p) w440.S3 st1.data → i + 1 = sl m t j →
      q + 1 = nch m t → Base cv m t j c p st1 ∧ CallFrame m (G m) (wsJ m t c p (j + 1)) st1.data ∧
      DoneR cv m t (64 * j + sl m t j) st1.data.dmem ∧ rspOf st1.data = G m + BitVec.ofNat 64 8 ∧
      reg st1.data .rax = BitVec.ofNat 64 (j + 1) ∧ reg st1.data .r12 = BitVec.ofNat 64 t ∧
      reg st1.data .r13 = widthP m := fun {st1} hm1 hi1 hq1 => by
    have hf : SameOutside st.data.dmem st1.data.dmem (X2 m t q j i) := by
      frame_only [hm1.sameOutside_within hwf d13] [ec, ec0, nc, g2, hci] using [X2, exists_eq', true_and]
    have hnew : word st1.data.dmem (cA m t q j i) = cv m (4096 * t + 64 * j + i) q := by
      have e := hm1.word hwf (r := 2) (sz := 8) (by rw [d14]; rfl) rfl (o := 0) (by decide)
      rw [BitVec.add_zero, d12] at e
      exact e.trans hval
    have hsp : rspOf st1.data = G m + BitVec.ofNat 64 8 := by reg_fast [] []
    have hB1 := hB.col hpre hb hnq hil hf (hm1.kept hwf) hsp ((kreg hm1 d0 (by simp)).trans hB.rbp)
    have h0 : CallFrame m (G m) (wsS m t c p ++ [(88, p), (16, BitVec.ofNat 64 (64 * widthOf m))] ++ wsC m t j)
        st.data := ⟨WordsAt.sub h.cf.words fun x hx => by
          simp only [wsJ, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
          rcases hx with (hx | hx | hx) | hx
          · exact .inl (.inl hx)
          · exact .inl (.inr (.inl hx))
          · exact .inl (.inr (.inr (.inl hx)))
          · exact .inr hx, h.cf.df, hk⟩
    have h1 := CallFrame.walkA h0 hm1 hwf d13 (r := 0) rfl rfl
      (by simp only [AllOf]; exact ⟨.inl trivial, .inl trivial, .inr aCGa, trivial⟩)
    have w80 : word st1.data.dmem (G m + BitVec.ofNat 64 80) = BitVec.ofNat 64 (16384 * t + 256 * (j + 1)) := by
      rw [hm1.word hwf (r := 0) (sz := 392) (by rw [d14]; rfl) rfl (by decide), d11]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 256) ((E440 st.data m t q j i p).load 0 80 8) = _
      rw [l80, addN, show 256 + (16384 * t + 256 * j) = 16384 * t + 256 * (j + 1) by omega]
    have w112 : word st1.data.dmem (G m + BitVec.ofNat 64 112) = BitVec.ofNat 64 (512 * (j + 1)) := by
      rw [hm1.word hwf (r := 0) (sz := 392) (by rw [d14]; rfl) rfl (by decide), d10]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 512) ((E440 st.data m t q j i p).load 0 112 8) = _
      rw [l112, addN, show 512 + 512 * j = 512 * (j + 1) by omega]
    have hcf : CallFrame m (G m) (wsJ m t c p (j + 1)) st1.data :=
      ⟨WordsAt.sub (WordsAt.append h1.words (t₂ := [(80, BitVec.ofNat 64 (16384 * t + 256 * (j + 1))),
          (112, BitVec.ofNat 64 (512 * (j + 1)))]) fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact w80
          · exact w112) fun x hx => by
        simp only [wsJ, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
        rcases hx with hx | hx | hx | hx | hx
        · exact .inl (.inl (.inl hx))
        · exact .inl (.inl (.inr (.inl hx)))
        · exact .inl (.inl (.inr (.inr hx)))
        · exact .inr (.inl hx)
        · exact .inr (.inr hx), h1.df, h1.kept⟩
    have hci1 := coli_col hpre hb ht hjl hnq hil hf h.coli hnew
    rw [hi1] at hci1
    have hcols := cols_succ (cols_col hpre hb ht hjl hnq hil hf h.cols) hci1
    rw [hq1] at hcols
    exact ⟨hB1, hcf, done_of_cols hB1.cur hcols, hsp,
      by show st1.data.regs.get64 .rax = _; rw [reg_of hm1 d1]; exact l96,
      (kreg hm1 d0 (by simp)).trans h.r12, (kreg hm1 d0 (by simp)).trans h.r13⟩
  walk_openWX hp w440 hwf (cov2 w440 w440_w (b1 := cA m t q j i) rfl rfl (covG hpre)
      (covCol hpre ht hnq (by rw [ec]; omega_only []) (by rw [ec]; omega_only [hci]))) h.pc hm [hrax, hr14, hrdi, hr8n,
          hrbpn, l96, l176]
    [sl2, sl3, hil, hnq, hnW, wb, cL, hlen, hns, hjl] as st1 hm1 hc1 hpc1
  · exact absurd (show (SBool.not (SBool.cmp .ult .W64 (.reg .rdi) c15)).eval (E440 st.data m t q j i p) = true
      from hc1.1) (by show (!(SBool.cmp .ult .W64 (.reg .rdi) c15).eval (E440 st.data m t q j i p)) ≠ true
                      rw [hlt15]; decide)
  · -- the next row
    have hi1 : i + 1 < sl m t j := by
      leaf_only hc1 [hrax, hr14, hr8n, hrbpn, l96, l176, hrdi, hr11, hr9]
        [sl2, sl3, hil, hnq, hnW, wb, cL, hlen, hns, hjl]
    have hf : SameOutside st.data.dmem st1.data.dmem (X2 m t q j i) := by
      frame_only [hm1.sameOutside_within hwf b7] [ec, ec0, nc, g2, hci] using [X2, exists_eq', true_and]
    have hnew : word st1.data.dmem (cA m t q j i) = cv m (4096 * t + 64 * j + i) q := by
      have e := hm1.word hwf (r := 2) (sz := 8) (by rw [b8]; rfl) rfl (o := 0) (by decide)
      rw [BitVec.add_zero, b6] at e
      exact e.trans hval
    have hcf : CallFrame m (G m) (wsJ m t c p j ++ wsC m t j) st1.data :=
      CallFrame.walkA h.cf hm1 hwf b7 (r := 0) rfl rfl (by simp only [AllOf]; exact ⟨.inr aCGa, trivial⟩)
    have hB1 := hB.col hpre hb hnq hil hf (hm1.kept hwf) (by reg_fast [] []) ((kreg hm1 b0 (by simp)).trans hB.rbp)
    refine .done _ (.inl ⟨hpc1, hB1, hnq, hi1, (kreg hm1 b0 (by simp)).trans h.rax,
      (kreg hm1 b0 (by simp)).trans h.rcx, ?_, (kreg hm1 b0 (by simp)).trans h.rdx,
      (kreg hm1 b0 (by simp)).trans h.rsi, (kreg hm1 b0 (by simp)).trans h.rdi, (kreg hm1 b0 (by simp)).trans h.r8,
      (kreg hm1 b0 (by simp)).trans h.r9, (kreg hm1 b0 (by simp)).trans h.r10, ?_,
      (kreg hm1 b0 (by simp)).trans h.r12, (kreg hm1 b0 (by simp)).trans h.r13, ?_, hcf,
      Staged.keep hb ht hS sl3 hsk hf h.stgd, cols_col hpre hb ht hjl hnq hil hf h.cols,
      coli_col hpre hb ht hjl hnq hil hf h.coli hnew⟩)
    · show st1.data.regs.get64 .rbx = _
      rw [reg_of hm1 b1]
      show BinOp.apply .add .W64 (st.data.regs.get64 .rdx) (st.data.regs.get64 .rbx) = _
      rw [hrdx, hrbx]
      exact addP p (by rw [Nat.mul_add (widthOf m) i 1]; omega)
    · show st1.data.regs.get64 .r11 = _
      rw [reg_of hm1 b3]
      show BinOp.apply .sub .W64 (st.data.regs.get64 .r11) (st.data.regs.get64 .r9) = _
      rw [hr11, hr9, subN (by omega), Nat.mul_add (widthOf m) i 1, Nat.mul_one, Nat.sub_add_eq]
    · show st1.data.regs.get64 .r14 = _
      rw [reg_of hm1 b4]
      show BinOp.apply .add .W64 (st.data.regs.get64 .r14) (BitVec.ofNat 64 1) = _
      rw [hr14, addN]
  · -- the next column
    have hi1 : i + 1 = sl m t j := by
      leaf_only hc1 [hrax, hr14, hr8n, hrbpn, l96, l176, hrdi, hr11, hr9]
        [sl2, sl3, hil, hnq, hnW, wb, cL, hlen, hns, hjl]
    have hq1 : q + 1 < nch m t := by
      leaf_only hc1 [hrax, hr14, hr8n, hrbpn, l96, l176, hrdi, hr11, hr9]
        [sl2, sl3, hil, hnq, hnW, wb, cL, hlen, hns, hjl]
    have hf : SameOutside st.data.dmem st1.data.dmem (X2 m t q j i) := by
      frame_only [hm1.sameOutside_within hwf c11] [ec, ec0, nc, g2, hci] using [X2, exists_eq', true_and]
    have hnew : word st1.data.dmem (cA m t q j i) = cv m (4096 * t + 64 * j + i) q := by
      have e := hm1.word hwf (r := 2) (sz := 8) (by rw [c12]; rfl) rfl (o := 0) (by decide)
      rw [BitVec.add_zero, c10] at e
      exact e.trans hval
    have hcf : CallFrame m (G m) (wsJ m t c p j ++ wsC m t j) st1.data :=
      CallFrame.walkA h.cf hm1 hwf c11 (r := 0) rfl rfl (by simp only [AllOf]; exact ⟨.inr aCGa, trivial⟩)
    have hB1 := hB.col hpre hb hnq hil hf (hm1.kept hwf) (by reg_fast [] []) ((kreg hm1 c0 (by simp)).trans hB.rbp)
    have hci1 := coli_col hpre hb ht hjl hnq hil hf h.coli hnew
    rw [hi1] at hci1
    refine .done _ (.inr (.inl ⟨hpc1, hB1, hq1, ?_, (kreg hm1 c0 (by simp)).trans h.rcx, ?_, ?_, ?_,
      (kreg hm1 c0 (by simp)).trans h.r12, (kreg hm1 c0 (by simp)).trans h.r13, hcf,
      Staged.keep hb ht hS sl3 hsk hf h.stgd, cols_succ (cols_col hpre hb ht hjl hnq hil hf h.cols) hci1⟩))
    · show st1.data.regs.get64 .rax = _
      rw [reg_of hm1 c1]
      exact l64
    · show st1.data.regs.get64 .rsi = _
      rw [reg_of hm1 c3]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (st.data.regs.get64 .rsi) = _
      rw [hrsi]
      exact addP p (by omega)
    · show st1.data.regs.get64 .rdi = _
      rw [reg_of hm1 c4]
      show BinOp.apply .add .W64 (st.data.regs.get64 .rdi) (BitVec.ofNat 64 1) = _
      rw [hrdi, addN]
    · show st1.data.regs.get64 .r8 = _
      rw [reg_of hm1 c6]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (st.data.regs.get64 .r8) = _
      rw [hr8]
      exact addP _ (by omega)
  · -- the next stage
    have hi1 : i + 1 = sl m t j := by
      leaf_only hc1 [hrax, hr14, hr8n, hrbpn, l96, l176, hrdi, hr11, hr9]
        [sl2, sl3, hil, hnq, hnW, wb, cL, hlen, hns, hjl]
    have hq1 : q + 1 = nch m t := by
      leaf_only hc1 [hrax, hr14, hr8n, hrbpn, l96, l176, hrdi, hr11, hr9]
        [sl2, sl3, hil, hnq, hnW, wb, cL, hlen, hns, hjl]
    have hj1 : j + 1 < nst m t := by
      leaf_only hc1 [hrax, hr14, hr8n, hrbpn, l96, l176, hrdi, hr11, hr9]
        [sl2, sl3, hil, hnq, hnW, wb, cL, hlen, hns, hjl]
    obtain ⟨hB1, hcf, hdn, hsp, hax, h12, h13⟩ := fin3 hm1 hi1 hq1
    exact .done _ (.inr (.inr (.inl ⟨hpc1, hB1.lo, hB1.hi, hj1, hsp, hax, h12, h13, hB1.rbp, hB1.stg, hcf,
      hB1.frame, hB1.done, done_mono hdn fun i' h1 h2 => by unfold sl; omega⟩)))
  · -- the task's tail
    have hi1 : i + 1 = sl m t j := by
      leaf_only hc1 [hrax, hr14, hr8n, hrbpn, l96, l176, hrdi, hr11, hr9]
        [sl2, sl3, hil, hnq, hnW, wb, cL, hlen, hns, hjl]
    have hq1 : q + 1 = nch m t := by
      leaf_only hc1 [hrax, hr14, hr8n, hrbpn, l96, l176, hrdi, hr11, hr9]
        [sl2, sl3, hil, hnq, hnW, wb, cL, hlen, hns, hjl]
    have hj1 : j + 1 = nst m t := by
      leaf_only hc1 [hrax, hr14, hr8n, hrbpn, l96, l176, hrdi, hr11, hr9]
        [sl2, sl3, hil, hnq, hnW, wb, cL, hlen, hns, hjl]
    obtain ⟨hB1, hcf, hdn, hsp, -, h12, h13⟩ := fin3 hm1 hi1 hq1
    refine .done _ (.inr (.inr (.inr ⟨hpc1, hB1.lo, hB1.hi, hsp, h12, h13, hB1.stg,
      ⟨WordsAt.sub hcf.words fun x hx => List.mem_append_left _ hx, hcf.df, hcf.kept⟩, hB1.frame,
      fun t' h1 h2 => ?_⟩)))
    rcases Nat.lt_or_ge t' t with h' | h'
    · exact hB1.done t' h1 h'
    · obtain rfl : t' = t := by omega
      exact done_mono hdn fun i' _ h => by unfold sl; unfold nst at hj1; omega

end

end X86.Pilot.NC10Stage2Col

namespace X86.Pilot.NC10Stage2

open X86.Sym X86.Alloc X86.AllocModel X86.Code.F.New_call_10 X86.Pilot.NC10Model X86.Pilot.NC10StageModel
open X86.Pilot.NC10StageCols X86.Pilot.NC10StageCol X86.Pilot.NC10Stage2Col X86.Pilot.NC10Stage2Head

section
variable [AllocModel] [XHost]

/-- **The rows loop**: from row `i`'s head to the rows' end. -/
theorem rowsW {k : Nat} {cv : Cv} {BP : MachineData → Prop} (hrow : RowOkW k cv BP) {m : MachineData} (hpre : Pre m)
    (hbp : BP m) {t j : Nat} {c p : BitVec 64} {i : Nat} {st : MachineState} (h : At116 k cv m t j c p i st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (At404 k cv m t j c p) st :=
  Sym.loop (tr := wstepX Alloc.Reg (Wt m)) (Q := At404 k cv m t j c p) (fun n st => ∃ i, At116 k cv m t j c p i st ∧ n
      = sl m t j - i)
    (fun _ st ⟨i, hI, hn⟩ => Eventually.monoWX (hrow m hpre hbp t j c p i st hI) fun _ h => h.elim
      (fun hI' => .inr ⟨sl m t j - (i + 1), by have := hI.ilt; omega, i + 1, hI', rfl⟩) .inl)
    ⟨i, h, rfl⟩

/-- **A column's rows loop**: from row `i` to the next column's head, the next stage's head or the tail. -/
theorem colRowsW {k : Nat} (hp : Placed code k) {cv : Cv} {m : MachineData} (hpre : Pre m) (hb : BPc m) {t j : Nat}
    {c p : BitVec 64} {q i : Nat} {st : MachineState} (h : At440 k cv m t j c p q i st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => At414 k cv m t j c p (q + 1) st' ∨ At86 k cv m t (j + 1) c p st' ∨
      At464 k cv m t c p st') st :=
  Sym.loop (fun n st => ∃ i, At440 k cv m t j c p q i st ∧ n = sl m t j - i)
    (fun _ st ⟨i, hI, hn⟩ => Eventually.monoWX (s440W hp hpre hb hI) fun _ h => h.elim
      (fun hI' => .inr ⟨sl m t j - (i + 1), by have := hI.ilt; omega, i + 1, hI', rfl⟩) .inl)
    ⟨i, h, rfl⟩

/-- **The column loop**: from column `q`'s head to the next stage's head or the tail. -/
theorem colsW {k : Nat} (hp : Placed code k) {cv : Cv} {m : MachineData} (hpre : Pre m) (hb : BPc m) {t j : Nat}
    {c p : BitVec 64} {q : Nat} {st : MachineState} (h : At414 k cv m t j c p q st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => At86 k cv m t (j + 1) c p st' ∨ At464 k cv m t c p st') st :=
  Sym.loop (fun n st => ∃ q, At414 k cv m t j c p q st ∧ n = nch m t - q)
    (fun _ st ⟨q, hQ, hn⟩ => Eventually.bindWX (s414W hp hpre hb hQ) fun _ h1 =>
      Eventually.monoWX (colRowsW hp hpre hb h1) fun _ h => h.elim
        (fun hQ' => .inr ⟨nch m t - (q + 1), by have := hQ.qlt; omega, q + 1, hQ', rfl⟩) .inl)
    ⟨q, h, rfl⟩

/-- **One stage**, given one row: `StageOk` for any row model `cv` whose precondition `BP` gives `BPc`. -/
theorem stageOkW {k : Nat} (hp : Placed code k) {cv : Cv} {BP : MachineData → Prop} (hc : ∀ m, BP m → BPc m)
    (hrow : RowOkW k cv BP) : StageOkW k cv BP := fun m hpre hbp _ _ _ _ _ h =>
  Eventually.bindWX (s86W hp hpre (hc m hbp) h) fun _ h1 =>
    Eventually.bindWX (rowsW hrow hpre hbp h1) fun _ h2 =>
      Eventually.bindWX (s404W hp hpre (hc m hbp) h2) fun _ h3 => colsW hp hpre (hc m hbp) h3

end

end X86.Pilot.NC10Stage2

end
