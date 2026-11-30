module

public import X86.Cfg.SpecWNC10Kit
public import X86.Cfg.SpecWNC10Walks

/-!
# `FillCtx::fill`'s pool task, every step's writes confined: a stage's head and a column's head

The pilot's `s86`, `s404`, `s414` over `wstepX Alloc.Reg (Wt m)`: each walk writes the frame.
-/

@[expose] public section

namespace X86.Pilot.NC10Stage2Head

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_10 X86.Pilot.NC10Model X86.Pilot.NC10StageModel
open X86.Pilot.NC10Entry X86.Pilot.NC10StageKit X86.Pilot.NC10StageWalks X86.Pilot.NC10StageCols
open X86.Pilot.NC10Stage2Kit X86.Pilot.NC10Stage2Col

section
variable [AllocModel] [XHost]

/-- **The stage head** (86) to its first row's head. -/
theorem s86W {k : Nat} (hp : Placed code k) {cv : Cv} {m : MachineData} (hpre : Pre m) (hb : BPc m) {t j : Nat}
    {c p : BitVec 64} {st : MachineState} (h : At86 k cv m t j c p st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (At116 k cv m t j c p 0) st := by
  have ht : InT m t := ⟨h.lo, h.hi⟩
  have hB : Base cv m t j c p st := ⟨h.lo, h.hi, h.jlt, h.rsp, h.rbp, h.stg, h.frame, h.done, h.cur⟩
  obtain ⟨g1, g2, g3⟩ := geoN hpre
  obtain ⟨sl1, sl2, sl3⟩ := sl_le h.jlt
  have hw0 := hb.wPos
  have wb := hpre.wBig
  have hjl := h.jlt
  have hk := h.cf.kept
  have fm : Mapped st.data.dmem (G m) 392 := (frame_ok hpre).1.of_kept hk
  have fn := (frame_ok hpre).2
  have hn1 : 1 ≤ nch m t := Nat.pos_of_ne_zero (hpre.nchPos t ht)
  have cN := hpre.chNw t ht
  unfold NoWrap at cN
  have cM : Mapped st.data.dmem (chP m t) 16 := ((hpre.chMap t ht).of_kept hk).mono (by omega)
  have cN' : NoWrap (chP m t) 16 := by unfold NoWrap; omega
  have wN := hpre.wNw
  unfold NoWrap at wN
  have aGC := g_apart hpre (hpre.fCh t ht)
  have aGW := g_apart hpre hpre.fW
  have aCW := hb.chW t ht
  unfold Apart at aCW
  have hwf : (E86 st.data m t).WF := by
    env_with [⟨fm, fn⟩, ⟨cM, cN'⟩, ⟨hpre.wMap.of_kept hk, hpre.wNw⟩] [g2, cN, hn1, wN, aGC, aGW, aCW]
  have hw := h.cf.words
  have hL : ∀ o, o + 8 ≤ 392 → (E86 st.data m t).load 0 o 8 = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq rfl fm ho
  have l24 : (E86 st.data m t).load 0 24 8 = chP m t := by
    rw [hL 24 (by decide)]
    exact hw (24, chP m t) (by simp [wsJ, wsS])
  have hr13 : st.data.regs.get64 .r13 = widthP m := h.r13
  have hm : Match (E86 st.data m t) S86 st.data := by
    match_with using [S86] [h.rsp, l24, hr13] [g2]
  have lw : (E86 st.data m t).load 2 0 8 = BitVec.ofNat 64 (widthOf m) := by
    rw [load_eq (r := 2) rfl (hpre.wMap.of_kept hk) (by decide), BitVec.add_zero,
      w_keep hpre h.frame (by have := h.hi; omega)]
    exact (BitVec.ofNat_toNat _ _).trans (BitVec.setWidth_eq _) |>.symm
  have l18 : (E86 st.data m t).load 1 8 8 = BitVec.ofNat 64 (lenOf m t) := by
    rw [load_eq (r := 1) rfl cM (by decide), ch_keep hpre h.frame (by have := h.hi; omega) ht (o := 8) (by omega)]
    exact (BitVec.ofNat_toNat _ _).trans (BitVec.setWidth_eq _) |>.symm
  have hrax : st.data.regs.get64 .rax = BitVec.ofNat 64 j := h.rax
  have hlen : lenOf m t < 2 ^ 64 := BitVec.isLt _
  have hlt : 64 * j < lenOf m t := by unfold nst at hjl; omega
  have hj64 : 64 * j < 2 ^ 64 := by omega
  have hsh := shl6 j hj64
  have hsl : slS.eval (E86 st.data m t) = BitVec.ofNat 64 (sl m t j) := by
    show (if (!(CmpOp.apply .ult .W64 (BinOp.apply .sub .W64 ((E86 st.data m t).load 1 8 8)
      (BinOp.apply .shl .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 6))) (BitVec.ofNat 64 64))) = true then
      BitVec.ofNat 64 64 else BinOp.apply .sub .W64 ((E86 st.data m t).load 1 8 8)
      (BinOp.apply .shl .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 6))) = _
    rw [l18, hrax, hsh, subN (by omega), ultN, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by decide)]
    unfold sl
    by_cases hc : lenOf m t - 64 * j < 64
    · rw [decide_eq_true hc, Nat.min_eq_right (by omega)]
      rfl
    · rw [decide_eq_false hc, Nat.min_eq_left (by omega)]
      rfl
  ok_split w86_ok with a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
    c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17
  walk_openWX hp w86 hwf (allWithin_box w86 w86_w (r := 0) (lo := 0) (hi := 384) rfl (by decide) (covG hpre)) h.pc hm
      [lw, l18, hrax, hsh] [hw0, wb, hlen, hlt, hj64] as st1 hm1 hc1 hpc1
  have hf : SameOutside st.data.dmem st1.data.dmem (InRange (G m) 384) := by
    frame_only [hm1.sameOutside_within hwf c16] [g2] using [exists_eq', true_and]
  have hcf0 := CallFrame.walk1 h.cf hm1 hwf c16 (r := 0) rfl rfl rfl
  have hW : ∀ o, o + 8 ≤ 392 → word st1.data.dmem (G m + BitVec.ofNat 64 o) =
      (loadSym w86.S2.mem 0 o 8).eval (E86 st.data m t) :=
    fun o ho => hm1.word hwf (r := 0) (sz := 392) (o := o) (by rw [c17]; rfl) rfl ho
  have hR : WordsAt st1.data.dmem (G m) (wsR m t j) := fun x hx => by
    simp only [wsR, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · rw [hW 56 (by decide), c14]
      exact hsl
    · rw [hW 64 (by decide), c13]
      show BinOp.apply .shl .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 6) = _
      rw [hrax, hsh]
    · rw [hW 96 (by decide), c15]
      exact hrax
    · rw [hW 224 (by decide), c10]
      exact lw
    · rw [hW 248 (by decide), c12]
      show BinOp.apply .add .W64 (BinOp.apply .shl .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 6))
        ((E86 st.data m t).load 0 152 8) = _
      rw [hrax, hsh, hL 152 (by decide), hw (152, BitVec.ofNat 64 (4096 * t)) (by simp [wsJ, wsS]), addN,
        show 64 * j + 4096 * t = 4096 * t + 64 * j by omega]
  have hI : WordsAt st1.data.dmem (G m) (wsI t j 0) := fun x hx => by
    simp only [wsI, List.mem_singleton] at hx
    subst hx
    rw [hW 104 (by decide), c11]
    show (E86 st.data m t).load 0 80 8 = _
    rw [hL 80 (by decide), hw (80, BitVec.ofNat 64 (16384 * t + 256 * j)) (by simp [wsJ]),
      show 16384 * t + 256 * j = 4 * (4096 * t + 64 * j + 0) by omega]
  refine .done _ ⟨hpc1, hB.step hpre hf (hm1.kept hwf) (by reg_fast [] []) ((kreg hm1 c0 (by simp)).trans h.rbp),
    sl2, ?_, ?_, ?_, ?_, ?_, ?_, ⟨WordsAt.append (WordsAt.append hcf0.words hR) hI, hcf0.df, hcf0.kept⟩,
    fun _ h => absurd h (Nat.not_lt_zero _)⟩
  · show st1.data.regs.get64 .r9 = _
    rw [reg_of hm1 c7]
    rfl
  · show st1.data.regs.get64 .r12 = _
    rw [reg_of hm1 c8, Nat.sub_zero]
    exact hsl
  · show st1.data.regs.get64 .rcx = _
    rw [reg_of hm1 c3, Nat.mul_zero, Nat.sub_zero]
    show (E86 st.data m t).load 0 16 8 = _
    rw [hL 16 (by decide)]
    exact hw (16, BitVec.ofNat 64 (64 * widthOf m)) (by simp [wsJ])
  · show st1.data.regs.get64 .r13 = _
    rw [reg_of hm1 c9, Nat.mul_zero, Nat.mul_zero, BitVec.add_zero]
    show (E86 st.data m t).load 0 88 8 = _
    rw [hL 88 (by decide)]
    exact hw (88, p) (by simp [wsJ])
  · show st1.data.regs.get64 .rbx = _
    rw [reg_of hm1 c2]
    exact lw
  · show st1.data.regs.get64 .rdx = _
    rw [reg_of hm1 c4]
    show (E86 st.data m t).load 0 48 8 = _
    rw [hL 48 (by decide)]
    exact hw (48, cw m 64) (by simp [wsJ, wsS, wsT, wsE])

end

end X86.Pilot.NC10Stage2Head

namespace X86.Pilot.NC10StageCols

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_10 X86.Pilot.NC10Model X86.Pilot.NC10StageModel
open X86.Pilot.NC10Entry X86.Pilot.NC10StageKit X86.Pilot.NC10StageWalks

section
variable [AllocModel] [XHost]

/-- **The rows' end** (404) to column 0's head. -/
theorem s404W {k : Nat} (hp : Placed code k) {cv : Cv} {m : MachineData} (hpre : Pre m) (hb : BPc m) {t j : Nat}
    {c p : BitVec 64} {st : MachineState} (h : At404 k cv m t j c p st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (At414 k cv m t j c p 0) st := by
  have hB := h.base
  have ht : InT m t := ⟨hB.lo, hB.hi⟩
  obtain ⟨g1, g2, g3⟩ := geoN hpre
  obtain ⟨sl1, sl2, sl3⟩ := sl_le hB.jlt
  have hk := h.cf.kept
  have fm : Mapped st.data.dmem (G m) 392 := (frame_ok hpre).1.of_kept hk
  have fn := (frame_ok hpre).2
  have hwf : (EG st.data m).WF := by env_with [⟨fm, fn⟩] [g2]
  have hm : Match (EG st.data m) S404 st.data := by match_with using [S404] [hB.rsp] [g2]
  ok_split w404_ok with akp aax acx asi adi asp ar8 ar12 ar13 aw96 aww arg
  walk_openWX hp w404 hwf (allWithin_box w404 w404_w (r := 0) (lo := 0) (hi := 384) rfl (by decide) (covG hpre)) h.pc
      hm [] [] as st1 hm1 hc1 hpc1
  have hw := h.cf.words
  have hL : ∀ o, o + 8 ≤ 392 → (Sym.load 0 o 8).eval (EG st.data m) = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq rfl fm ho
  have hf : SameOutside st.data.dmem st1.data.dmem (InRange (G m) 384) := by
    frame_only [hm1.sameOutside_within hwf aww] [g2]
  have h96 : word st1.data.dmem (G m + BitVec.ofNat 64 96) = BitVec.ofNat 64 (j + 1) := by
    rw [hm1.word hwf (r := 0) (sz := 392) (by rw [arg]; rfl) rfl (by decide), aw96]
    show BinOp.apply .add .W64 ((Sym.load 0 96 8).eval (EG st.data m)) (BitVec.ofNat 64 1) = _
    rw [hL 96 (by decide), hw (96, BitVec.ofNat 64 j) (by simp [wsR]), addN]
  have hcf : CallFrame m (G m) (wsJ m t c p j ++ wsC m t j) st1.data := by
    have h0 : CallFrame m (G m) (wsJ m t c p j ++ [(56, BitVec.ofNat 64 (sl m t j)),
        (64, BitVec.ofNat 64 (64 * j))]) st.data :=
      ⟨WordsAt.sub hw (mem_app fun x hx => by
        simp only [wsR, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
        rcases hx with rfl | rfl <;> simp), h.cf.df, hk⟩
    have h1 := CallFrame.walk h0 hm1 hwf aww (r := 0) rfl rfl fun q hq hne => by
      simp only [List.mem_singleton] at hq
      subst hq
      exact absurd rfl hne
    refine ⟨WordsAt.sub (WordsAt.append h1.words (B := G m) (t₂ := [(96, BitVec.ofNat 64 (j + 1))])
      fun q hq => by simp only [List.mem_singleton] at hq; subst hq; exact h96) ?_, h1.df, h1.kept⟩
    rw [List.append_assoc]
    refine mem_app fun x hx => ?_
    simp only [wsC, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    rcases hx with rfl | rfl | rfl <;> simp
  refine .done _ ⟨hpc1, hB.step hpre hf (hm1.kept hwf) (by reg_fast [] []) ((kreg hm1 akp (by simp)).trans hB.rbp),
    Nat.pos_of_ne_zero (hpre.nchPos t ht), ?_, ?_, ?_, ?_, ?_, ?_, ?_, hcf,
    Staged.keep hb ht hB.stg sl3 (fun _ h => g_some hpre h) hf h.stgd, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  · show st1.data.regs.get64 .rax = _
    rw [reg_of hm1 aax, hL 64 (by decide)]
    exact hw (64, BitVec.ofNat 64 (64 * j)) (by simp [wsR])
  · show st1.data.regs.get64 .rcx = _
    rw [reg_of hm1 acx]
    show BinOp.apply .add .W64 ((Sym.load 0 64 8).eval (EG st.data m)) ((Sym.load 0 56 8).eval (EG st.data m)) = _
    rw [hL 64 (by decide), hL 56 (by decide), hw (64, BitVec.ofNat 64 (64 * j)) (by simp [wsR]),
      hw (56, BitVec.ofNat 64 (sl m t j)) (by simp [wsR]), addN]
  · show st1.data.regs.get64 .rsi = _
    rw [reg_of hm1 asi, hL 88 (by decide), hw (88, p) (by simp [wsJ]), Nat.mul_zero, BitVec.add_zero]
  · show st1.data.regs.get64 .rdi = _
    rw [reg_of hm1 adi]
    rfl
  · show st1.data.regs.get64 .r8 = _
    rw [reg_of hm1 ar8, hL 24 (by decide), hw (24, chP m t) (by simp [wsJ, wsS]), Nat.mul_zero, BitVec.add_zero]
  · show st1.data.regs.get64 .r12 = _
    rw [reg_of hm1 ar12, hL 168 (by decide)]
    exact hw (168, BitVec.ofNat 64 t) (by simp [wsJ, wsS])
  · show st1.data.regs.get64 .r13 = _
    rw [reg_of hm1 ar13, hL 160 (by decide)]
    exact hw (160, widthP m) (by simp [wsJ, wsS, wsT, wsE])

end

end X86.Pilot.NC10StageCols

namespace X86.Pilot.NC10StageCol

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_10 X86.Pilot.NC10Model X86.Pilot.NC10StageModel
open X86.Pilot.NC10Entry X86.Pilot.NC10StageKit X86.Pilot.NC10StageWalks X86.Pilot.NC10StageCols

section
variable [AllocModel] [XHost]

/-- **A column's head** (414) to its rows loop's first turn. -/
theorem s414W {k : Nat} (hp : Placed code k) {cv : Cv} {m : MachineData} (hpre : Pre m) (hb : BPc m) {t j : Nat}
    {c p : BitVec 64} {q : Nat} {st : MachineState} (h : At414 k cv m t j c p q st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (At440 k cv m t j c p q 0) st := by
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
  walk_openWX hp w414 hwf (allWithin_box w414 w414_w (r := 0) (lo := 0) (hi := 384) rfl (by decide) (covG hpre)) h.pc
      hm [hrax, hrcx, hr8, l16, lw, lc8]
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
  refine Eventually.bindWX (Eventually.toX (div_okW rfl hdp hwf hm1 hS' ?_ ?_ (div_wr hS' sww))) fun st2 ⟨hm2, hpc2⟩ =>
      ?_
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
  walk_openWX hp w428 hwf2 (allWithin_box w428 w428_w (r := 0) (lo := 0) (hi := 384) rfl (by decide) (covG hpre)) hpc2
      hm2' [r2ax, r2dx, l56] [sl2, sl3] as st3 hm3 hc3 hpc3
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

end
