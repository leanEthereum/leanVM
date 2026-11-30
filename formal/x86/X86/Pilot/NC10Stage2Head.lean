module

public import X86.Pilot.NC10Stage2Col

/-!
# `New_call_10`'s stage: the stage head to the rows loop (`w86`)

The stage's row count `min 64 (len - 64 j)` and the rows loop's words; the first row's head.
-/

namespace X86.Pilot.NC10Stage2Head

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_10 X86.Pilot.NC10Model X86.Pilot.NC10StageModel
open X86.Pilot.NC10Entry X86.Pilot.NC10StageKit X86.Pilot.NC10StageWalks X86.Pilot.NC10StageCols
open X86.Pilot.NC10Stage2Kit X86.Pilot.NC10Stage2Col

@[expose] public section

theorem shl6 (j : Nat) (h : 64 * j < 2 ^ 64) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 6) = BitVec.ofNat 64 (64 * j) := by
  rw [X86.Pilot.HashMany.shlN _ (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  congr 1
  simp only [Nat.reducePow]
  omega

/-- The stage's row count as `w86` computes it. -/
def slS : Sym := .ite (.not (.cmp .ult .W64 (.bin .sub .W64 (.load 1 8 8) (.bin .shl .W64 (.reg .rax) (.lit 6)))
  (.lit 64))) (.lit 64) (.bin .sub .W64 (.load 1 8 8) (.bin .shl .W64 (.reg .rax) (.lit 6)))

variable [AllocModel] [Host]

/-- The stage head's environment: the frame, column 0's chunk entry, the width. -/
abbrev E86 (d m : MachineData) (t : Nat) : Env :=
  Env.ofMachine d [(G m, 392), (chP m t, 16), (widthP m, 8)] (fun _ => 0) 0

/-- **The stage head** (86) to its first row's head. -/
theorem s86 {k : Nat} (hp : Placed code k) {cv : Cv} {m : MachineData} (hpre : Pre m) (hb : BPc m) {t j : Nat}
    {c p : BitVec 64} {st : MachineState} (h : At86 k cv m t j c p st) :
    Eventually (step1 Host.exe) (At116 k cv m t j c p 0) st := by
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
  walk_open hp w86 hwf h.pc hm [lw, l18, hrax, hsh] [hw0, wb, hlen, hlt, hj64] as st1 hm1 hc1 hpc1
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
