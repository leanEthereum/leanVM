module

public import X86.Pilot.WhirCommitPDTKit9
public import X86.Pilot.WhirCommitPDTE
public meta import X86.Code.F.Whir_commit_words
public meta import X86.Sym

/-!
# `commit_words`: the next block or the dispatch's closure

`tI`: from `V730 b`, `z730`: the words left and the next block's first word advanced, then block `b + 1`
(`B626 (b + 1)`) or every run pushed (`X392`).
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Whir_commit_words X86.Pilot.WhirCommitPDTWalks

@[expose] public section

/-- The block loop's frame words that do not move with the block. -/
def tL0 (m : MachineData) (q : BitVec 64) : List (Nat × BitVec 64) :=
  [(32, BitVec.ofNat 64 (argsOf m).rc), (40, q), (168, BitVec.ofNat 64 (2 ^ (argsOf m).tg)),
    (264, BitVec.ofNat 64 (argsOf m).blk), (272, BitVec.ofNat 64 (24 * 2 ^ (argsOf m).tg)),
    (256, BitVec.ofNat 64 (argsOf m).blk), (248, BitVec.ofNat 64 (8 * (argsOf m).blk)),
    (232, BitVec.ofNat 64 (8 * (argsOf m).slab))]

section
variable [XHost] [AllocModel]

/-- **The next block or the dispatch's closure**: `z730`. -/
theorem tI {SX k : Nat} (hp : Placed code k) (hSX : 296 ≤ SX) {m : MachineData} (hpre : Pre SX m)
    {p q : BitVec 64} {b : Nat} {st : MachineState} (hV : V730 SX k m p q b st) :
    Eventually stepX (fun st' => B626 SX k m p q (b + 1) st' ∨ X392 SX k m p q st') st := by
  have g := geo hpre (by omega)
  have hl := hV.lb
  have hb := hl.tb
  have hk := hb.fx.cf.kept
  obtain ⟨hBm, hBn⟩ := frame_ok hpre (by omega) hk
  have hBn' := hBn
  unfold NoWrap at hBn'
  have hz0 : (B0 m).toNat % 2 ^ 4 = 0 := by omega_only [g.hB, g.sp, hpre.al]
  have hrsp : rspOf st.data = B0 m + BitVec.ofNat 64 16 := hl.rsp.trans (G_B0 m)
  have tn := tnum hpre hb.sl
  obtain ⟨-, hbl57, hcw57⟩ := slab_lt hpre hb.sl
  have hlenE := tn.lenE hl.lt
  have hnb := tn.nb
  have hcl := tn.cl
  have hbl := hl.lt
  have hcb : (argsOf m).blk * (b + 1) ≤ (argsOf m).cwLen := by
    rw [← hcl, Nat.mul_comm (argsOf m).blk (b + 1), Nat.mul_comm (argsOf m).blk]
    exact Nat.mul_le_mul_right _ (by rw [← hnb]; omega)
  let E := Env.ofMachine st.data [(B0 m, 1168)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨hBm, hBn⟩] [hBn']
  have hm : Match E U0 st.data := by match_with using [U0] [hrsp] [hz0]
  have lw : ∀ {o : Nat} {v : BitVec 64}, (o, v) ∈ tL m p q b → o + 8 ≤ 1168 → E.load 0 o 8 = v :=
    fun h ho => tbl_load rfl hBm hl.tl h ho
  have ln' : ∀ {o : Nat} {v : BitVec 64}, (o, v) ∈ tN m p → o + 8 ≤ 1168 → E.load 0 o 8 = v :=
    fun h ho => tbl_load rfl hBm hV.tn h ho
  have l176 : E.load 0 176 8 = BitVec.ofNat 64 ((argsOf m).cwLen - (argsOf m).blk * b) :=
    lw (by simp [tL]) (by omega)
  have l256 : E.load 0 256 8 = BitVec.ofNat 64 (argsOf m).blk := lw (by simp [tL]) (by omega)
  have l248 : E.load 0 248 8 = BitVec.ofNat 64 (8 * (argsOf m).blk) := lw (by simp [tL]) (by omega)
  have l96 : E.load 0 96 8 = p + BitVec.ofNat 64 (8 * ((argsOf m).blk * b)) := lw (by simp [tL]) (by omega)
  have hrem : BinOp.apply .sub .W64 (E.load 0 176 8) (E.load 0 256 8) =
      BitVec.ofNat 64 ((argsOf m).cwLen - (argsOf m).blk * (b + 1)) := by
    rw [l176, l256]
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_sub, BitVec.toNat_ofNat]
    rw [Nat.mul_add, Nat.mul_one] at hcb ⊢
    omega
  have hcur : BinOp.apply .add .W64 (E.load 0 248 8) (E.load 0 96 8) =
      p + BitVec.ofNat 64 (8 * ((argsOf m).blk * (b + 1))) := by
    rw [l248, l96]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, add_ofNat_add]
    exact BitVec.add_comm _ _
  have hcnd : (SBool.or (.cmp .ult .W64 (.load 0 256 8) (.bin .sub .W64 (.load 0 176 8) (.load 0 256 8)))
      (.cmp .eq .W64 (.load 0 256 8) (.bin .sub .W64 (.load 0 176 8) (.load 0 256 8)))).eval E =
      decide (b + 1 < (argsOf m).nb) := by
    simp only [SBool.eval, Sym.eval]
    rw [hrem, l256, ule_or (by omega) (by omega)]
    refine decide_eq_decide.mpr ?_
    rw [← hcl, hnb]
    have hb0 : 0 < (argsOf m).blk := by rw [← tn.blk]; exact Nat.mul_pos tn.sl0 (Nat.two_pow_pos _)
    have e1 : (argsOf m).blk * (b + 1) = (b + 1) * (argsOf m).blk := Nat.mul_comm _ _
    constructor
    · intro h
      refine Classical.byContradiction fun hc => ?_
      have := Nat.mul_le_mul_left (argsOf m).blk (show 2 ^ (argsOf m).lir ≤ b + 1 by omega)
      omega
    · intro h
      have := Nat.mul_le_mul_left (argsOf m).blk (show b + 1 + 1 ≤ 2 ^ (argsOf m).lir by omega)
      rw [Nat.mul_succ] at this
      omega
  ok_split z730_ok with k0 rax0 rcx0 rdx0 rbp0 rsp0 r80 r120 r130 r150 m1760 m960 ww0 rg0 k1 rax1 rbx1 rcx1 rdx1
    rbp1 rsp1 r81 r121 r131 r151 m1761 m961 ww1 rg1
  wc_open hp z730 hwf hV.pc hm [] as st1 hm1 hc1 hpc1
  · -- block `b + 1`
    have h : (SBool.or (.cmp .ult .W64 (.load 0 256 8) (.bin .sub .W64 (.load 0 176 8) (.load 0 256 8)))
      (.cmp .eq .W64 (.load 0 256 8) (.bin .sub .W64 (.load 0 176 8) (.load 0 256 8)))).eval E = true := hc1.1
    rw [hcnd] at h
    have hb1 : b + 1 < (argsOf m).nb := of_decide_eq_true h
    obtain ⟨htb, hf1⟩ := TB.walk hpre (by omega) hb hm1 hwf ww0 rfl rfl rfl (by decide)
    have hk1 := hm1.kept hwf
    have hnp : ∀ x, (∃ r ∈ ([(0, 96, 104), (0, 176, 184)] : List (Nat × Nat × Nat)),
        (B0 m).toNat + r.2.1 ≤ x.toNat ∧ x.toNat < (B0 m).toNat + r.2.2) →
        ¬InRange p (32768 * (argsOf m).items) x :=
      fun x hx => lim_notBlk hpre (by omega) hb.cb.db (by have := (cwN hpre).c0; have := (cwN hpre).it; omega)
        (l := []) rfl hx
    have hnq : ∀ x, (∃ r ∈ ([(0, 96, 104), (0, 176, 184)] : List (Nat × Nat × Nat)),
        (B0 m).toNat + r.2.1 ≤ x.toNat ∧ x.toNat < (B0 m).toNat + r.2.2) →
        ¬InRange q (16 * (argsOf m).rc) x :=
      fun x hx => lim_notBlk hpre (by omega) hb.qb (by have := hb.rc0; omega) (l := []) rfl hx
    have hW : ∀ o, o + 8 ≤ 1168 → word st1.data.dmem (B0 m + BitVec.ofNat 64 o) =
        (loadSym z730.S0.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 1168) (by rw [rg0]; rfl) rfl ho
    have hkp : ∀ r, r ∈ [Reg64.rbx, .rsi, .rdi, .r9, .r10, .r11, .r14] →
        st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr => reg_all hm1 k0 hr
    have ht0 : WordsAt st1.data.dmem (B0 m) (tL0 m q) :=
      Cfg.WordsAt.walk1 (r := 0) (Cfg.WordsAt.sub hl.tl fun e he => by
      simp only [tL0, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [tL]) hm1 hwf ww0 rfl rfl rfl
    refine .done _ (.inl ⟨hpc1, ⟨htb, (reg_of hm1 rsp0).trans ((eval_ptr (sz := 1168) rfl 16).trans (G_B0 m).symm),
      hl.cw.keep hpre hb.cb.db.nw hf1 hnp, hb1, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩)
    · intro e he
      simp only [tL, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ht0 (32, BitVec.ofNat 64 (argsOf m).rc) (by simp [tL0])
      · exact ht0 (40, q) (by simp [tL0])
      · exact ht0 (168, BitVec.ofNat 64 (2 ^ (argsOf m).tg)) (by simp [tL0])
      · exact ht0 (264, BitVec.ofNat 64 (argsOf m).blk) (by simp [tL0])
      · exact ht0 (272, BitVec.ofNat 64 (24 * 2 ^ (argsOf m).tg)) (by simp [tL0])
      · exact ht0 (256, BitVec.ofNat 64 (argsOf m).blk) (by simp [tL0])
      · exact ht0 (248, BitVec.ofNat 64 (8 * (argsOf m).blk)) (by simp [tL0])
      · exact ht0 (232, BitVec.ofNat 64 (8 * (argsOf m).slab)) (by simp [tL0])
      · show word st1.data.dmem (B0 m + BitVec.ofNat 64 96) = _; rw [hW 96 (by omega), m960]; exact hcur
      · show word st1.data.dmem (B0 m + BitVec.ofNat 64 176) = _; rw [hW 176 (by omega), m1760]; exact hrem
    · rw [fw_lim hBn hf1 (o := 32) (by omega) (by decide)]; exact hl.ln
    · exact hl.runs.keep (by have := tn.lenE hl.lt; omega) hb.qb.nw hf1 hnq
    · rw [reg_of hm1 r150]; exact ln' (by simp [tN]) (by omega)
    · rw [reg_of hm1 r120]; exact ln' (by simp [tN]) (by omega)
    · rw [reg_of hm1 rbp0]; exact ln' (by simp [tN]) (by omega)
    · rw [reg_of hm1 rax0]; exact lw (by simp [tL]) (by omega)
    · rw [reg_of hm1 rcx0]; rfl
    · rw [reg_of hm1 r80]; exact hV.rbx
    · rw [hkp .r14 (by simp)]; exact hV.r14
  · -- every run pushed
    have h : (SBool.or (.cmp .ult .W64 (.load 0 256 8) (.bin .sub .W64 (.load 0 176 8) (.load 0 256 8)))
      (.cmp .eq .W64 (.load 0 256 8) (.bin .sub .W64 (.load 0 176 8) (.load 0 256 8)))).eval E = false := hc1.1
    rw [hcnd] at h
    have hb1 : b + 1 = (argsOf m).nb := by have := of_decide_eq_false h; omega
    have hrc : (b + 1) * (argsOf m).nr * 2 ^ (argsOf m).tg = (argsOf m).rc := by
      rw [tn.rc, hb1, hnb, Nat.mul_right_comm]
    obtain ⟨htb, hf1⟩ := TB.walk hpre (by omega) hb hm1 hwf ww1 rfl rfl rfl (by decide)
    have hk1 := hm1.kept hwf
    have hnp : ∀ x, (∃ r ∈ ([(0, 96, 104), (0, 176, 184)] : List (Nat × Nat × Nat)),
        (B0 m).toNat + r.2.1 ≤ x.toNat ∧ x.toNat < (B0 m).toNat + r.2.2) →
        ¬InRange p (32768 * (argsOf m).items) x :=
      fun x hx => lim_notBlk hpre (by omega) hb.cb.db (by have := (cwN hpre).c0; have := (cwN hpre).it; omega)
        (l := []) rfl hx
    have hnq : ∀ x, (∃ r ∈ ([(0, 96, 104), (0, 176, 184)] : List (Nat × Nat × Nat)),
        (B0 m).toNat + r.2.1 ≤ x.toNat ∧ x.toNat < (B0 m).toNat + r.2.2) →
        ¬InRange q (16 * (argsOf m).rc) x :=
      fun x hx => lim_notBlk hpre (by omega) hb.qb (by have := hb.rc0; omega) (l := []) rfl hx
    have hkp : ∀ r, r ∈ [Reg64.rsi, .rdi, .r9, .r10, .r11, .r14] →
        st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr => reg_all hm1 k1 hr
    refine .done _ (.inr ⟨hpc1, htb, (reg_of hm1 rsp1).trans ((eval_ptr (sz := 1168) rfl 16).trans (G_B0 m).symm),
      hl.cw.keep hpre hb.cb.db.nw hf1 hnp, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩)
    · rw [← hrc]; exact hl.runs.keep (by rw [hrc]; exact Nat.le_refl _) hb.qb.nw hf1 hnq
    · rw [reg_of hm1 r151]; exact ln' (by simp [tN]) (by omega)
    · rw [reg_of hm1 r121]; exact ln' (by simp [tN]) (by omega)
    · rw [reg_of hm1 rbp1]; exact ln' (by simp [tN]) (by omega)
    · rw [reg_of hm1 rbx1]; exact lw (by simp [tL]) (by omega)
    · rw [reg_of hm1 r81]; exact lw (by simp [tL]) (by omega)
    · rw [reg_of hm1 r131, fw_lim hBn hf1 (o := 176) (by omega) (by decide)]
      show E.load 0 192 8 = _
      rw [load_eq rfl hBm (by omega), show (192 : Nat) = 176 + 16 from rfl, ← fwB]
    · rw [hkp .r14 (by simp), ← hrc]; exact hV.r14

/-- **`TopI`**: `tI`. -/
theorem topI {SX k : Nat} (hp : Placed code k) (hSX : 296 ≤ SX) : TopI SX k :=
  fun _ _ _ _ hpre _ hV => tI hp hSX hpre hV

end

end

end X86.Pilot.WhirCommit
