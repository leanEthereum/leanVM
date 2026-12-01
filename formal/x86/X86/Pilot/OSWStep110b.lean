module

public import X86.Pilot.OSWStep110
public meta import X86.Code.F.Open_slot_weights_a7fa06b0
public meta import X86.Sym

/-!
# `slot_weights`: after the product

`step110`: walk `v110` from `A110` to the inner head with `j + 1`, the outer head with `segment + 1`, or, the last
entry of the last segment written, the tail jump to `free(segments)` and the caller (`tailFree`).
-/

namespace X86.Pilot.OSW

open X86 X86.Sym X86.Model X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.EqTableSerial (El TblAt)
open X86.Pilot.OSWWalks X86.Pilot.OSWWalksL X86.Code.F.Open_slot_weights_a7fa06b0

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- **After the product**: walk `v110`. -/
theorem step110 {k D : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    {m : MachineData} (hpre : Pre D m) {blk p : BitVec 64} {s j : Nat} {st : MachineState}
    (hA : A110 k D m blk p s j st) :
    Eventually stepX
      (fun st' => H100 k D m blk p s (j + 1) st' ∨ H78 k D m blk p (s + 1) st' ∨ Ret D m st') st := by
  have hs := hpre.stk
  obtain ⟨hsp0, hW, hB, hr8⟩ := geo hs
  have e := fr_eq D
  have h := hA.h
  have hM := h.mem
  have hk0 : Kept m.dmem st.data.dmem := hM.cf.kept
  have hBm : Mapped st.data.dmem (B m) 152 ∧ NoWrap (B m) 152 := win_part hs hk0
    (by omega_only [hW, hB, hsp0, e]) (by omega_only [hB, hsp0, e])
  have hBm0 : Mapped m.dmem (B m) 152 := (win_part hs (Kept.refl _) (b := B m) (n := 152)
    (by omega_only [hW, hB, hsp0, e]) (by omega_only [hB, hsp0, e])).1
  have hlt := h.lt
  have hjl := h.jl
  have hsz := hpre.sz
  have hL : L m ≤ 2 ^ 46 := by
    have := log_le hpre.s40
    have : 2 ^ slotLog m ≤ 2 ^ 40 := Nat.pow_le_pow_right (by decide) this
    unfold L
    omega
  have hcs : c16 m s + 1600 ≤ L m := by simp only [c16]; omega_only [hsz, hlt]
  have hL0 : 0 < 16 * L m := by omega_only [hcs]
  have hpN := hM.pF.1
  unfold NoWrap at hpN
  have hel1 : (elA m p s j).toNat = p.toNat + 16 * (c16 m s + j) :=
    toNat_add_ofNat _ _ (by omega_only [hpN, hcs, hjl])
  have rel : Mapped st.data.dmem (elA m p s j) 16 ∧ NoWrap (elA m p s j) 16 :=
    ⟨hM.pF.2.2.1.shift (by omega_only [hcs, hjl]), hM.pF.1.shift (by omega_only [hcs, hjl]) (by decide)⟩
  have aPB : Apart p (16 * L m) (B m) 152 := AllocZeroed.fresh_apart hM.pF hL0 hBm0 (by decide) hBm.2
  unfold Apart at aPB
  have hwf : (E110 m st.data p s j).WF := by
    env_with [hBm, rel] [hB, hW, hsp0, hr8, e, hel1, aPB, hpN, hcs, hjl] using [E110]
  have hrsp : rspOf st.data = B m + BitVec.ofNat 64 8 := h.rsp
  have hm : Match (E110 m st.data p s j) T110 st.data := by
    match_with using [T110] [hrsp] []
    all_goals first
      | (show (Sym.bin .add .W64 (.reg .r14) (.reg .rbx)).eval (E110 m st.data p s j) =
          (Sym.ptr 1 8).eval (E110 m st.data p s j)
         refine Eq.trans ?_ (eval_ptr (env := E110 m st.data p s j) rfl 8).symm
         show BinOp.apply .add .W64 (st.data.regs.get64 .r14) (st.data.regs.get64 .rbx) = _
         rw [h.r14, h.rbx]
         simp only [BinOp.apply, low_W64, ext_W64, elA]
         rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
           show 16 * c16 m s + (16 * j + 8) = 16 * (c16 m s + j) + 8 by omega_only []])
  have hl : ∀ o, o + 8 ≤ 152 → (E110 m st.data p s j).load 0 o 8 = word st.data.dmem (B m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hBm.1 ho
  have hl8 : (E110 m st.data p s j).load 0 8 8 = BitVec.ofNat 64 (cOf m) :=
    (hl 8 (by decide)).trans ((hM.cf.words (8, reg m .r9) (by simp [lwA])).trans (ofN _))
  have hl72 : (E110 m st.data p s j).load 0 72 8 = BitVec.ofNat 64 (2 ^ nE m) :=
    (hl 72 (by decide)).trans (hM.cf.words (72, BitVec.ofNat 64 (2 ^ nE m)) (by simp [lwA]))
  have hl80 : (E110 m st.data p s j).load 0 80 8 = blk :=
    (hl 80 (by decide)).trans (hM.cf.words (80, blk) (by simp [lwA]))
  have hl24 : (E110 m st.data p s j).load 0 24 8 = BitVec.ofNat 64 (L m) :=
    (hl 24 (by decide)).trans (h.lw (24, BitVec.ofNat 64 (L m)) (by simp [lw78]))
  have hl48 : (E110 m st.data p s j).load 0 48 8 = BitVec.ofNat 64 (s + 1) :=
    (hl 48 (by decide)).trans (h.lw (48, BitVec.ofNat 64 (s + 1)) (by simp [lw100]))
  have hl56 : (E110 m st.data p s j).load 0 56 8 = BitVec.ofNat 64 (2 ^ 64 - c16 m s) :=
    (hl 56 (by decide)).trans (h.lw (56, BitVec.ofNat 64 (2 ^ 64 - c16 m s)) (by simp [lw100]))
  have hl64 : (E110 m st.data p s j).load 0 64 8 = BitVec.ofNat 64 (c16 m s) :=
    (hl 64 (by decide)).trans (h.lw (64, BitVec.ofNat 64 (c16 m s)) (by simp [lw100]))
  have hbx : (E110 m st.data p s j).regs .rbx = BitVec.ofNat 64 (16 * j + 8) := h.rbx
  have hn58 := hpre.n58
  have h2n : 2 ^ nE m < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hc64 : cOf m < 2 ^ 64 := BitVec.isLt _
  have hcE := hpre.cE
  -- the inner loop's test
  have hjt : ∀ b, (!CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 16)
      ((E110 m st.data p s j).regs .rbx)) (BitVec.ofNat 64 25608)) = b → (b = true ↔ j + 1 < 1600) := by
    intro b hb
    rw [hbx, addN64, eqN64 (by omega_only [hjl]) (by decide)] at hb
    subst hb
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
    omega_only [hjl]
  -- the outer loop's test
  have hst : ∀ b, (!CmpOp.apply .eq .W64 ((E110 m st.data p s j).load 0 48 8)
      ((E110 m st.data p s j).load 0 8 8)) = b → (b = true ↔ s + 1 ≠ cOf m) := by
    intro b hb
    rw [hl48, hl8, eqN64 (by omega_only [hlt, hc64]) hc64] at hb
    subst hb
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
  have hax := hA.rax
  have hdx := hA.rdx
  ok_split v110_next with nbx nkp nsp nsy nww nrg
  ok_split v110_seg with sbx scx sdx sbp s14 skp ssp ssy sww srg
  ok_split v110_free with fdi fsp fpops fsy fww frg
  walk_open hp v110 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · have hj1 := (hjt _ hc1.1).mp rfl
    obtain ⟨hM1, hO1, hW1⟩ := after110 hpre h hwf hm1 nww nsy nrg hax hdx
    refine .done _ (.inl ⟨hpc1, (reg_of hm1 nsp).trans (eval_ptr rfl 8), by rw [← Nat.add_assoc]; exact hM1, hO1,
      hW1,
      (reg_of hm1 nbx).trans ?_, (reg_all hm1 nkp (q := .rbp) (by simp)).trans h.rbp,
      (reg_all hm1 nkp (q := .r13) (by simp)).trans h.r13, (reg_all hm1 nkp (q := .r15) (by simp)).trans h.r15,
      (reg_all hm1 nkp (q := .r12) (by simp)).trans h.r12, (reg_all hm1 nkp (q := .r14) (by simp)).trans h.r14,
      hlt, hj1⟩)
    rw [ev_bin, ev_lit, ev_reg, hbx, addN64, show 16 + (16 * j + 8) = 16 * (j + 1) + 8 by omega_only []]
  · have hj1 : ¬j + 1 < 1600 := fun hh => absurd ((hjt _ hc1.2.1).mpr hh) (by decide)
    have hs1 := (hst _ hc1.1).mp rfl
    obtain ⟨hM1, hO1, hW1⟩ := after110 hpre h hwf hm1 sww ssy srg hax hdx
    have ec : c16 m s + j + 1 = c16 m (s + 1) := by simp only [c16]; omega_only [hj1, hjl]
    have ec' : c16 m (s + 1) = c16 m s + 1600 := by simp only [c16]; omega_only []
    refine .done _ (.inr (.inl ⟨hpc1, (reg_of hm1 ssp).trans (eval_ptr rfl 8), by rw [← ec]; exact hM1, hO1,
      fun w hw => hW1 w (List.mem_append.mpr (.inl hw)), (reg_of hm1 sbp).trans hl48, (reg_of hm1 sbx).trans hl24,
      (reg_of hm1 scx).trans ?_, (reg_of hm1 sdx).trans ?_, (reg_all hm1 skp (q := .r12) (by simp)).trans h.r12,
      (reg_of hm1 s14).trans ?_, by omega_only [hs1, hlt]⟩))
    · rw [ev_bin, ev_lit, ev_load, hl64, addN64, ec', Nat.add_comm]
    · rw [ev_bin, ev_lit, ev_load, hl56, negAdd (by omega_only [hcs, hL]), ec']
    · rw [ev_bin, ev_lit, ev_reg]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 25600) (st.data.regs.get64 .r14) = _
      rw [h.r14, ec']
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add, show 16 * c16 m s + 25600 = 16 * (c16 m s + 1600)
        by omega_only []]
  · exfalso
    have hc := hc1.1
    change CmpOp.apply .eq .W64 ((E110 m st.data p s j).load 0 72 8) (BitVec.ofNat 64 0) = true at hc
    rw [hl72, eqN64 h2n (by decide)] at hc
    simp only [decide_eq_true_eq] at hc
    exact absurd hc (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _))
  · have hj1 : ¬j + 1 < 1600 := fun hh => absurd ((hjt _ hc1.2.2.1).mpr hh) (by decide)
    have hs1 : ¬(s + 1 ≠ cOf m) := fun hh => absurd ((hst _ hc1.2.1).mpr hh) (by decide)
    obtain ⟨hM1, hO1, -⟩ := after110 hpre h hwf hm1 fww fsy frg hax hdx
    have ec : c16 m s + j + 1 = c16 m (cOf m) := by simp only [c16]; omega_only [hj1, hjl, hs1]
    cases st1 with
    | mk d1 pc1 =>
    simp only [Stop.Ok] at hpc1
    subst hpc1
    refine Eventually.mono (tailFree hfree hpre ⟨?_, ?_, exit_cs hM hm1 rfl hBm.1 fpops, by rw [← ec]; exact hM1,
      hO1⟩) fun _ h => .inr (.inr h)
    · exact (reg_of hm1 fsp).trans ((eval_ptr rfl 144).trans (r_add 144 m))
    · exact (reg_of hm1 fdi).trans hl80

end

end

end X86.Pilot.OSW
