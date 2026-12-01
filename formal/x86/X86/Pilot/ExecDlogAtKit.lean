module

public import X86.Pilot.ExecDlogAtDefs

/-!
# `cpu::execute::dlog_at`: the steps' lemmas

Apartness inside a range (`apart_in`), new bytes apart from data memory (`away_of_new`), a fault box kept
(`BoxD.keep`), `k_word_at`'s cell at its call (`cellK_of`), and the walks' branch conditions (`errC`, `someC`).
-/

namespace X86.Pilot.ExecDlogAt

open X86.Sym X86.Code.F.Execute_dlog_at_8e8a41e6 X86.Alloc X86.AllocModel X86.Pilot.MallocKit

@[expose] public section

theorem apart_in {a b b' : BitVec 64} {n k k' : Nat} (h : Apart a n b k) (h1 : b.toNat ≤ b'.toNat)
    (h2 : b'.toNat + k' ≤ b.toNat + k) : Apart a n b' k' := by
  unfold Apart at *
  omega

/-- New bytes are apart from data memory. -/
theorem away_of_new {d : DataMem} {b a : BitVec 64} {n k : Nat} (hn : Dlog.NewIn d b n) (hb : NoWrap b n)
    (hm : Mapped d a k) (hn0 : 0 < n) (hk : 0 < k) : Apart b n a k := by
  unfold Apart
  unfold NoWrap at hb
  refine Classical.byContradiction fun hc => ?_
  rcases Nat.lt_or_ge b.toNat a.toNat with hl | hl
  · have e : b + BitVec.ofNat 64 (a.toNat - b.toNat) = a + BitVec.ofNat 64 0 := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat b _ (by omega), toNat_add_ofNat a _ (by omega)]
      omega
    have h1 := hn _ (show a.toNat - b.toNat < n by omega)
    have h2 := hm 0 (by omega)
    rw [← e, h1] at h2
    exact absurd h2 (by decide)
  · have e : b + BitVec.ofNat 64 0 = a + BitVec.ofNat 64 (b.toNat - a.toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat b _ (by omega), toNat_add_ofNat a _ (by omega)]
      omega
    have h1 := hn 0 (by omega)
    have h2 := hm _ (show b.toNat - a.toNat < k by omega)
    rw [← e, h1] at h2
    exact absurd h2 (by decide)

/-- A byte of a fresh block is outside data memory before it. -/
theorem notIn_fresh [AllocModel] {d0 d : DataMem} {b a : BitVec 64} {n k i : Nat} (hF : Fresh d0 d b n)
    (hm : Mapped d0 a k) (hi : i < n) : ¬InRange a k (b + BitVec.ofNat 64 i) := fun h => by
  obtain ⟨e, hlt⟩ := Dlog.inRange_at h
  have := hm _ hlt
  rw [← e, hF.2.1 i hi] at this
  exact absurd this (by decide)

theorem BoxD.keep [AllocModel] {d0 d d' : DataMem} {b : BitVec 64} {t : Nat} (h : BoxD d0 d b t)
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X) (hX : ∀ i < 56, ¬X (b + BitVec.ofNat 64 i)) (hk : Kept d d')
    (hl : live d' b = live d b) : BoxD d0 d' b t :=
  ⟨h.1, h.2.1, ⟨h.2.2.1.1, h.2.2.1.2.1, h.2.2.1.2.2.1.of_kept hk, h.2.2.1.2.2.2⟩, hl.trans h.2.2.2.1,
    by rw [hf.wordN fun i hi => hX i (by omega)]; exact h.2.2.2.2⟩

/-- `k_word_at`'s box against the entry. -/
theorem BoxD.of_box [AllocModel] {m d d' : MachineData} {b : BitVec 64} {t : Nat} (hk : Kept m.dmem d.dmem)
    (h : KWordAt.BoxAt d d' b t) : BoxD m.dmem d'.dmem b t :=
  ⟨h.1, h.2.1, KWordAt.fresh_of hk h.2.2.1, h.2.2.2.1.1, h.2.2.2.2.1⟩

/-- A narrow load of one byte of a word below 2. -/
theorem wordN1 {d : DataMem} {a : BitVec 64} (hm : Mapped d a 8) {v : Nat} (hv : v < 2)
    (h : word d a = BitVec.ofNat 64 v) : wordN d a 1 = BitVec.ofNat 64 v := by
  have hb : ∀ i < 1, d.get? (a + BitVec.ofNat 64 i) = some (UInt8.ofNat ((BitVec.ofNat 64 v).toNat / 256 ^ i)) :=
    fun i hi => by
      have e := byteOf_word hm h (i := i) (by omega)
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hm i (by omega))
      rw [hy] at e ⊢
      rw [← e]; rfl
  unfold wordN
  rw [loadInt_of_get? _ _ 1 _ hb, Option.getD_some]
  rcases (show v = 0 ∨ v = 1 by omega) with rfl | rfl <;> decide

/-- `k_word_at`'s tag against 1. -/
theorem errC [Labels] {E : Env} {v : Nat} (hv : v < 2) (h : E.regs .rax = BitVec.ofNat 64 v) :
    (SBool.not (SBool.cmp .eq .W64 (.reg .rax) (.lit 1))).eval E = decide (v ≠ 1) := by
  show (!(CmpOp.apply .eq .W64 (E.regs .rax) (BitVec.ofNat 64 1))) = _
  rw [h]
  rcases (show v = 0 ∨ v = 1 by omega) with rfl | rfl <;> decide

/-- `dlog`'s tag byte against 0. -/
theorem someC [Labels] {E : Env} {v : Nat} (hv : v < 2) (h : (Sym.load 0 8 1).eval E = BitVec.ofNat 64 v) :
    (SBool.cmp .eq .W8 (.bin .and .W8 (Sym.load 0 8 1) (.lit 1)) (.lit 0)).eval E = decide (v = 0) := by
  show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 ((Sym.load 0 8 1).eval E) (BitVec.ofNat 64 1))
    (BitVec.ofNat 64 0) = _
  rw [h]
  rcases (show v = 0 ∨ v = 1 by omega) with rfl | rfl <;> decide

section
variable [AllocModel]

theorem w192_nat {m d : MachineData} (sp : stack + 400 ≤ (rspOf m).toNat) (hsp : rspOf d = R 112 m) :
    (W 192 d).toNat = (rspOf m).toNat - (stack + 304) := by
  have hR : (R 112 m).toNat = (rspOf m).toNat - 112 := toNat_below (Nat.le_trans (Nat.le_add_left _ _) sp)
  unfold W
  rw [hsp, toNat_below (by rw [hR]; omega), hR]
  omega

omit [AllocModel] in
theorem top_aux {V : BitVec 64} {r s : Nat} (hV : V.toNat = r - (s + 400)) (sp : s + 400 ≤ r)
    (w : V.toNat + (s + 432) ≤ 2 ^ 64) : r + 32 ≤ 2 ^ 64 := by
  omega

/-- The frame and the window as numbers. -/
theorem geo {m : MachineData} (sp : stack + 400 ≤ (rspOf m).toNat) (w : NoWrap (W 400 m) (stack + 432)) :
    (R 112 m).toNat = (rspOf m).toNat - 112 ∧ (W 400 m).toNat = (rspOf m).toNat - (stack + 400) ∧
      (rspOf m).toNat + 32 ≤ 2 ^ 64 :=
  have e := nats sp w
  ⟨e.1, e.2.1, top_aux e.2.1 sp e.2.2⟩

/-- A range apart from the window is apart from `k_word_at`'s stack. -/
theorem apart_w192 {m d : MachineData} (sp : stack + 400 ≤ (rspOf m).toNat) (w : NoWrap (W 400 m) (stack + 432))
    (hsp : rspOf d = R 112 m) {a : BitVec 64} {n : Nat} (h : Apart a n (W 400 m) (stack + 432)) :
    Apart a n (W 192 d) (stack + 200) := by
  have e := nats sp w
  have e2 := w192_nat sp hsp
  exact apart_in h (by rw [e.2.1, e2]; omega) (by rw [e.2.1, e2]; omega)

end

section
variable [XHostV] [AllocModel]

theorem frame_ok {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) {o n : Nat} (h : o + n ≤ 144)
    (ho : o < 144) : Mapped d (R 112 m + BitVec.ofNat 64 o) n ∧ NoWrap (R 112 m + BitVec.ofNat 64 o) n := by
  obtain ⟨hR, hW, ht⟩ := geo hpre.sp hpre.wNw
  have e : (R 112 m + BitVec.ofNat 64 o).toNat = (R 112 m).toNat + o := toNat_add_ofNat _ _ (by rw [hR]; omega)
  refine part_ok hpre.wMap hpre.wNw hk ?_ ?_
  · rw [e, hR, hW]; omega
  · rw [e, hR, hW]; omega

/-- A part of the frame apart from a range apart from the window. -/
theorem frame_apart {m : MachineData} (hpre : Pre m) {a : BitVec 64} {k : Nat} (hA : Apart (W 400 m) (stack + 432) a k)
    {o n : Nat} (h : o + n ≤ 144) (ho : o < 144) :
    Apart (R 112 m + BitVec.ofNat 64 o) n a k := by
  obtain ⟨hR, hW, ht⟩ := geo hpre.sp hpre.wNw
  have e : (R 112 m + BitVec.ofNat 64 o).toNat = (R 112 m).toNat + o := toNat_add_ofNat _ _ (by rw [hR]; omega)
  refine (apart_in hA.symm (b' := R 112 m + BitVec.ofNat 64 o) (k' := n) ?_ ?_).symm
  · rw [e, hR, hW]; omega
  · rw [e, hR, hW]; omega

/-- **`k_word_at`'s cell at its call**: its index, its precondition, its source and words, the entry's. -/
theorem cellK_of {m d : MachineData} (hpre : Pre m) (hc : cD m < 2 ^ 28) (hsp : rspOf d = R 112 m)
    (hdi : reg d .rdi = reg m .rsi) (hsi : reg d .rsi = reg m .rdx)
    (hdx : reg d .rdx = UnOp.apply .trunc .W32 (reg m .r8)) (hcx : reg d .rcx = UnOp.apply .trunc .W32 (reg m .r9))
    (hk : Kept m.dmem d.dmem) (hf : SameOutside m.dmem d.dmem (InRange (W 400 m) (stack + 400))) :
    KWordAt.cK d = cD m ∧ KWordAt.CellK d ∧ KWordAt.lo d = loD m ∧ KWordAt.hi d = hiD m := by
  have cp := hpre.cell hc
  have w' : NoWrap (W 400 m) (stack + 400) := hpre.wNw.mono (by omega)
  have hcK : KWordAt.cK d = cD m := by
    unfold KWordAt.cK cD
    rw [hdx, hcx]
    simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits]
    omega
  have hseg : KWordAt.segK d = segD m := by unfold KWordAt.segK segD; rw [hcK]
  have hoff : KWordAt.offK d = offD m := by unfold KWordAt.offK offD; rw [hcK]
  have hpage : KWordAt.pageK d = pageD m := by unfold KWordAt.pageK pageD; rw [hseg, hdi]
  have kw : ∀ {a : BitVec 64} {o : Nat}, NoWrap a 24 → Apart a 24 (W 400 m) (stack + 432) → o + 8 ≤ 24 →
      word d.dmem (a + BitVec.ofNat 64 o) = word m.dmem (a + BitVec.ofNat 64 o) := fun {a o} ha hA ho =>
    hf.word fun i hi hx => not_inRange_of_apart (i := o + i) (hA.mono (Nat.le_refl _) (by omega)) ha w' (by omega)
      (by rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at hx)
  have hsrc : KWordAt.srcK d = srcD m := by
    unfold KWordAt.srcK srcD
    rw [hseg, hoff, hpage, hsi]
    split
    · next hl =>
      obtain ⟨-, hn, hA, -⟩ := cp.page hl
      rw [kw hn hA (o := 8) (by decide)]
    · rfl
  have k0 : ∀ {a : BitVec 64} {o : Nat}, NoWrap a 24 → Apart a 24 (W 400 m) (stack + 432) → o + 8 ≤ 24 →
      word d.dmem (a + BitVec.ofNat 64 o) = word m.dmem (a + BitVec.ofNat 64 o) := kw
  refine ⟨hcK, ⟨cp.lab32, fun hl => ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hseg, hsi] at hl
    obtain ⟨hm, hn, hA, ho⟩ := cp.page hl
    rw [hpage, hoff]
    exact ⟨hm.of_kept hk, hn, apart_w192 hpre.sp hpre.wNw hsp hA, by rw [kw hn hA (o := 16) (by decide)]; exact ho⟩
  · rw [hsrc]; exact cp.sMap.of_kept hk
  · rw [hsrc]; exact cp.sNw
  · rw [hsrc]; exact apart_w192 hpre.sp hpre.wNw hsp cp.sW
  · unfold KWordAt.lo loD
    rw [hsrc]
    have := k0 cp.sNw cp.sW (o := 0) (by decide)
    rwa [BitVec.add_zero] at this
  · unfold KWordAt.hi hiD
    rw [hsrc]
    exact k0 cp.sNw cp.sW (by decide)

end

end

end X86.Pilot.ExecDlogAt
