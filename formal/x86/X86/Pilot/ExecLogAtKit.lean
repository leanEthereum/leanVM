module

public import X86.Pilot.ExecLogAtLb

/-!
# `cpu::execute::log_at`: the steps' lemmas

`log_below`'s result below its bound (`resM_lt`); the `GPow`'s blocks against a range apart from them, through the
steps before `log_below` (`away_tr`) and through `log_below` (`notChg`, `notFr`); `k_word_at`'s cell at its call
(`cellK_of`).
-/

namespace X86.Pilot.ExecLogAt

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.GPowX X86.Pilot.ExtKit
open X86.Pilot.ExecDlogAt (cD segD offD pageD srcD loD hiD)

@[expose] public section

/-- `log_below`'s result is below its bound. -/
theorem resM_lt {d : MachineData} {K : Nat} (h : LogBelow.resM d = some K) : K < (LogBelow.bndL d).toNat := by
  unfold LogBelow.resM LogBelow.notedM at h
  split at h
  · split at h
    · next hlt => exact (Option.some.inj h) ▸ hlt
    · exact absurd h (by simp)
  · split at h
    · exact absurd h (by simp)
    · split at h
      · split at h
        · next hlt => exact (Option.some.inj h) ▸ hlt
        · exact absurd h (by simp)
      · exact absurd h (by simp)

section
variable [AllocModel]

/-- A byte of a range apart from the `GPow`'s header and blocks, the registry and a window, and data memory, is
outside what `log_below` may change. -/
theorem notChg {d : DataMem} {s a W : BitVec 64} {n nW i : Nat} (gp : GPowOk d s) (aw : Away d s a n)
    (ha : NoWrap a n) (hW : Apart a n W nW) (hwn : NoWrap W nW) (hG : Apart a n base size) (hm : Mapped d a n)
    (hi : i < n) : ¬GPowN.ChgN d s W nW (a + BitVec.ofNat 64 i) := fun h => by
  rcases h with h | ((h | h) | h) | h | h | h
  · exact not_inRange_of_apart aw.hs.symm ha gp.sNw hi h
  · exact not_inRange_of_apart aw.hp.symm ha gp.pNw hi h
  · by_cases hn : mN d (s + BitVec.ofNat 64 56) = 0
    · rw [hn, Nat.mul_zero] at h; exact Nat.not_lt_zero _ h
    · exact not_inRange_of_apart (aw.hc hn).symm ha (gp.crs.tbl hn).2.1 hi h
  · unfold GPowN.FrI at h
    by_cases hn : mN d (s + BitVec.ofNat 64 24) = 0
    · rw [hn, Nat.mul_zero] at h; exact Nat.not_lt_zero _ h
    · exact not_inRange_of_apart (aw.hi hn).symm ha (gp.idx.tbl hn).2.1 hi h
  · exact not_inRange_of_apart hG ha base_nw hi h
  · exact not_inRange_of_apart hW ha hwn hi h
  · exact absurd (hm i hi) (by rw [h]; decide)

/-- A byte of a range apart from the `GPow`'s blocks is not one `log_below` may free. -/
theorem notFr {d : DataMem} {s a : BitVec 64} {n i : Nat} (gp : GPowOk d s) (aw : Away d s a n) (ha : NoWrap a n)
    (hi : i < n) : ¬GPowN.FrN d s (a + BitVec.ofNat 64 i) := fun h => by
  rcases h with (h | h) | h
  · exact not_inRange_of_apart aw.hp.symm ha gp.pNw hi h
  · by_cases hn : mN d (s + BitVec.ofNat 64 56) = 0
    · rw [hn, Nat.mul_zero] at h; exact Nat.not_lt_zero _ h
    · exact not_inRange_of_apart (aw.hc hn).symm ha (gp.crs.tbl hn).2.1 hi h
  · unfold GPowN.FrI at h
    by_cases hn : mN d (s + BitVec.ofNat 64 24) = 0
    · rw [hn, Nat.mul_zero] at h; exact Nat.not_lt_zero _ h
    · exact not_inRange_of_apart (aw.hi hn).symm ha (gp.idx.tbl hn).2.1 hi h

section
variable [XHostV]

/-- **`Away` through the steps before `log_below`**, which change only the window below the return address. -/
theorem away_tr {m : MachineData} (hpre : Pre m) {d : DataMem}
    (hf : SameOutside m.dmem d (InRange (W 536 m) (stack + 536))) (hk : Kept m.dmem d) {a : BitVec 64} {n : Nat}
    (h : Away m.dmem (gOf m) a n) : Away d (gOf m) a n := by
  have hf' : SameOutside m.dmem d (InRange (W 536 m) (stack + 560)) :=
    hf.mono fun q h => Nat.lt_of_lt_of_le h (Nat.add_le_add_left (by decide) _)
  obtain ⟨-, eP, eC, -, -, -, eiP, -, ecP⟩ := GPowN.GPowOk.frame hpre.gp hpre.aw hpre.wNw hpre.wG hf' hk
  have hhw : ∀ o, o + 8 ≤ 96 → word d (gOf m + BitVec.ofNat 64 o) = word m.dmem (gOf m + BitVec.ofNat 64 o) :=
    fun o ho => hf'.word fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact not_inRange_of_apart (i := o + i) hpre.sW hpre.sNw hpre.wNw (by omega_only [hi, ho])
  have eN24 : mN d (gOf m + BitVec.ofNat 64 24) = mN m.dmem (gOf m + BitVec.ofNat 64 24) := by
    unfold mN; rw [← add_ofNat_add, hhw _ (by decide)]
  have eN56 : mN d (gOf m + BitVec.ofNat 64 56) = mN m.dmem (gOf m + BitVec.ofNat 64 56) := by
    unfold mN; rw [← add_ofNat_add, hhw _ (by decide)]
  refine ⟨h.hs, by rw [eP, eC]; exact h.hp, fun hn => ?_, fun hn => ?_⟩
  · rw [eiP, eN24]; exact h.hi (by rwa [eN24] at hn)
  · rw [ecP, eN56]; exact h.hc (by rwa [eN56] at hn)

theorem w192_nat' {m d : MachineData} (hpre : Pre m) (hsp : rspOf d = R 112 m) :
    (W 192 d).toNat = (rspOf m).toNat - (stack + 304) :=
  ExecDlogAt.w192_nat (Nat.le_trans (Nat.add_le_add_left (by decide) _) hpre.sp) hsp

/-- A range apart from the window is apart from `k_word_at`'s stack. -/
theorem apart_w192 {m d : MachineData} (hpre : Pre m) (hsp : rspOf d = R 112 m) {a : BitVec 64} {n : Nat}
    (h : Apart a n (W 536 m) (stack + 560)) : Apart a n (W 192 d) (stack + 200) := by
  obtain ⟨-, hW, ht⟩ := geo hpre.sp hpre.wNw
  have e2 := w192_nat' hpre hsp
  have sp := hpre.sp
  exact ExecDlogAt.apart_in h (by rw [hW, e2]; omega_only [sp]) (by rw [hW, e2]; omega_only [sp, ht])

/-- **`k_word_at`'s cell at its call**: its index, its precondition, its source and words, the entry's. -/
theorem cellK_of {m d : MachineData} (hpre : Pre m) (hc : cD m < 2 ^ 28) (hsp : rspOf d = R 112 m)
    (hdi : reg d .rdi = reg m .rsi) (hsi : reg d .rsi = reg m .rdx)
    (hdx : reg d .rdx = UnOp.apply .trunc .W32 (reg m .r8)) (hcx : reg d .rcx = UnOp.apply .trunc .W32 (reg m .r9))
    (hk : Kept m.dmem d.dmem) (hf : SameOutside m.dmem d.dmem (InRange (W 536 m) (stack + 536))) :
    KWordAt.cK d = cD m ∧ KWordAt.CellK d ∧ KWordAt.lo d = loD m ∧ KWordAt.hi d = hiD m := by
  have cp := hpre.cell hc
  have w' : NoWrap (W 536 m) (stack + 536) := hpre.wNw.mono (by omega_only [])
  have hcK : KWordAt.cK d = cD m := by
    unfold KWordAt.cK cD
    rw [hdx, hcx]
    simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits]
    omega_only []
  have hseg : KWordAt.segK d = segD m := by unfold KWordAt.segK segD; rw [hcK]
  have hoff : KWordAt.offK d = offD m := by unfold KWordAt.offK offD; rw [hcK]
  have hpage : KWordAt.pageK d = pageD m := by unfold KWordAt.pageK pageD; rw [hseg, hdi]
  have kw : ∀ {a : BitVec 64} {o : Nat}, NoWrap a 24 → Apart a 24 (W 536 m) (stack + 560) → o + 8 ≤ 24 →
      word d.dmem (a + BitVec.ofNat 64 o) = word m.dmem (a + BitVec.ofNat 64 o) := fun {a o} ha hA ho =>
    hf.word fun i hi hx => not_inRange_of_apart (i := o + i) (hA.mono (Nat.le_refl _) (by omega_only []))
      ha w' (by omega_only [hi, ho]) (by rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at hx)
  have hsrc : KWordAt.srcK d = srcD m := by
    unfold KWordAt.srcK srcD
    rw [hseg, hoff, hpage, hsi]
    split
    · next hl =>
      obtain ⟨-, hn, hA, -⟩ := cp.page hl
      rw [kw hn hA (o := 8) (by decide)]
    · rfl
  refine ⟨hcK, ⟨cp.lab32, fun hl => ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hseg, hsi] at hl
    obtain ⟨hm, hn, hA, ho⟩ := cp.page hl
    rw [hpage, hoff]
    exact ⟨hm.of_kept hk, hn, apart_w192 hpre hsp hA, by rw [kw hn hA (o := 16) (by decide)]; exact ho⟩
  · rw [hsrc]; exact cp.sMap.of_kept hk
  · rw [hsrc]; exact cp.sNw
  · rw [hsrc]; exact apart_w192 hpre hsp cp.sW
  · unfold KWordAt.lo loD
    rw [hsrc]
    have := kw cp.sNw cp.sW (o := 0) (by decide)
    rwa [BitVec.add_zero] at this
  · unfold KWordAt.hi hiD
    rw [hsrc]
    exact kw cp.sNw cp.sW (by decide)

end

end

end

end X86.Pilot.ExecLogAt
