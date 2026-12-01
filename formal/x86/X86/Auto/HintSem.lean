module

public import X86.Auto.HintEntry
public import X86.Pilot.IsaFromKit

/-!
# `Reader::hint`: the cases' meaning

The record's `u32`s as the cut reads them (`ldE`), the case's compares (`tagGt_eval`, `dOk_eval`, `aeOk_eval`), and
`sem`: in the case of the record's tag the fixed conditions hold and the model's checks `hintOk` are `okA`'s.
-/

namespace X86.Auto.Hint

open X86 X86.Sym X86.Cfg X86.Code.F.Hint_ff2c07b7 X86.Pilot.IsaFrom X86.Pilot.FvPModel X86.Auto.BytesOp

@[expose] public section

/-- The case of a record: its tag, `16` past the table. -/
def caseOf (m : MachineData) : Nat := if u32At m.dmem (wP m) 4 < 16 then u32At m.dmem (wP m) 4 else 16

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

theorem u32_lt (hpre : Pre m) {o : Nat} (ho : o + 4 ≤ 44) : u32At m.dmem (wP m) o < 2 ^ 32 :=
  wordN4_lt fun i hi => by rw [addr_add]; exact hpre.wMap _ (by omega)

theorem ldE (hpre : Pre m) {t o : Nat} (ho : o + 4 ≤ 44) :
    (ld o).eval (E k m t) = BitVec.ofNat 64 (u32At m.dmem (wP m) o) := by
  show (E k m t).load 3 o 4 = _
  rw [show (E k m t).load 3 o 4 = wordN m.dmem (wP m + BitVec.ofNat 64 o) 4 from load_eqN rfl hpre.wMap ho]
  unfold u32At
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem tagGt_eval (hpre : Pre m) {t : Nat} : tagGt.eval (E k m t) = decide (15 < u32At m.dmem (wP m) 4) :=
  gtLit_eval (.inr rfl) (ldE hpre (by decide)) (u32_lt hpre (by decide)) (by decide)

theorem dOk_eval (hpre : Pre m) {t o : Nat} (ho : o + 4 ≤ 44) :
    (dOk o).eval (E k m t) = decide (2 ≤ u32At m.dmem (wP m) o) := by
  have hn := u32_lt hpre ho
  have h := dE_eval (ldE (k := k) (t := t) hpre ho) hn
  simp only [dOk, SBool.eval, h, Sym.eval]
  rw [cmp32_eq (by split <;> omega) (by decide)]
  by_cases hl : u32At m.dmem (wP m) o < 2 <;> simp [hl] <;> omega

theorem aeOk_eval (hpre : Pre m) {t : Nat} :
    aeOk.eval (E k m t) = !decide (u32At m.dmem (wP m) 36 < 2) := by
  have h : (SBool.cmp .ult .W32 (ld 36) (.lit 2)).eval (E k m t) = decide (u32At m.dmem (wP m) 36 < 2) :=
    ultLit_eval (.inl rfl) (ldE hpre (by decide)) (u32_lt hpre (by decide)) (by decide)
  show (!(SBool.cmp .ult .W32 (ld 36) (.lit 2)).eval (E k m t)) = _
  rw [h]

omit [XHostV] [AllocModel] in
theorem wg {j : Nat} (hj : j < 10) : ((wl m).drop 1).getD j 0 = u32At m.dmem (wP m) (4 * (j + 1)) := by
  unfold wl
  simp [List.getD_eq_getElem?_getD, hj]

/-- **A case's meaning**: its fixed conditions hold, the model's checks are `okA`'s. -/
theorem sem (hpre : Pre m) {t : Nat} (ht : t ∈ pureTags) (hc : caseOf m = t) :
    CondsOk (E k m t) (asmA t) ∧ (hintOk ((wl m).drop 1) = true ↔ CondsOk (E k m t) (okA t)) := by
  have g0 := wg (m := m) (j := 0) (by decide)
  have g1 := wg (m := m) (j := 1) (by decide)
  have g2 := wg (m := m) (j := 2) (by decide)
  have g8 := wg (m := m) (j := 8) (by decide)
  have tg := tagGt_eval (k := k) (t := t) hpre
  have d8 := dOk_eval (k := k) (t := t) hpre (o := 8) (by decide)
  have d12 := dOk_eval (k := k) (t := t) hpre (o := 12) (by decide)
  have ae := aeOk_eval (k := k) (t := t) hpre
  unfold caseOf at hc
  simp only [pureTags, List.mem_cons, List.not_mem_nil, or_false] at ht
  by_cases hu : u32At m.dmem (wP m) 4 < 16
  · simp only [hu, ↓reduceIte] at hc
    rw [hc] at g0 tg
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | omega | simp_all [asmA, okA, CondsOk, AllOf, hintOk]
  · simp only [hu, ↓reduceIte] at hc
    subst hc
    unfold hintOk
    rw [g0]
    split <;> simp_all [asmA, okA, CondsOk, AllOf] <;> omega

end

end

end X86.Auto.Hint
