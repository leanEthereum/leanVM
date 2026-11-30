module

public import X86.Pilot.FvPGOpRegs

/-!
# `leanvm_fv_prove`'s guest: the dispatch's cases

`Case L w t v`: the dispatch's walk `wd t v` for a record `w` with `L` bytes left (`t = 6`: fewer than 48 bytes or
an unknown tag; else the tag, and for tags 3 and 5 the enum's index capped at 3). `EnvF`: what the walk's conditions
read (`fill`'s AL, the record's words). From a leaf's conditions: `fails_sem` (an error leaf's record fails `op`),
`ok_sem` (at 92 it passes), `ref_sem` (the cuts at 67, 81, 154 are not reached). `opR_none`: the model's read fails.
-/

namespace X86.Pilot.FvPG

open X86 X86.Sym X86.Code X86.Pilot.FvPModel X86.Pilot.FvPGOpWalks

@[expose] public section

/-! ## The model -/

theorem opOk_iff (w : List Nat) : opOk w = true ↔ w.getD 0 0 < 6 ∧ (w.getD 0 0 = 3 → w.getD 4 0 < 3) ∧
    (w.getD 0 0 = 5 → w.getD 9 0 < 2 ∧ w.getD 10 0 < 2 ∧ w.getD 11 0 < 3) := by
  unfold opOk
  split <;> simp_all <;> omega

/-- **The record's read fails**: fewer than 48 bytes, or `op` rejects its words. -/
theorem opR_none {g : List UInt8} (h : g.length < 48 ∨ (48 ≤ g.length ∧ opOk (opW g) = false)) :
    opR.run g = none := by
  rcases h with h | ⟨h48, hf⟩
  · exact opR_short h
  · rw [opR_run h48, hf]; rfl

/-- The record's words are `u32`s. -/
theorem opW_lt (g : List UInt8) (j : Nat) : (opW g).getD j 0 < 2 ^ 32 := by
  unfold opW
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases h : (chunks 4 12 (g.take (4 * 12)))[j]? with
  | none => simp
  | some c =>
    have hc := FvPHd.chunks_le 12 _ c (List.mem_of_getElem? h)
    have := natOfBytes_lt c
    simp only [Option.map_some, Option.getD_some]
    exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega))

/-! ## The cases -/

/-- **The dispatch's case** `(t, v)` for the record `w` with `L` bytes left. -/
structure Case (L : Nat) (w : List Nat) (t v : Nat) : Prop where
  ok : t ≠ 6 → 48 ≤ L ∧ w.getD 0 0 = t
  bad : t = 6 → L < 48 ∨ 6 ≤ w.getD 0 0
  t7 : t < 7
  v3 : t = 3 → v = min (w.getD 4 0) 3
  v5 : t = 5 → v = min (w.getD 11 0) 3
  v0 : t ≠ 3 → t ≠ 5 → v = 0

theorem case_ex (L : Nat) (w : List Nat) : ∃ t v, Case L w t v := by
  by_cases h : 48 ≤ L ∧ w.getD 0 0 < 6
  · refine ⟨w.getD 0 0, if w.getD 0 0 = 3 then min (w.getD 4 0) 3 else if w.getD 0 0 = 5 then min (w.getD 11 0) 3
      else 0, fun _ => ⟨h.1, rfl⟩, fun e => by omega, by omega, fun e => by rw [iteT e],
      fun e => by rw [iteF (by omega), iteT e], fun e3 e5 => by rw [iteF e3, iteF e5]⟩
  · exact ⟨6, 0, fun e => absurd rfl e, fun _ => by omega, by omega, fun e => by omega, fun e => by omega,
      fun _ _ => rfl⟩

theorem Case.v4 {L : Nat} {w : List Nat} {t v : Nat} (h : Case L w t v) : v < 4 ∧ (t = 3 ∨ t = 5 ∨ v = 0) := by
  by_cases h3 : t = 3
  · have := h.v3 h3; omega
  · by_cases h5 : t = 5
    · have := h.v5 h5; omega
    · have := h.v0 h3 h5; omega

/-- **What the dispatch's conditions read**: `fill`'s AL, the record's words. -/
structure EnvF [Labels] (env : Sym.Env) (L : Nat) (w : List Nat) : Prop where
  al : alZS.eval env = decide (L < 48)
  ld : 48 ≤ L → ∀ j < 12, env.load 0 (1936 + 4 * j) 4 = BitVec.ofNat 64 (w.getD j 0)
  wl : ∀ j, w.getD j 0 < 2 ^ 32

theorem EnvF.big [Labels] {env : Sym.Env} {L : Nat} {w : List Nat} (hE : EnvF env L w) (h48 : 48 ≤ L)
    {wd : Width} (hw : 32 ≤ wd.bits) {j k : Nat} (hj : j < 12) (hk : k < 2 ^ 32) :
    (bigS wd (1936 + 4 * j) k).eval env = decide (k < w.getD j 0) :=
  bigS_eval hw (hE.ld h48 j hj) (hE.wl j) hk

theorem EnvF.al48 [Labels] {env : Sym.Env} {L : Nat} {w : List Nat} (hE : EnvF env L w) {cs : List (SBool × Bool)}
    (hcd : CondsOk env cs) (h : cs.contains (alZS, false) = true) : 48 ≤ L := by
  have := hcd.of_mem (List.contains_iff_mem.mp h)
  rw [hE.al] at this
  simpa using this

/-- A condition `(bigS, b)` of a leaf. -/
theorem EnvF.bigC [Labels] {env : Sym.Env} {L : Nat} {w : List Nat} (hE : EnvF env L w) (h48 : 48 ≤ L)
    {cs : List (SBool × Bool)} (hcd : CondsOk env cs) {wd : Width} (hw : 32 ≤ wd.bits) {j k : Nat} (hj : j < 12)
    (hk : k < 2 ^ 32) {b : Bool} (h : cs.contains (bigS wd (1936 + 4 * j) k, b) = true) :
    decide (k < w.getD j 0) = b := by
  rw [← hE.big h48 hw hj hk]
  exact hcd.of_mem (List.contains_iff_mem.mp h)

/-- **An error leaf's record fails** `op` (or `fill`). -/
theorem fails_sem [Labels] {env : Sym.Env} {L : Nat} {w : List Nat} {t v : Nat} (hc : Case L w t v)
    (hE : EnvF env L w) {cs : List (SBool × Bool)} (hcd : CondsOk env cs) (hf : fails t cs = true) :
    L < 48 ∨ opOk w = false := by
  by_cases h48 : L < 48
  · exact .inl h48
  refine .inr (Bool.eq_false_iff.mpr fun hok => ?_)
  have h48' : 48 ≤ L := by omega
  have hk := (opOk_iff w).mp hok
  unfold fails at hf
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hf
  rcases hf with ((h | ⟨h6, h⟩) | ⟨h3, h⟩) | ⟨h5, (h | h) | h⟩
  · have := hcd.of_mem (List.contains_iff_mem.mp h)
    rw [hE.al] at this
    simp only [decide_eq_true_eq] at this
    omega
  · have := hE.bigC h48' hcd (wd := .W64) (by decide) (j := 0) (by decide) (by decide) h
    simp only [decide_eq_true_eq] at this
    omega
  · have := hE.bigC h48' hcd (wd := .W32) (by decide) (j := 4) (by decide) (by decide) h
    have e := (hc.ok (by omega)).2
    simp only [decide_eq_true_eq] at this
    have := hk.2.1 (by omega)
    omega
  · have := hE.bigC h48' hcd (wd := .W32) (by decide) (j := 9) (by decide) (by decide) h
    have e := (hc.ok (by omega)).2
    simp only [decide_eq_true_eq] at this
    have := (hk.2.2 (by omega)).1
    omega
  · have := hE.bigC h48' hcd (wd := .W32) (by decide) (j := 10) (by decide) (by decide) h
    have e := (hc.ok (by omega)).2
    simp only [decide_eq_true_eq] at this
    have := (hk.2.2 (by omega)).2.1
    omega
  · have := hE.bigC h48' hcd (wd := .W32) (by decide) (j := 11) (by decide) (by decide) h
    have e := (hc.ok (by omega)).2
    simp only [decide_eq_true_eq] at this
    have := (hk.2.2 (by omega)).2.2
    omega

/-- **A leaf at 92 passes** `op`. -/
theorem ok_sem [Labels] {env : Sym.Env} {L : Nat} {w : List Nat} {t v : Nat} (hc : Case L w t v)
    (hE : EnvF env L w) {cs : List (SBool × Bool)} (hcd : CondsOk env cs) (ha : cs.contains (alZS, false) = true)
    (h5 : !(t = 5) || (cs.contains (bigS .W32 1972 1, false) && cs.contains (bigS .W32 1976 1, false)) = true)
    (h6 : t ≠ 6) (hv : !(t = 3 ∨ t = 5) || decide (v < 3) = true) :
    48 ≤ L ∧ opOk w = true ∧ w.getD 0 0 = t ∧ t < 6 ∧ (t = 3 → v = w.getD 4 0) ∧ (t = 5 → v = w.getD 11 0) ∧
      (t = 3 ∨ t = 5 → v < 3) := by
  have h48 := hE.al48 hcd ha
  have e := (hc.ok h6).2
  have ht := hc.t7
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at hv
  have hv' : t = 3 ∨ t = 5 → v < 3 := fun h => hv.resolve_left (by simp [h])
  have v3 : t = 3 → v = w.getD 4 0 := fun h => by have := hc.v3 h; have := hv' (.inl h); omega
  have v5 : t = 5 → v = w.getD 11 0 := fun h => by have := hc.v5 h; have := hv' (.inr h); omega
  refine ⟨h48, (opOk_iff w).mpr ⟨by omega, fun h => ?_, fun h => ?_⟩, e, by omega, v3, v5, hv'⟩
  · have := v3 (by omega); have := hv' (.inl (by omega)); omega
  · have ht5 : t = 5 := by omega
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Bool.and_eq_true,
      decide_eq_true_eq] at h5
    have h5' := h5.resolve_left (by simp [ht5])
    have a := hE.bigC h48 hcd (wd := .W32) (by decide) (j := 9) (by decide) (by decide) h5'.1
    have b := hE.bigC h48 hcd (wd := .W32) (by decide) (j := 10) (by decide) (by decide) h5'.2
    simp only [decide_eq_false_iff_not] at a b
    have := v5 ht5; have := hv' (.inr ht5)
    omega

/-- **The cuts at 67, 81, 154 are not reached.** -/
theorem ref_sem [Labels] {env : Sym.Env} {L : Nat} {w : List Nat} {t v : Nat} (hc : Case L w t v)
    (hE : EnvF env L w) {lf : Leaf} (hcd : CondsOk env lf.conds)
    (h : ((lf.stop = .at 67 && t == 6 && lf.conds.contains (alZS, false) &&
        lf.conds.contains (bigS .W64 1936 5, false)) ||
      (lf.stop = .at 81 && t == 3 && v == 3 && lf.conds.contains (bigS .W32 1952 2, false)) ||
      (lf.stop = .at 154 && t == 5 && v == 3 && lf.conds.contains (bigS .W32 1980 2, false))) = true) : False := by
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with (⟨⟨⟨-, h6⟩, ha⟩, hb⟩ | ⟨⟨⟨-, h3⟩, hv⟩, hb⟩) | ⟨⟨⟨-, h5⟩, hv⟩, hb⟩
  · have h48 := hE.al48 hcd ha
    have hb' := hE.bigC h48 hcd (wd := .W64) (by decide) (j := 0) (by decide) (by decide) hb
    have := hc.bad h6
    simp only [decide_eq_false_iff_not] at hb'
    omega
  · have h48 := (hc.ok (by omega)).1
    have hb' := hE.bigC h48 hcd (wd := .W32) (by decide) (j := 4) (by decide) (by decide) hb
    have := hc.v3 h3
    simp only [decide_eq_false_iff_not] at hb'
    omega
  · have h48 := (hc.ok (by omega)).1
    have hb' := hE.bigC h48 hcd (wd := .W32) (by decide) (j := 11) (by decide) (by decide) hb
    have := hc.v5 h5
    simp only [decide_eq_false_iff_not] at hb'
    omega

end

end X86.Pilot.FvPG
