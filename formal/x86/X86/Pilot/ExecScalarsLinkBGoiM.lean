module

public import X86.Pilot.ExecScalarsLinkB1Inv
public import X86.Pilot.GPowMap

/-!
# `cpu::execute::execute_scalars`: `get_or_insert` on the decoded links

The decoder's map (`mapOf`) has its slots past the size empty. `get_or_insert`'s value reads only the slots below the
size (`valOut_congr`); its table has the slots past the new size empty when the old one has (`tblOut_none`, through
the rehash: `rehashT_none`). `mapOf_step`: the map decoded after `get_or_insert` is the model's step on the map
decoded before.
-/

namespace X86.Pilot.ExecScalarsLink

open X86 X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.GetOrInsert X86.Pilot.GPowX

@[expose] public section

/-- The value read through slots below the size. -/
theorem valOut_congr {t u : Tbl} {n len : Nat} (hp : n ≠ 0 → n = 2 ^ n.log2) (hl : n < 2 ^ 64)
    (h : ∀ j < n, u j = t j) (key v : BitVec 64) : valOut u n len key v = valOut t n len key v := by
  by_cases hg : grows n len
  · have e : tbl1 u n len = tbl1 t n len := by
      unfold tbl1
      simp only [hg, ↓reduceIte]
      exact rehashT_congr h
    have ej : j1 u n len key = j1 t n len key := by
      unfold j1
      rw [e]
    unfold valOut
    rw [e, ej]
  · have hn : n ≠ 0 := by
      unfold grows at hg
      omega
    have e1 : ∀ j < n, tbl1 u n len j = tbl1 t n len j := by
      unfold tbl1
      simp only [hg, ↓reduceIte]
      exact h
    have hn1 : n1 n len = n := by
      unfold n1
      simp only [hg, ↓reduceIte]
    have ej : j1 u n len key = j1 t n len key := by
      unfold j1
      rw [hn1]
      exact slotT_congr (hp hn) (by omega) hl e1
    have hjl : j1 t n len key < n := by
      unfold j1
      rw [hn1]
      exact slotT_lt (hp hn) (by omega) hl
    unfold valOut
    rw [ej, e1 _ hjl]

/-- The rehash leaves the slots past its size empty. -/
theorem rehashT_none {t : Tbl} {sz : Nat} (hp : sz = 2 ^ sz.log2) (h0 : 0 < sz) (hl : sz < 2 ^ 64) :
    ∀ i j, sz ≤ j → rehashT t sz i j = none
  | 0, _, _ => rfl
  | i + 1, j, hj => by
    have ih := rehashT_none (t := t) hp h0 hl i j hj
    rcases ht : t i with _ | ⟨k, v⟩
    · simp only [rehashT, ht]
      exact ih
    · simp only [rehashT, ht]
      have hs : ¬j = slotT (rehashT t sz i) sz k := by
        have := slotT_lt (t := rehashT t sz i) (key := k) hp h0 hl
        omega
      unfold setT
      simp only [hs, ↓reduceIte]
      exact ih

/-- **The final table** has the slots past the new size empty, when the old one has. -/
theorem tblOut_none {t : Tbl} {n len : Nat} (ht : ∀ j, n ≤ j → t j = none)
    (hp1 : n1 n len = 2 ^ (n1 n len).log2) (h1 : 0 < n1 n len) (hl1 : n1 n len < 2 ^ 64) (key v : BitVec 64) :
    ∀ j, n1 n len ≤ j → tblOut t n len key v j = none := by
  intro j hj
  have hT : tbl1 t n len j = none := by
    unfold tbl1
    by_cases hg : grows n len
    · simp only [hg, ↓reduceIte]
      have e : n1 n len = newSize n := by
        unfold n1
        simp only [hg, ↓reduceIte]
      rw [e] at hp1 h1 hl1 hj
      exact rehashT_none hp1 h1 hl1 n j hj
    · simp only [hg, ↓reduceIte]
      have e : n1 n len = n := by
        unfold n1
        simp only [hg, ↓reduceIte]
      rw [e] at hj
      exact ht j hj
  have hjl : j1 t n len key < n1 n len := by
    unfold j1
    exact slotT_lt hp1 h1 hl1
  unfold tblOut
  rcases hm : tbl1 t n len (j1 t n len key) with _ | x
  · dsimp only
    unfold setT
    have hs : ¬j = j1 t n len key := by omega
    simp only [hs, ↓reduceIte]
    exact hT
  · exact hT

variable [X86.AllocModel]

/-- **The decoded map after `get_or_insert`** is the model's step on the decoded map before. -/
theorem mapOf_step {d d' : DataMem} {h : BitVec 64} (hk : MapOk d h)
    (hp1 : n1 (mN d h) (mL d h) = 2 ^ (n1 (mN d h) (mL d h)).log2) (h1 : 0 < n1 (mN d h) (mL d h))
    (hl1 : n1 (mN d h) (mL d h) < 2 ^ 64) {key v : BitVec 64} (hs : MapIs d' h (stepM (stOf d h) key v)) :
    mapOf d' h = stepM (mapOf d h) key v := by
  have hm0 : MapIs d h (mapOf d h) := ⟨rfl, rfl, fun j hj => by
    have hj' : j < mN d h := hj
    show view d (mP d h) j = if j < mN d h then view d (mP d h) j else none
    simp only [hj', ↓reduceIte]⟩
  obtain ⟨e1, e2, e3⟩ := MapIs.step hm0 hk.pow (show mN d h < 2 ^ 64 by have := hk.big; omega) hs
  have hnone : ∀ j, mN d h ≤ j → (mapOf d h).1 j = none := fun j hj => by
    show (if j < mN d h then view d (mP d h) j else none) = none
    simp only [show ¬j < mN d h by omega, ↓reduceIte]
  refine Prod.ext (funext fun j => ?_) (Prod.ext e1 e2)
  show (if j < mN d' h then view d' (mP d' h) j else none) = _
  by_cases hj : j < mN d' h
  · simp only [hj, ↓reduceIte]
    exact e3 j (by rw [← e1]; exact hj)
  · simp only [hj, ↓reduceIte]
    exact (tblOut_none hnone hp1 h1 hl1 key v j (by
      have : mN d' h = n1 (mN d h) (mL d h) := e1
      omega)).symm

end

end X86.Pilot.ExecScalarsLink
