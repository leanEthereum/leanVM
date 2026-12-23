module

public import LeanVM.Ram.Code.Basic
import LeanVM.Ram.Repr
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Basic
import Batteries.Tactic.PermuteGoals
import Mathlib.Data.Nat.Basic

/-!
# Arrays at the heap pointer

A record allocated at the heap pointer represents an array (`valRep_alloc`); `fill_spec` writes its
entries. The loops of `arrayOfList` (`OfListInv`, `ofList_loop`) and `arrayToList` (`ToListInv`).
-/

namespace LeanVM.Ram

open LeanVM.Ram.Lang (MachineValue MachineProgram Term PrimitiveOperation limbs_mono one_le_limbs)
open LeanVM.CostMachine (Instruction Program State Op limbs)

@[expose] public section

/-- A record allocated at `h₀`: its size, then entries representing the array's (over the old
frozen cells, in the old memory `m₀`, which `m` keeps below `h₀`). -/
theorem valRep_alloc {L : Layout} {D : ℕ → Prop} {m m₀ : ℕ → ℕ} {h₀ n : ℕ}
    {ys : Array MachineValue} (hD : ∀ x, D x → regEnd ≤ x ∧ x < h₀)
    (hkeep : ∀ x, regEnd ≤ x → x < h₀ → m x = m₀ x) (hn : n = ys.size + 1) (hsz : m h₀ = ys.size)
    (hent : ∀ k w, ys.toList[k]? = some w → ValRep L D m₀ (m (h₀ + 1 + k)) w) :
    ValRep L (fun x ↦ D x ∨ (h₀ ≤ x ∧ x < h₀ + n)) m h₀ (.array ys) := by
  have he : Extends D (fun x ↦ D x ∨ (h₀ ≤ x ∧ x < h₀ + n)) m₀ m := fun x hx ↦
    ⟨.inl hx, hkeep x (hD x hx).1 (hD x hx).2⟩
  refine .array (.inr ⟨le_rfl, by omega⟩) hsz (fieldsRep_iff.2 fun k w hk ↦ ⟨.inr ⟨by omega, ?_⟩,
    (hent k w hk).mono he⟩)
  have := (List.getElem?_eq_some_iff.1 hk).1
  simp only [Array.length_toList] at this
  omega

section Arrays

variable {Q : Program} {L : Layout} {Hmax a : ℕ} {D : ℕ → Prop} {s : State} {dest : Dest}

/-- `arrayReplicate`'s loop at `p + 7`: `n` copies of `m[rB]` from `δ` on. -/
theorem fill_spec {s : State} {p δ n w H : ℕ}
    (hc : CodeAt Q p (primBodyI L .arrayReplicate p dest)) (hpc : s.pc = p + 7)
    (hD : s.m rD = δ) (hE : s.m rE = δ + n) (hB : s.m rB = w) (h1 : s.m rOne = 1)
    (hreg : regEnd ≤ δ) (hH : δ + n ≤ H) (ha : limbs H ≤ a) :
    RunsTo Q s (n * (3 * a + 2) + a + 2) fun s' ↦ s'.pc = p + 10 ∧
      (∀ k, k < n → s'.m (δ + k) = w) ∧
      ∀ x, x ≠ rD → x ≠ rC → x ≠ rT → x < δ ∨ δ + n ≤ x → s'.m x = s.m x := by
  have ha1 : 1 ≤ a := (one_le_limbs _).trans ha
  let I : ℕ → State → Prop := fun r s₁ ↦ ∃ j, j + r = n ∧ s₁.pc = p + 7 ∧ s₁.m rD = δ + j ∧
    s₁.m rE = δ + n ∧ s₁.m rB = w ∧ s₁.m rOne = 1 ∧ (∀ k, k < j → s₁.m (δ + k) = w) ∧
    (∀ x, x ≠ rD → x ≠ rC → x ≠ rT → x < δ ∨ δ + j ≤ x → s₁.m x = s.m x) ∧
    s₁.cost ≤ s.cost + j * (3 * a + 2)
  have hround : ∀ r s₁, I (r + 1) s₁ → Reaches Q s₁ (I r) := by
    rintro r s₁ ⟨j, hj, hpc₁, hD₁, hE₁, hB₁, h1₁, hcp, hkeep, hcost⟩
    have hlt : δ + j < δ + n := by omega
    have hrun : RunsTo Q s₁ (3 * a + 2) fun s₂ ↦ s₂.pc = p + 7 ∧ s₂.m rD = δ + (j + 1) ∧
        s₂.m rE = δ + n ∧ s₂.m rB = w ∧ s₂.m rOne = 1 ∧
        (∀ k, k < j + 1 → s₂.m (δ + k) = w) ∧
        (∀ x, x ≠ rD → x ≠ rC → x ≠ rT → x < δ ∨ δ + (j + 1) ≤ x → s₂.m x = s.m x) := by
      code_norm hc
      rstep hc 7 a [hpc₁, hD₁, hE₁]
      rstep hc 8 1 []
      rstep hc 9 1 [hD₁, hE₁, hlt]
      rstep hc 5 a [hD₁, hE₁, hlt, hB₁]
      rstep hc 6 a [hD₁, hE₁, hlt, hB₁, h1₁]
      refine RunsTo.stop ⟨by step_close [], by step_close [hD₁, h1₁], by step_close [hE₁],
        by step_close [hB₁], by step_close [h1₁], fun k hk ↦ ?_, fun x h₁ h₂ h₃ h₄ ↦ ?_⟩
      · by_cases hkj : k = j
        · subst hkj; step_simp [hD₁, hB₁]
        · step_simp [hD₁]
          exact hcp k (by omega)
      · step_simp [hD₁]
        exact hkeep x h₁ h₂ h₃ (by omega)
    exact Reaches.mono hrun fun s₂ ⟨hc₂, h⟩ ↦ ⟨j + 1, by omega, h.1, h.2.1, h.2.2.1, h.2.2.2.1,
      h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2, by
        have : (j + 1) * (3 * a + 2) = j * (3 * a + 2) + (3 * a + 2) := Nat.succ_mul _ _
        omega⟩
  have hexit : ∀ s₁, I 0 s₁ → Reaches Q s₁ fun s' ↦
      s'.cost ≤ s.cost + (n * (3 * a + 2) + a + 2) ∧ s'.pc = p + 10 ∧
      (∀ k, k < n → s'.m (δ + k) = w) ∧
      ∀ x, x ≠ rD → x ≠ rC → x ≠ rT → x < δ ∨ δ + n ≤ x → s'.m x = s.m x := by
    rintro s₁ ⟨j, hj, hpc₁, hD₁, hE₁, hB₁, h1₁, hcp, hkeep, hcost⟩
    have hjn : j = n := by omega
    subst j
    have hge : ¬ δ + n < δ + n := Nat.lt_irrefl _
    have hrun : RunsTo Q s₁ (a + 2) fun s₂ ↦ s₂.pc = p + 10 ∧
        (∀ k, k < n → s₂.m (δ + k) = w) ∧
        ∀ x, x ≠ rD → x ≠ rC → x ≠ rT → x < δ ∨ δ + n ≤ x → s₂.m x = s.m x := by
      code_norm hc
      rstep hc 7 a [hpc₁, hD₁, hE₁]
      rstep hc 8 1 []
      rstep hc 9 1 [hD₁, hE₁, hge]
      refine RunsTo.stop ⟨by step_close [], fun k hk ↦ ?_, fun x h₁ h₂ h₃ h₄ ↦ ?_⟩
      · step_simp []; exact hcp k hk
      · step_simp []; exact hkeep x h₁ h₂ h₃ h₄
    exact Reaches.mono hrun fun s₂ ⟨hc₂, h⟩ ↦ ⟨by omega, h⟩
  have h0 : I n s := ⟨0, by omega, hpc, by simp [hD], hE, hB, h1,
    fun k hk ↦ absurd hk (Nat.not_lt_zero _), fun _ _ _ _ _ ↦ rfl, by simp⟩
  exact Reaches.loop I hround hexit n s h0

/-- A list value: `nil`, or a `cons` of a head and a list value. -/
theorem toList?_cases {l : MachineValue} {xs : List MachineValue} (h : l.toList? = some xs) :
    (l = .constructor 0 [] ∧ xs = []) ∨
      ∃ x r ys, l = .constructor 1 [x, r] ∧ r.toList? = some ys ∧ xs = x :: ys := by
  unfold MachineValue.toList? at h
  split at h
  · cases h; exact .inl ⟨rfl, rfl⟩
  · rename_i x r
    obtain ⟨ys, hys, rfl⟩ := Option.map_eq_some_iff.1 h
    exact .inr ⟨x, r, ys, rfl, hys, rfl⟩
  · cases h

/-- `arrayOfList`'s loop head at `p + 1` from `s`, `r` entries left: the rest of the list at
`rA`, the heads so far written from `h₀ + 1` on. -/
abbrev OfListInv (L : Layout) (D : ℕ → Prop) (s : State) (p h₀ n a : ℕ) (xs : List MachineValue)
    (r : ℕ) (s₁ : State) : Prop :=
  ∃ j l', j + r = n ∧ s₁.pc = p + 1 ∧
    s₁.m rD = h₀ + 1 + j ∧ ValRep L D s.m (s₁.m rA) l' ∧ l'.toList? = some (xs.drop j) ∧
    (∀ k u, xs[k]? = some u → k < j → ValRep L D s.m (s₁.m (h₀ + 1 + k)) u) ∧
    (∀ x, x ≠ rD → x ≠ rC → x ≠ rT → x ≠ rV → x ≠ rA → x < h₀ + 1 ∨ h₀ + 1 + j ≤ x →
      s₁.m x = s.m x) ∧
    s₁.cost ≤ s.cost + j * (7 * a + 4)

/-- The cells `arrayOfList`'s loop keeps. -/
theorem ofList_keep {s s₁ : State} {h₀ j : ℕ}
    (hk : ∀ x, x ≠ rD → x ≠ rC → x ≠ rT → x ≠ rV → x ≠ rA → x < h₀ + 1 ∨ h₀ + 1 + j ≤ x →
      s₁.m x = s.m x) (x : ℕ) (hx : regEnd ≤ x) (hx' : x < h₀) : s₁.m x = s.m x :=
  hk x (by reg_omega) (by reg_omega) (by reg_omega) (by reg_omega) (by reg_omega) (.inl (by omega))

/-- A round of `arrayOfList`'s loop: one head copied. -/
theorem ofList_round {s : State} {p h₀ n H : ℕ} {xs : List MachineValue}
    (hc : CodeAt Q p (primBodyI L .arrayOfList p dest)) (ha : limbs H ≤ a)
    (hH : h₀ + 1 + n ≤ H) (hn : xs.length = n) (hDlt : ∀ x, D x → regEnd ≤ x ∧ x < h₀)
    (hP : D (L.poolBase + 1) ∧ D (L.poolBase + 2)) (hp1 : s.m (L.poolBase + 1) = 1)
    (hp2 : s.m (L.poolBase + 2) = 2) (hh : s.m rHP = h₀) (h1 : s.m rOne = 1) (r : ℕ) (s₁ : State)
    (hI : OfListInv L D s p h₀ n a xs (r + 1) s₁) :
    Reaches Q s₁ (OfListInv L D s p h₀ n a xs r) := by
  have ha1 : 1 ≤ a := (one_le_limbs _).trans ha
  have h16 : regEnd ≤ h₀ := (hDlt _ hP.1).1.trans (Nat.le_of_lt (hDlt _ hP.1).2)
  have hP1 := hDlt _ hP.1
  have hP2 := hDlt _ hP.2
  have hkp := @ofList_keep s
  obtain ⟨j, l', hj, hpc₁, hD₁, hl₁, hxs₁, hent, hkeep, hcost⟩ := hI
  obtain ⟨A, hA⟩ : ∃ A, s₁.m rA = A := ⟨_, rfl⟩
  rw [hA] at hl₁
  rcases toList?_cases hxs₁ with ⟨-, hnil⟩ | ⟨x, r', ys, rfl, hys, hcons⟩
  · have := congrArg List.length hnil; simp at this; omega
  obtain ⟨hDA, hA1, hfA⟩ := hl₁.ctor_inv
  obtain ⟨hDA1, hx, hfA'⟩ := hfA.cons_inv
  obtain ⟨hDA2, hr, -⟩ := hfA'.cons_inv
  have hA16 := hDlt _ hDA
  have hA16' := hDlt _ hDA1
  have hA16'' := hDlt _ hDA2
  have hs1 : s₁.m A = 1 := (hkp hkeep A hA16.1 hA16.2).trans hA1
  have hs2 : s₁.m (A + 1) = s.m (A + 1) := hkp hkeep _ hA16'.1 hA16'.2
  have hs3 : s₁.m (A + 2) = s.m (A + 2) := hkp hkeep _ hA16''.1 hA16''.2
  have hq1 : s₁.m (L.poolBase + 1) = 1 := (hkp hkeep _ hP1.1 hP1.2).trans hp1
  have hq2 : s₁.m (L.poolBase + 2) = 2 := (hkp hkeep _ hP2.1 hP2.2).trans hp2
  have h1₁ : s₁.m rOne = 1 := (hkeep _ (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (.inl (by reg_omega))).trans h1
  have hrun : RunsTo Q s₁ (7 * a + 4) fun s₂ ↦ s₂.pc = p + 1 ∧
      s₂.m rD = h₀ + 1 + (j + 1) ∧ s₂.m rA = s.m (A + 2) ∧
      (∀ k u, xs[k]? = some u → k < j + 1 → ValRep L D s.m (s₂.m (h₀ + 1 + k)) u) ∧
      (∀ x, x ≠ rD → x ≠ rC → x ≠ rT → x ≠ rV → x ≠ rA → x < h₀ + 1 ∨ h₀ + 1 + (j + 1) ≤ x →
        s₂.m x = s.m x) := by
    code_norm hc
    rstep hc 1 a [hpc₁, hA, hs1]
    rstep hc 2 1 []
    rstep hc 3 1 [hA, hs1]
    rstep hc 6 a [hA, hq1]
    rstep hc 7 a [hA, hq1, hs2]
    rstep hc 8 a [hA, hq1, hs2, hD₁]
    rstep hc 9 a [hA, hq1, hs2, hD₁, h1₁]
    rstep hc 10 a [hA, hq1, hq2, hs2, hD₁, h1₁]
    rstep hc 11 a [hA, hq1, hq2, hs3, hD₁, h1₁]
    rstep hc 12 1 []
    rstep hc 13 1 [h1₁]
    refine RunsTo.stop ⟨by step_close [], by step_close [hD₁, h1₁], by step_simp [hA, hq2, hs3],
      fun k u hk hkj ↦ ?_, fun y h₁ h₂ h₃ h₄ h₅ h₆ ↦ ?_⟩
    · by_cases hkj' : k = j
      · subst hkj'
        have := congrArg (·[0]?) hcons
        simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero, hk,
          Option.some.injEq] at this
        subst this
        step_simp [hA, hq1, hs2, hD₁]
        exact hx
      · step_simp [hA, hq1, hs2, hD₁]
        exact hent k u hk (by omega)
    · step_simp [hA, hq1, hs2, hD₁]
      exact hkeep y h₁ h₂ h₃ h₄ h₅ (by omega)
  have hd : xs.drop (j + 1) = ys := by
    have := congrArg (List.drop 1) hcons
    simpa [List.drop_drop, Nat.add_comm] using this
  exact Reaches.mono hrun fun s₂ ⟨hc₂, h₁, h₂, h₃, h₄, h₅⟩ ↦
    ⟨j + 1, r', by omega, h₁, h₂, by rw [h₃]; exact hr, by rw [hd]; exact hys, h₄, h₅, by
      have : (j + 1) * (7 * a + 4) = j * (7 * a + 4) + (7 * a + 4) := Nat.succ_mul _ _
      omega⟩

/-- The end of `arrayOfList`'s loop: the size written. -/
theorem ofList_exit {s : State} {p h₀ n H : ℕ} {xs : List MachineValue}
    (hc : CodeAt Q p (primBodyI L .arrayOfList p dest)) (ha : limbs H ≤ a)
    (hH : h₀ + 1 + n ≤ H) (hn : xs.length = n) (hDlt : ∀ x, D x → regEnd ≤ x ∧ x < h₀)
    (hP : D (L.poolBase + 1) ∧ D (L.poolBase + 2)) (hh : s.m rHP = h₀) (h1 : s.m rOne = 1)
    (s₁ : State)
    (hI : OfListInv L D s p h₀ n a xs 0 s₁) :
    Reaches Q s₁ fun s' ↦
      s'.cost ≤ s.cost + (n * (7 * a + 4) + 4 * a + 4) ∧ s'.pc = p + 17 ∧
      s'.m rD = h₀ + 1 + n ∧ s'.m h₀ = n ∧
      (∀ k u, xs[k]? = some u → ValRep L D s.m (s'.m (h₀ + 1 + k)) u) ∧
      ∀ x, x ≠ rD → x ≠ rC → x ≠ rT → x ≠ rV → x ≠ rA → x < h₀ ∨ h₀ + 1 + n ≤ x →
        s'.m x = s.m x := by
  have ha1 : 1 ≤ a := (one_le_limbs _).trans ha
  have h16 : regEnd ≤ h₀ := (hDlt _ hP.1).1.trans (Nat.le_of_lt (hDlt _ hP.1).2)
  have hP1 := hDlt _ hP.1
  have hP2 := hDlt _ hP.2
  have hkp := @ofList_keep s
  obtain ⟨j, l', hj, hpc₁, hD₁, hl₁, hxs₁, hent, hkeep, hcost⟩ := hI
  have hjn : j = n := by omega
  subst j
  obtain ⟨A, hA⟩ : ∃ A, s₁.m rA = A := ⟨_, rfl⟩
  rw [hA] at hl₁
  rw [List.drop_eq_nil_of_le (by omega)] at hxs₁
  rcases toList?_cases hxs₁ with ⟨rfl, -⟩ | ⟨x, r', ys, -, -, hcons⟩
  swap
  · cases hcons
  obtain ⟨hDA, hA0, -⟩ := hl₁.ctor_inv
  have hA16 := hDlt _ hDA
  have hs0 : s₁.m A = 0 := (hkp hkeep A hA16.1 hA16.2).trans hA0
  have h1₁ : s₁.m rOne = 1 := (hkeep _ (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (.inl (by reg_omega))).trans h1
  have hh₁ : s₁.m rHP = h₀ := (hkeep _ (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (.inl (by reg_omega))).trans hh
  have hrun : RunsTo Q s₁ (4 * a + 4) fun s₂ ↦ s₂.pc = p + 17 ∧
      s₂.m rD = h₀ + 1 + n ∧ s₂.m h₀ = n ∧
      (∀ k u, xs[k]? = some u → ValRep L D s.m (s₂.m (h₀ + 1 + k)) u) ∧
      ∀ x, x ≠ rD → x ≠ rC → x ≠ rT → x ≠ rV → x ≠ rA → x < h₀ ∨ h₀ + 1 + n ≤ x →
        s₂.m x = s.m x := by
    code_norm hc
    rstep hc 1 a [hpc₁, hA, hs0]
    rstep hc 2 1 []
    rstep hc 3 1 [hA, hs0]
    rstep hc 4 1 []
    rstep hc 5 1 [h1₁]
    rstep hc 14 a [hD₁, hh₁]
    rstep hc 15 a [hD₁, hh₁, h1₁]
    rstep hc 16 a [hD₁, hh₁, h1₁]
    refine RunsTo.stop ⟨by step_close [], by step_close [hD₁], by step_close [hD₁, hh₁, h1₁],
      fun k u hk ↦ ?_, fun y h₁ h₂ h₃ h₄ h₅ h₆ ↦ ?_⟩
    · have hkn := (List.getElem?_eq_some_iff.1 hk).1
      step_simp [hh₁]
      exact hent k u hk (by omega)
    · step_simp [hh₁]
      exact hkeep y h₁ h₂ h₃ h₄ h₅ (by omega)
  exact Reaches.mono hrun fun s₂ ⟨hc₂, h⟩ ↦ ⟨by omega, h⟩

/-- `arrayOfList`'s loop from `p + 1`, the list at `rA`: its heads written from `h₀ + 1` on,
then the size at `h₀`. -/
theorem ofList_loop {s : State} {p h₀ n H : ℕ} {l : MachineValue} {xs : List MachineValue}
    (hc : CodeAt Q p (primBodyI L .arrayOfList p dest)) (ha : limbs H ≤ a)
    (hH : h₀ + 1 + n ≤ H) (hn : xs.length = n) (hDlt : ∀ x, D x → regEnd ≤ x ∧ x < h₀)
    (hP : D (L.poolBase + 1) ∧ D (L.poolBase + 2)) (hp1 : s.m (L.poolBase + 1) = 1)
    (hp2 : s.m (L.poolBase + 2) = 2) (hh : s.m rHP = h₀) (h1 : s.m rOne = 1) (hpc : s.pc = p + 1)
    (hD : s.m rD = h₀ + 1)
    (hl : ValRep L D s.m (s.m rA) l) (hxs : l.toList? = some xs) :
    RunsTo Q s (n * (7 * a + 4) + 4 * a + 4) fun s' ↦ s'.pc = p + 17 ∧ s'.m rD = h₀ + 1 + n ∧
      s'.m h₀ = n ∧ (∀ k u, xs[k]? = some u → ValRep L D s.m (s'.m (h₀ + 1 + k)) u) ∧
      ∀ x, x ≠ rD → x ≠ rC → x ≠ rT → x ≠ rV → x ≠ rA → x < h₀ ∨ h₀ + 1 + n ≤ x →
        s'.m x = s.m x :=
  Reaches.loop (OfListInv L D s p h₀ n a xs)
    (ofList_round hc ha hH hn hDlt hP hp1 hp2 hh h1)
    (ofList_exit hc ha hH hn hDlt hP hh h1) n s
    ⟨0, l, by omega, hpc, by simp [hD], hl, by simpa using hxs,
      fun _ _ _ h ↦ absurd h (Nat.not_lt_zero _), fun _ _ _ _ _ _ _ ↦ rfl, by simp⟩

/-- `arrayToList`'s loop head at `p + 15` from `s`, `r` entries left: the cons records of the
entries from `r` on, at `[h₀, h₀ + 3j)`, the list at `rP`. -/
abbrev ToListInv (L : Layout) (D : ℕ → Prop) (s : State) (p q h₀ n a c₀ : ℕ)
    (xs : Array MachineValue) (r : ℕ) (s₁ : State) : Prop :=
  ∃ j, j + r = n ∧ s₁.pc = p + 15 ∧ s₁.m rS = q + r ∧ s₁.m rB = q ∧ s₁.m rHP = h₀ + 3 * j ∧
    ValRep L (fun x ↦ D x ∨ (h₀ ≤ x ∧ x < h₀ + 3 * j)) s₁.m (s₁.m rP)
      (MachineValue.ofList (xs.toList.drop r)) ∧
    (∀ x, x < rHP ∨ x = rFP ∨ (regEnd ≤ x ∧ x < h₀) → s₁.m x = s.m x) ∧
    s₁.cost ≤ c₀ + j * (10 * a + 2)

end Arrays

end

end LeanVM.Ram
