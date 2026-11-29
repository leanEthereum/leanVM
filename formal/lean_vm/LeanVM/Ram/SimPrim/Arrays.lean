module

public import LeanVM.Ram.SimPrim.Loops

/-!
# A primitive's own code: the arrays built at the heap pointer

`arraySet`, `arrayPush`, `arrayAppend`, `arrayExtract`, `arrayReplicate`, `arrayOfList`,
`arrayToList`.
-/

namespace LeanVM.Ram

open LeanVM.Cost (MachineValue MachineProgram Term PrimitiveOperation limbs_mono one_le_limbs)
open LeanVM.Machine (Instruction Program State Op limbs)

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

/-- `arraySet` in bounds, after the first copy loop: the new entry, the rest copied. -/
theorem set_tail {xs : Array MachineValue} {i : ℕ} {v : MachineValue} {s₂ : State}
    {p h₀ w : ℕ} (hc : CodeAt Q s.pc (primBodyI L .arraySet s.pc dest)) (ha : limbs Hmax ≤ a)
    (hi : i < xs.size) (hlt : p + xs.size < h₀) (hp16 : regEnd ≤ p)
    (hroom : h₀ + (xs.size + 1) ≤ Hmax) (hDlt : ∀ x, D x → regEnd ≤ x ∧ x < h₀)
    (hf : FieldsRep L D s.m (p + 1) xs.toList) (hG : ValRep L D s.m w v)
    (hpc₂ : s₂.pc = s.pc + 18) (hS₂ : s₂.m rS = p + 1 + i) (hD₂ : s₂.m rD = h₀ + 1 + i)
    (hB₂ : s₂.m rB = i) (hM₂ : s₂.m rM = xs.size) (hA₂ : s₂.m rA = p) (hG₂ : s₂.m rG = w)
    (h1₂ : s₂.m rOne = 1) (hsz₂ : s₂.m h₀ = xs.size)
    (hcp : ∀ k, k < i → s₂.m (h₀ + 1 + k) = s.m (p + 1 + k))
    (hkeep : ∀ x, x < rT ∨ regEnd ≤ x → x < h₀ ∨ h₀ + 1 + i ≤ x → s₂.m x = s.m x) :
    RunsTo Q s₂ (7 * a + 6 + (xs.size - i - 1) * (5 * a + 2)) fun s₃ ↦ s₃.pc = s.pc + 37 ∧
      (∀ x, x < rT ∨ regEnd ≤ x → x < h₀ ∨ h₀ + (xs.size + 1) ≤ x → s₃.m x = s.m x) ∧
      s₃.m rD = h₀ + (xs.size + 1) ∧
      ValRep L (fun x ↦ D x ∨ (h₀ ≤ x ∧ x < h₀ + (xs.size + 1))) s₃.m h₀
        (.array (xs.setIfInBounds i v)) := by
  have ha1 : 1 ≤ a := (one_le_limbs _).trans ha
  have h16 : regEnd ≤ h₀ := by omega
  set m := xs.size with hm
  rstep hc 18 a [hpc₂, hB₂, hM₂]
  rstep hc 19 1 []
  rstep hc 20 1 [hB₂, hM₂, hi]
  rstep hc 23 a [hD₂, hG₂]
  rstep hc 24 a [hD₂, hG₂, h1₂]
  rstep hc 25 a [hD₂, hS₂, h1₂]
  rstep hc 26 a [hD₂, hS₂, h1₂, hA₂, hM₂]
  rstep hc 27 a [hD₂, hS₂, h1₂, hA₂, hM₂]
  refine RunsTo.seq (copyLoop_runsTo (p := s.pc + 28) (σ := p + 1 + i + 1) (n := m - i - 1)
    (δ := h₀ + 1 + i + 1) (H := Hmax) ((hc.drop 28).take 9) (by step_close [])
    (by step_close [hS₂, h1₂]) (by step_close [hA₂, hM₂, h1₂]) (by step_close [hD₂, h1₂])
    (by step_simp [h1₂]) (by omega) (by omega) (by omega) ha) (c₂ := 0) (fun s₃ h₃ ↦ ?_)
    (by omega)
  obtain ⟨hpc₃, -, hD₃, hcp₃, hkeep₃⟩ := h₃
  have hrest : ∀ x, x < rT ∨ regEnd ≤ x → x < h₀ ∨ h₀ + (m + 1) ≤ x → s₃.m x = s.m x := by
    intro x hx hx'
    keep_rw hkeep₃ x
    step_simp []
    exact hkeep x hx (by omega)
  refine RunsTo.stop ⟨by step_close [hpc₃], hrest, by step_close [hD₃], ?_⟩
  refine valRep_alloc (m₀ := s.m) hDlt (fun x hx hx' ↦ hrest x (.inr hx) (.inl hx'))
    (by simp [hm]) ?_ ?_
  · keep_rw hkeep₃ h₀
    step_simp [hsz₂]
    simp [hm]
  · intro k u hk
    rw [Array.toList_setIfInBounds, List.getElem?_set] at hk
    by_cases hki : i = k
    · subst hki
      simp only [ite_true, Array.length_toList, ← hm, hi, Option.some.injEq] at hk
      subst hk
      keep_rw hkeep₃ (h₀ + 1 + i)
      step_simp [hD₂, hG₂]
      exact hG
    · simp only [hki, ite_false] at hk
      have hkm := (List.getElem?_eq_some_iff.1 hk).1
      simp only [Array.length_toList] at hkm
      by_cases hk' : k < i
      · keep_rw hkeep₃ (h₀ + 1 + k)
        step_simp [hD₂]
        rw [hcp k hk']
        exact (hf.get hk).2
      · rw [show h₀ + 1 + k = h₀ + 1 + i + 1 + (k - i - 1) by omega,
          hcp₃ (k - i - 1) (by omega)]
        step_simp [hD₂]
        rw [hkeep _ (.inr (by omega)) (.inl (by omega)),
          show p + 1 + i + 1 + (k - i - 1) = p + 1 + k by omega]
        exact (hf.get hk).2

/-- `arraySet` in bounds: two copy loops around the new entry. -/
theorem body_set_lt {xs : Array MachineValue} {i : ℕ} {v : MachineValue}
    (pre : BodyPre L Hmax a D s dest) (hc : CodeAt Q s.pc (primBodyI L .arraySet s.pc dest))
    (hA : ValRep L D s.m (s.m rA) (.array xs)) (hB : s.m rB = i)
    (hG : ValRep L D s.m (s.m rG) v) (hroom : s.m rHP + (xs.size + 1) ≤ Hmax)
    (hi : i < xs.size) :
    BodyPost Q L Hmax a D s dest (.array (xs.setIfInBounds i v)) (xs.size + 1) (s.pc + 40) := by
  have ha1 := pre.one_le_a
  have ha := pre.ha
  have hheap := pre.heap_le
  have hrh := pre.regHeap
  have h1 := pre.inv.one
  have hDlt : ∀ x, D x → regEnd ≤ x ∧ x < s.m rHP := fun x hx ↦
    ⟨pre.inv.noReg x hx, Nat.lt_of_not_le fun h ↦ pre.inv.fresh x h hx⟩
  obtain ⟨p, hp⟩ : ∃ p, s.m rA = p := ⟨_, rfl⟩
  obtain ⟨h₀, hh⟩ : ∃ h₀, s.m rHP = h₀ := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, s.m rG = w := ⟨_, rfl⟩
  rw [hp] at hA
  rw [hw] at hG
  rw [hh] at hroom hheap hDlt
  have hlt := hA.array_lt fun x hx ↦ (hDlt x hx).2
  obtain ⟨hDp, hsz, hf⟩ := hA.array_inv
  have hp16 := pre.inv.noReg p hDp
  set m := xs.size with hm
  refine finish_alloc (c := 9 * a + 10 + m * (5 * a + 2)) (n := m + 1) (X := rD) pre
    (by decide) (by decide) (by omega) le_rfl ?_ (hc.drop 37) ?_
  · simp only [hh]
    rstep hc 0 a [hp, hsz]
    rstep hc 1 a [hp, hsz, hh]
    rstep hc 2 a [hp, hsz, hh, h1]
    rstep hc 3 a [hp, hsz, hh, h1]
    rstep hc 4 a [hp, hsz, hh, h1, hB]
    rstep hc 5 1 []
    have hsplit : i * (5 * a + 2) + (m - i - 1) * (5 * a + 2) + (5 * a + 2) = m * (5 * a + 2) := by
      rw [← Nat.add_mul, ← Nat.succ_mul]; congr 1; omega
    rstep hc 6 1 [hp, hsz, hh, h1, hB, hi]
    rstep hc 8 a [hp, hsz, hh, h1, hB, hi]
    refine RunsTo.seq (copyLoop_runsTo (p := s.pc + 9) (σ := p + 1) (n := i) (δ := h₀ + 1)
      (H := Hmax) ((hc.drop 9).take 9) (by step_close []) (by step_simp [hp, h1])
      (by step_simp [hp, h1, hB]) (by step_simp [hh, h1]) (by step_simp [h1]) (by omega)
      (by omega) (by omega) ha) (c₂ := 7 * a + 6 + (m - i - 1) * (5 * a + 2)) (fun s₂ h₂ ↦ ?_)
      (by omega)
    obtain ⟨hpc₂, hS₂, hD₂, hcp₂, hkeep₂⟩ := h₂
    refine set_tail hc ha hi hlt hp16 hroom hDlt hf hG hpc₂ hS₂ hD₂ ?_ ?_ ?_ ?_ ?_ ?_
      (fun k hk ↦ ?_) (fun x hx hx' ↦ ?_)
    · keep_rw hkeep₂ rB; step_simp [hB]
    · keep_rw hkeep₂ rM; step_simp [hp, hsz, hm]
    · keep_rw hkeep₂ rA; step_simp [hp]
    · keep_rw hkeep₂ rG; step_simp [hw]
    · keep_rw hkeep₂ rOne; step_simp [h1]
    · keep_rw hkeep₂ h₀; step_simp [hp, hsz, hm]
    · rw [hcp₂ k hk]; step_simp []
    · keep_rw hkeep₂ x; step_simp []
  · unfold reserve
    have h₁ : m * (5 * a + 2) ≤ m * (20 * a + 16) := Nat.mul_le_mul_left _ (by omega)
    have h₂ : priceFactor a * (m + 1) = m * (20 * a + 16) + (20 * a + 16) := by
      unfold priceFactor; ring
    omega

/-- `arraySet` out of bounds: one copy loop. -/
theorem body_set_ge {xs : Array MachineValue} {i : ℕ} {v : MachineValue}
    (pre : BodyPre L Hmax a D s dest) (hc : CodeAt Q s.pc (primBodyI L .arraySet s.pc dest))
    (hA : ValRep L D s.m (s.m rA) (.array xs)) (hB : s.m rB = i)
    (hroom : s.m rHP + (xs.size + 1) ≤ Hmax)
    (hi : ¬ i < xs.size) :
    BodyPost Q L Hmax a D s dest (.array (xs.setIfInBounds i v)) (xs.size + 1) (s.pc + 40) := by
  have ha1 := pre.one_le_a
  have ha := pre.ha
  have hheap := pre.heap_le
  have hrh := pre.regHeap
  have h1 := pre.inv.one
  have h0 := pre.inv.zero
  have hDlt : ∀ x, D x → regEnd ≤ x ∧ x < s.m rHP := fun x hx ↦
    ⟨pre.inv.noReg x hx, Nat.lt_of_not_le fun h ↦ pre.inv.fresh x h hx⟩
  obtain ⟨p, hp⟩ : ∃ p, s.m rA = p := ⟨_, rfl⟩
  obtain ⟨h₀, hh⟩ : ∃ h₀, s.m rHP = h₀ := ⟨_, rfl⟩
  rw [hp] at hA
  rw [hh] at hroom hheap hDlt
  have hlt := hA.array_lt fun x hx ↦ (hDlt x hx).2
  obtain ⟨hDp, hsz, hf⟩ := hA.array_inv
  have hp16 := pre.inv.noReg p hDp
  set m := xs.size with hm
  refine finish_alloc (c := 9 * a + 10 + m * (5 * a + 2)) (n := m + 1) (X := rD) pre
    (by decide) (by decide) (by omega) le_rfl ?_ (hc.drop 37) ?_
  · simp only [hh]
    rstep hc 0 a [hp, hsz]
    rstep hc 1 a [hp, hsz, hh]
    rstep hc 2 a [hp, hsz, hh, h1]
    rstep hc 3 a [hp, hsz, hh, h1]
    rstep hc 4 a [hp, hsz, hh, h1, hB]
    rstep hc 5 1 []
    rstep hc 6 1 [hp, hsz, hh, h1, hB, hi]
    rstep hc 7 a [hp, hsz, hh, h1, hB, hi, h0]
    rstep hc 8 a [hp, hsz, hh, h1, hB, hi, h0]
    refine RunsTo.seq (copyLoop_runsTo (p := s.pc + 9) (σ := p + 1) (n := m) (δ := h₀ + 1)
      (H := Hmax) ((hc.drop 9).take 9) (by step_close []) (by step_simp [hp, h1])
      (by step_simp [hp, h1, hsz, h0]) (by step_simp [hh, h1]) (by step_simp [h1]) (by omega)
      (by omega) (by omega) ha) (c₂ := a + 4) (fun s₂ h₂ ↦ ?_) (by omega)
    obtain ⟨hpc₂, hS₂, hD₂, hcp₂, hkeep₂⟩ := h₂
    have hB₂ : s₂.m rB = m := by keep_rw hkeep₂ rB; step_simp [hp, hsz, h0]
    have hM₂ : s₂.m rM = m := by keep_rw hkeep₂ rM; step_simp [hp, hsz]
    have h1₂ : s₂.m rOne = 1 := by keep_rw hkeep₂ rOne; step_simp [h1]
    rstep hc 18 a [hpc₂, hB₂, hM₂]
    rstep hc 19 1 []
    rstep hc 20 1 [hB₂, hM₂, Nat.lt_irrefl]
    rstep hc 21 1 []
    rstep hc 22 1 [h1₂]
    have hrest : ∀ x, x < rT ∨ regEnd ≤ x → x < h₀ ∨ h₀ + (m + 1) ≤ x → s₂.m x = s.m x := by
      intro x hx hx'
      keep_rw hkeep₂ x
      step_simp []
    refine RunsTo.stop ⟨by step_close [hpc₂], fun x hx hx' ↦ ?_, by step_close [hD₂], ?_⟩
    · step_simp []
      exact hrest x hx hx'
    refine valRep_alloc (m₀ := s.m) hDlt (fun x hx hx' ↦ ?_) (by simp [hm]) ?_ ?_
    · step_simp []
      exact hrest x (.inr hx) (.inl hx')
    · step_simp []
      keep_rw hkeep₂ h₀
      step_simp [hp, hsz]
      simp [hm]
    · intro k u hk
      rw [Array.toList_setIfInBounds, List.getElem?_set] at hk
      have hk' : xs.toList[k]? = some u := by
        split at hk
        · simp only [Array.length_toList, ← hm, hi, ite_false] at hk; cases hk
        · exact hk
      have hkm := (List.getElem?_eq_some_iff.1 hk').1
      simp only [Array.length_toList] at hkm
      step_simp [hD₂]
      rw [hcp₂ k (by omega)]
      step_simp []
      exact (hf.get hk').2
  · unfold reserve
    have h₁ : m * (5 * a + 2) ≤ m * (20 * a + 16) := Nat.mul_le_mul_left _ (by omega)
    have h₂ : priceFactor a * (m + 1) = m * (20 * a + 16) + (20 * a + 16) := by
      unfold priceFactor; ring
    omega

/-- `arraySet`: a copy with entry `i` set. -/
theorem body_set {xs : Array MachineValue} {i : ℕ} {v : MachineValue}
    (pre : BodyPre L Hmax a D s dest) (hc : CodeAt Q s.pc (primBodyI L .arraySet s.pc dest))
    (hA : ValRep L D s.m (s.m rA) (.array xs)) (hB : s.m rB = i)
    (hG : ValRep L D s.m (s.m rG) v) (hroom : s.m rHP + (xs.size + 1) ≤ Hmax) :
    BodyPost Q L Hmax a D s dest (.array (xs.setIfInBounds i v)) (xs.size + 1) (s.pc + 40) := by
  by_cases hi : i < xs.size
  · exact body_set_lt pre hc hA hB hG hroom hi
  · exact body_set_ge pre hc hA hB hroom hi

/-- `arrayPush`: a copy, then the new entry. -/
theorem body_push {xs : Array MachineValue} {v : MachineValue}
    (pre : BodyPre L Hmax a D s dest) (hc : CodeAt Q s.pc (primBodyI L .arrayPush s.pc dest))
    (hA : ValRep L D s.m (s.m rA) (.array xs)) (hB : ValRep L D s.m (s.m rB) v)
    (hroom : s.m rHP + (xs.size + 2) ≤ Hmax) :
    BodyPost Q L Hmax a D s dest (.array (xs.push v)) (xs.size + 2) (s.pc + 20) := by
  have ha1 := pre.one_le_a
  have ha := pre.ha
  have hheap := pre.heap_le
  have hrh := pre.regHeap
  have h1 := pre.inv.one
  have hDlt : ∀ x, D x → regEnd ≤ x ∧ x < s.m rHP := fun x hx ↦
    ⟨pre.inv.noReg x hx, Nat.lt_of_not_le fun h ↦ pre.inv.fresh x h hx⟩
  obtain ⟨p, hp⟩ : ∃ p, s.m rA = p := ⟨_, rfl⟩
  obtain ⟨h₀, hh⟩ : ∃ h₀, s.m rHP = h₀ := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, s.m rB = w := ⟨_, rfl⟩
  rw [hp] at hA
  rw [hw] at hB
  rw [hh] at hroom hheap hDlt
  have hlt := hA.array_lt fun x hx ↦ (hDlt x hx).2
  obtain ⟨hDp, hsz, hf⟩ := hA.array_inv
  have hp16 := pre.inv.noReg p hDp
  set m := xs.size with hm
  refine finish_alloc (c := 9 * a + 4 + m * (5 * a + 2)) (n := m + 2) (X := rD) pre (by decide)
    (by decide) (by omega) le_rfl ?_ (hc.drop 17) ?_
  · rstep hc 0 a [hp, hsz]
    rstep hc 1 a [hp, hsz, h1]
    rstep hc 2 a [hp, hsz, h1, hh]
    rstep hc 3 a [hp, hsz, h1, hh]
    rstep hc 4 a [hp, hsz, h1, hh]
    rstep hc 5 a [hp, hsz, h1, hh]
    refine RunsTo.seq (copyLoop_runsTo (p := s.pc + 6) (σ := p + 1) (n := m) (δ := h₀ + 1)
      (H := Hmax) ((hc.drop 6).take 9) (by step_close []) (by step_simp [hp])
      (by step_simp [hp, hsz]) (by step_simp [hh, h1]) (by step_simp [h1]) (by omega) (by omega)
      (by omega) ha) (c₂ := 2 * a) (fun s₂ h₂ ↦ ?_) (by omega)
    obtain ⟨hpc₂, -, hD₂, hcp₂, hkeep₂⟩ := h₂
    have hB₂ : s₂.m rB = w := by
      rw [hkeep₂ rB (by decide) (by decide) (by decide) (by decide) (by decide)
        (.inl (by simp only [rB, regEnd] at *; omega))]
      step_simp [hw]
    have h1₂ : s₂.m rOne = 1 := by
      rw [hkeep₂ rOne (by decide) (by decide) (by decide) (by decide) (by decide)
        (.inl (by simp only [rOne, regEnd] at *; omega))]
      step_simp [h1]
    rstep hc 15 a [hpc₂, hD₂, hB₂]
    rstep hc 16 a [hD₂, hB₂, h1₂]
    have hrest : ∀ x, x < rT ∨ regEnd ≤ x → x < h₀ ∨ h₀ + (m + 2) ≤ x →
        s₂.m x = s.m x := by
      intro x hx hx'
      rw [hkeep₂ x (by reg_omega) (by reg_omega) (by reg_omega) (by reg_omega) (by reg_omega)
        (by omega)]
      step_simp [hh]
    refine RunsTo.stop ⟨by step_close [hpc₂], fun x hx hx' ↦ ?_, by step_close [hD₂, h1₂], ?_⟩
    · step_simp [hD₂]
      exact hrest x hx hx'
    · refine valRep_alloc (m₀ := s.m) hDlt (fun x hx hx' ↦ ?_) (by simp [hm]) ?_ ?_
      · step_simp [hD₂]
        exact hrest x (.inr hx) (.inl hx')
      · step_simp [hD₂]
        rw [hkeep₂ h₀ (by reg_omega) (by reg_omega) (by reg_omega) (by reg_omega) (by reg_omega)
          (.inl (by omega))]
        step_simp [hh, hp, hsz, h1]
        simp [hm]
      · intro k u hk
        rw [Array.toList_push, List.getElem?_append] at hk
        split at hk
        · rename_i hkm
          have hk' : k < m := by simpa [hm] using hkm
          step_simp [hD₂]
          rw [hcp₂ k hk']
          step_simp [hp]
          rw [show p + 1 + k = p + 1 + k from rfl]
          exact (hf.get hk).2
        · rename_i hkm
          have hk1 := (List.getElem?_eq_some_iff.1 hk).1
          simp only [List.length_singleton, Array.length_toList] at hk1 hkm
          have hkm' : k = m := by omega
          subst hkm'
          simp only [Array.length_toList] at hk
          rw [← hm, Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hk
          subst hk
          step_simp [hD₂]
          exact hB
  · unfold reserve
    have h₁ : m * (5 * a + 2) ≤ m * (20 * a + 16) := Nat.mul_le_mul_left _ (by omega)
    have h₂ : priceFactor a * (m + 2) = m * (20 * a + 16) + (40 * a + 32) := by
      unfold priceFactor; ring
    omega

/-- `arrayAppend`: two copy loops. -/
theorem body_append {xs ys : Array MachineValue}
    (pre : BodyPre L Hmax a D s dest) (hc : CodeAt Q s.pc (primBodyI L .arrayAppend s.pc dest))
    (hA : ValRep L D s.m (s.m rA) (.array xs)) (hB : ValRep L D s.m (s.m rB) (.array ys))
    (hroom : s.m rHP + (xs.size + ys.size + 1) ≤ Hmax) :
    BodyPost Q L Hmax a D s dest (.array (xs ++ ys)) (xs.size + ys.size + 1) (s.pc + 30) := by
  have ha1 := pre.one_le_a
  have ha := pre.ha
  have hheap := pre.heap_le
  have hrh := pre.regHeap
  have h1 := pre.inv.one
  have hDlt : ∀ x, D x → regEnd ≤ x ∧ x < s.m rHP := fun x hx ↦
    ⟨pre.inv.noReg x hx, Nat.lt_of_not_le fun h ↦ pre.inv.fresh x h hx⟩
  obtain ⟨p, hp⟩ : ∃ p, s.m rA = p := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, s.m rB = q := ⟨_, rfl⟩
  obtain ⟨h₀, hh⟩ : ∃ h₀, s.m rHP = h₀ := ⟨_, rfl⟩
  rw [hp] at hA
  rw [hq] at hB
  rw [hh] at hroom hheap hDlt
  have hltA := hA.array_lt fun x hx ↦ (hDlt x hx).2
  have hltB := hB.array_lt fun x hx ↦ (hDlt x hx).2
  obtain ⟨hDp, hszA, hfA⟩ := hA.array_inv
  obtain ⟨hDq, hszB, hfB⟩ := hB.array_inv
  have hp16 := pre.inv.noReg p hDp
  have hq16 := pre.inv.noReg q hDq
  set m₁ := xs.size with hm₁
  set m₂ := ys.size with hm₂
  refine finish_alloc (c := 11 * a + 8 + (m₁ + m₂) * (5 * a + 2)) (n := m₁ + m₂ + 1) (X := rD) pre
    (by decide) (by decide) (by omega) le_rfl ?_ (hc.drop 27) ?_
  · rstep hc 0 a [hp, hszA]
    rstep hc 1 a [hp, hszA, hq, hszB]
    rstep hc 2 a [hp, hszA, hq, hszB]
    rstep hc 3 a [hp, hszA, hq, hszB, hh]
    rstep hc 4 a [hp, hszA, hq, hszB, hh, h1]
    rstep hc 5 a [hp, hszA, hq, hszB, hh, h1]
    rstep hc 6 a [hp, hszA, hq, hszB, hh, h1]
    refine RunsTo.seq (copyLoop_runsTo (p := s.pc + 7) (σ := p + 1) (n := m₁) (δ := h₀ + 1)
      (H := Hmax) ((hc.drop 7).take 9) (by step_close []) (by step_simp [hp])
      (by step_simp [hp, hszA]) (by step_simp [hh, h1]) (by step_simp [h1]) (by omega)
      (by omega) (by omega) ha) (c₂ := m₂ * (5 * a + 2) + 3 * a + 4) (fun s₂ h₂ ↦ ?_)
      (by rw [Nat.add_mul]; omega)
    obtain ⟨hpc₂, -, hD₂, hcp₂, hkeep₂⟩ := h₂
    have hq₂ : s₂.m rB = q := by keep_rw hkeep₂ rB; step_simp [hq]
    have hG₂ : s₂.m rG = m₂ := by keep_rw hkeep₂ rG; step_simp [hq, hszB]
    have h1₂ : s₂.m rOne = 1 := by keep_rw hkeep₂ rOne; step_simp [h1]
    rstep hc 16 a [hpc₂, hq₂, h1₂]
    rstep hc 17 a [hq₂, h1₂, hG₂]
    refine RunsTo.seq (copyLoop_runsTo (p := s.pc + 18) (σ := q + 1) (n := m₂)
      (δ := h₀ + 1 + m₁) (H := Hmax) ((hc.drop 18).take 9) (by step_close [hpc₂])
      (by step_simp [hq₂, h1₂]) (by step_simp [hq₂, h1₂, hG₂]) (by step_simp [hD₂])
      (by step_simp [h1₂])
      (by omega) (by omega) (by omega) ha) (c₂ := 0) (fun s₃ h₃ ↦ ?_) (by omega)
    obtain ⟨hpc₃, -, hD₃, hcp₃, hkeep₃⟩ := h₃
    have hrest : ∀ x, x < rT ∨ regEnd ≤ x → x < h₀ ∨ h₀ + (m₁ + m₂ + 1) ≤ x →
        s₃.m x = s.m x := by
      intro x hx hx'
      keep_rw hkeep₃ x
      step_simp []
      keep_rw hkeep₂ x
      step_simp [hh]
    refine RunsTo.stop ⟨by step_close [hpc₃], hrest, by step_close [hD₃], ?_⟩
    refine valRep_alloc (m₀ := s.m) hDlt (fun x hx hx' ↦ hrest x (.inr hx) (.inl hx'))
      (by simp [hm₁, hm₂]) ?_ ?_
    · keep_rw hkeep₃ h₀
      step_simp []
      keep_rw hkeep₂ h₀
      step_simp [hh, hp, hszA, hq, hszB]
      simp [hm₁, hm₂]
    · intro k u hk
      rw [Array.toList_append, List.getElem?_append] at hk
      split at hk
      · rename_i hkm
        have hk' : k < m₁ := by simpa [hm₁] using hkm
        keep_rw hkeep₃ (h₀ + 1 + k)
        step_simp []
        rw [hcp₂ k hk']
        step_simp [hp]
        exact (hfA.get hk).2
      · rename_i hkm
        simp only [Array.length_toList] at hk hkm
        rw [← hm₁] at hk hkm
        have hk2 := (List.getElem?_eq_some_iff.1 hk).1
        simp only [Array.length_toList] at hk2
        rw [show h₀ + 1 + k = h₀ + 1 + m₁ + (k - m₁) by omega, hcp₃ (k - m₁) (by omega)]
        step_simp []
        keep_rw hkeep₂ (q + 1 + (k - m₁))
        step_simp [hq]
        exact (hfB.get hk).2
  · unfold reserve
    have h₁ : (m₁ + m₂) * (5 * a + 2) ≤ (m₁ + m₂) * (20 * a + 16) :=
      Nat.mul_le_mul_left _ (by omega)
    have h₂ : priceFactor a * (m₁ + m₂ + 1) = (m₁ + m₂) * (20 * a + 16) + (20 * a + 16) := by
      unfold priceFactor; ring
    omega

/-- `arrayExtract`: the bounds clamped, then a copy loop. -/
theorem body_extract {xs : Array MachineValue} {i j : ℕ}
    (pre : BodyPre L Hmax a D s dest) (hc : CodeAt Q s.pc (primBodyI L .arrayExtract s.pc dest))
    (hA : ValRep L D s.m (s.m rA) (.array xs)) (hB : s.m rB = i) (hG : s.m rG = j)
    (hroom : s.m rHP + ((xs.extract i j).size + 1) ≤ Hmax) :
    BodyPost Q L Hmax a D s dest (.array (xs.extract i j)) ((xs.extract i j).size + 1)
      (s.pc + 27) := by
  have ha1 := pre.one_le_a
  have ha := pre.ha
  have hheap := pre.heap_le
  have hrh := pre.regHeap
  have h1 := pre.inv.one
  have h0 := pre.inv.zero
  have hDlt : ∀ x, D x → regEnd ≤ x ∧ x < s.m rHP := fun x hx ↦
    ⟨pre.inv.noReg x hx, Nat.lt_of_not_le fun h ↦ pre.inv.fresh x h hx⟩
  obtain ⟨p, hp⟩ : ∃ p, s.m rA = p := ⟨_, rfl⟩
  obtain ⟨h₀, hh⟩ : ∃ h₀, s.m rHP = h₀ := ⟨_, rfl⟩
  rw [hp] at hA
  rw [hh] at hroom hheap hDlt
  have hlt := hA.array_lt fun x hx ↦ (hDlt x hx).2
  obtain ⟨hDp, hsz, hf⟩ := hA.array_inv
  have hp16 := pre.inv.noReg p hDp
  set m := xs.size with hm
  set e := (xs.extract i j).size with he
  have he' : e = min j m - i := by rw [he, Array.size_extract]
  set j' := min j m with hj'
  set i' := min i j' with hi'
  have hmid : RunsTo Q s (5 * a + 4) fun s₁ ↦ s₁.pc = s.pc + 9 ∧ s₁.m rB = i' ∧ s₁.m rG = j' ∧
      s₁.m rA = p ∧ ∀ x, x < rT ∨ regEnd ≤ x → s₁.m x = s.m x := by
    rstep hc 0 a [hp, hsz]
    rstep hc 1 a [hp, hsz, hG]
    rstep hc 2 1 []
    by_cases hj : j < m
    · rstep hc 3 1 [hp, hsz, hG, hj]
      by_cases hi : i < j
      · rstep hc 5 a [hp, hsz, hG, hj, hB]
        rstep hc 6 1 []
        rstep hc 7 1 [hp, hsz, hG, hj, hB, hi]
        exact RunsTo.stop ⟨by step_close [], by step_close [hB], by step_close [hG],
          by step_close [hp], fun x hx ↦ by step_simp []⟩
      · rstep hc 5 a [hp, hsz, hG, hj, hB]
        rstep hc 6 1 []
        rstep hc 7 1 [hp, hsz, hG, hj, hB, hi]
        rstep hc 8 a [hp, hsz, hG, hj, hB, hi, h0]
        exact RunsTo.stop ⟨by step_close [], by step_close [hG, h0], by step_close [hG],
          by step_close [hp], fun x hx ↦ by step_simp []⟩
    · rstep hc 3 1 [hp, hsz, hG, hj]
      rstep hc 4 a [hp, hsz, hG, hj, h0]
      by_cases hi : i < m
      · rstep hc 5 a [hp, hsz, hG, hj, hB, h0]
        rstep hc 6 1 []
        rstep hc 7 1 [hp, hsz, hG, hj, hB, hi, h0]
        exact RunsTo.stop ⟨by step_close [], by step_close [hB], by step_close [hsz, h0],
          by step_close [hp], fun x hx ↦ by step_simp []⟩
      · rstep hc 5 a [hp, hsz, hG, hj, hB, h0]
        rstep hc 6 1 []
        rstep hc 7 1 [hp, hsz, hG, hj, hB, hi, h0]
        rstep hc 8 a [hp, hsz, hG, hj, hB, hi, h0]
        exact RunsTo.stop ⟨by step_close [], by step_close [hsz, h0], by step_close [hsz, h0],
          by step_close [hp], fun x hx ↦ by step_simp []⟩
  refine finish_alloc (c := 12 * a + 8 + e * (5 * a + 2)) (n := e + 1) (X := rD) pre
    (by decide) (by decide) (by omega) le_rfl ?_ (hc.drop 24) ?_
  · simp only [hh]
    refine RunsTo.seq hmid (c₂ := 7 * a + 4 + e * (5 * a + 2)) (fun s₁ h ↦ ?_) (by omega)
    obtain ⟨hpc₁, hB₁, hG₁, hp₁, hk₁⟩ := h
    have hh₁ : s₁.m rHP = h₀ := (hk₁ _ (.inl (by decide))).trans hh
    have h1₁ : s₁.m rOne = 1 := (hk₁ _ (.inl (by decide))).trans h1
    have hij : i' ≤ j' := Nat.min_le_right _ _
    have hjm : j' ≤ m := Nat.min_le_right _ _
    have hen : e = j' - i' := by omega
    rstep hc 9 a [hpc₁, hB₁, hG₁]
    rstep hc 10 a [hB₁, hG₁, hh₁]
    rstep hc 11 a [hB₁, hG₁, hh₁, hp₁, h1₁]
    rstep hc 12 a [hB₁, hG₁, hh₁, hp₁, h1₁]
    rstep hc 13 a [hB₁, hG₁, hh₁, hp₁, h1₁]
    rstep hc 14 a [hB₁, hG₁, hh₁, hp₁, h1₁]
    refine RunsTo.seq (copyLoop_runsTo (p := s.pc + 15) (σ := p + 1 + i') (n := e) (δ := h₀ + 1)
      (H := Hmax) ((hc.drop 15).take 9) (by step_close [hpc₁]) (by step_close [hp₁, h1₁, hB₁])
      (by step_close [hp₁, h1₁, hG₁]) (by step_simp [hh₁, h1₁]) (by step_simp [h1₁]) (by omega)
      (by omega) (by omega) ha) (c₂ := 0) (fun s₂ h₂ ↦ ?_) (by omega)
    obtain ⟨hpc₂, -, hD₂, hcp₂, hkeep₂⟩ := h₂
    have hrest : ∀ x, x < rT ∨ regEnd ≤ x → x < h₀ ∨ h₀ + (e + 1) ≤ x →
        s₂.m x = s.m x := by
      intro x hx hx'
      keep_rw hkeep₂ x
      step_simp []
      exact hk₁ x hx
    refine RunsTo.stop ⟨by step_close [hpc₂], hrest, by step_close [hD₂], ?_⟩
    refine valRep_alloc (m₀ := s.m) hDlt (fun x hx hx' ↦ hrest x (.inr hx) (.inl hx'))
      (by simp [he]) ?_ ?_
    · keep_rw hkeep₂ h₀
      step_simp [hB₁, hG₁]
      omega
    · intro k u hk
      rw [Array.getElem?_toList, Array.getElem?_extract] at hk
      split at hk
      · rename_i hke
        rw [← Array.getElem?_toList] at hk
        rw [hcp₂ k (by omega)]
        step_simp []
        rw [hk₁ _ (.inr (by omega)), show p + 1 + i' + k = p + 1 + (i + k) by omega]
        exact (hf.get hk).2
      · cases hk
  · unfold reserve
    have h₁ : e * (5 * a + 2) ≤ e * (20 * a + 16) := Nat.mul_le_mul_left _ (by omega)
    have h₂ : priceFactor a * (e + 1) = e * (20 * a + 16) + (20 * a + 16) := by
      unfold priceFactor; ring
    omega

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

/-- `arrayReplicate`: the header, then the fill loop. -/
theorem body_replicate {n : ℕ} {v : MachineValue}
    (pre : BodyPre L Hmax a D s dest)
    (hc : CodeAt Q s.pc (primBodyI L .arrayReplicate s.pc dest))
    (hA : s.m rA = n) (hB : ValRep L D s.m (s.m rB) v) (hroom : s.m rHP + (n + 1) ≤ Hmax) :
    BodyPost Q L Hmax a D s dest (.array (Array.replicate n v)) (n + 1) (s.pc + 13) := by
  have ha1 := pre.one_le_a
  have ha := pre.ha
  have hheap := pre.heap_le
  have hrh := pre.regHeap
  have h1 := pre.inv.one
  have hDlt : ∀ x, D x → regEnd ≤ x ∧ x < s.m rHP := fun x hx ↦
    ⟨pre.inv.noReg x hx, Nat.lt_of_not_le fun h ↦ pre.inv.fresh x h hx⟩
  obtain ⟨h₀, hh⟩ : ∃ h₀, s.m rHP = h₀ := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, s.m rB = w := ⟨_, rfl⟩
  rw [hw] at hB
  rw [hh] at hroom hheap hDlt
  refine finish_alloc (c := 4 * a + 4 + n * (3 * a + 2)) (n := n + 1) (X := rE) pre
    (by decide) (by decide) (by omega) le_rfl ?_ (hc.drop 10) ?_
  · simp only [hh]
    rstep hc 0 a [hh, hA]
    rstep hc 1 a [hh, hA, h1]
    rstep hc 2 a [hh, hA, h1]
    rstep hc 3 1 []
    rstep hc 4 1 [h1]
    refine RunsTo.seq (fill_spec (δ := h₀ + 1) (n := n) (w := w) (H := Hmax) hc (by step_close [])
      (by step_close [hh, h1]) (by step_close [hh, h1, hA]) (by step_simp [hw])
      (by step_simp [h1]) (by omega) (by omega) ha) (c₂ := 0) (fun s₂ h₂ ↦ ?_) (by omega)
    obtain ⟨hpc₂, hcp₂, hkeep₂⟩ := h₂
    have hrest : ∀ x, x < rT ∨ regEnd ≤ x → x < h₀ ∨ h₀ + (n + 1) ≤ x → s₂.m x = s.m x := by
      intro x hx hx'
      rw [hkeep₂ x (by reg_omega) (by reg_omega) (by reg_omega) (by reg_omega)]
      step_simp []
    refine RunsTo.stop ⟨by step_close [hpc₂], hrest, ?_, ?_⟩
    · rw [hkeep₂ rE (by decide) (by decide) (by decide) (by reg_omega)]
      step_simp [hh, h1, hA]
      omega
    refine valRep_alloc (m₀ := s.m) hDlt (fun x hx hx' ↦ hrest x (.inr hx) (.inl hx'))
      (by simp) ?_ ?_
    · rw [hkeep₂ h₀ (by reg_omega) (by reg_omega) (by reg_omega) (by omega)]
      step_simp [hh, hA]
      simp
    · intro k u hk
      rw [Array.toList_replicate, List.getElem?_replicate] at hk
      split at hk
      · rename_i hkn
        cases hk
        rw [hcp₂ k hkn]
        exact hB
      · cases hk
  · unfold reserve
    have h₁ : n * (3 * a + 2) ≤ n * (20 * a + 16) := Nat.mul_le_mul_left _ (by omega)
    have h₂ : priceFactor a * (n + 1) = n * (20 * a + 16) + (20 * a + 16) := by
      unfold priceFactor; ring
    omega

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
  have h1₁ : s₁.m rOne = 1 := (hkeep _ (by decide) (by decide) (by decide) (by decide)
    (by decide) (.inl (by reg_omega))).trans h1
  have hrun : RunsTo Q s₁ (7 * a + 4) fun s₂ ↦ s₂.pc = p + 1 ∧
      s₂.m rD = h₀ + 1 + (j + 1) ∧ s₂.m rA = s.m (A + 2) ∧
      (∀ k u, xs[k]? = some u → k < j + 1 → ValRep L D s.m (s₂.m (h₀ + 1 + k)) u) ∧
      (∀ x, x ≠ rD → x ≠ rC → x ≠ rT → x ≠ rV → x ≠ rA → x < h₀ + 1 ∨ h₀ + 1 + (j + 1) ≤ x →
        s₂.m x = s.m x) := by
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
  have h1₁ : s₁.m rOne = 1 := (hkeep _ (by decide) (by decide) (by decide) (by decide)
    (by decide) (.inl (by reg_omega))).trans h1
  have hh₁ : s₁.m rHP = h₀ := (hkeep _ (by decide) (by decide) (by decide) (by decide)
    (by decide) (.inl (by reg_omega))).trans hh
  have hrun : RunsTo Q s₁ (4 * a + 4) fun s₂ ↦ s₂.pc = p + 17 ∧
      s₂.m rD = h₀ + 1 + n ∧ s₂.m h₀ = n ∧
      (∀ k u, xs[k]? = some u → ValRep L D s.m (s₂.m (h₀ + 1 + k)) u) ∧
      ∀ x, x ≠ rD → x ≠ rC → x ≠ rT → x ≠ rV → x ≠ rA → x < h₀ ∨ h₀ + 1 + n ≤ x →
        s₂.m x = s.m x := by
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

/-- `arrayOfList`: the list walked into a new record. -/
theorem body_ofList {l : MachineValue} {xs : List MachineValue}
    (pre : BodyPre L Hmax a D s dest) (hc : CodeAt Q s.pc (primBodyI L .arrayOfList s.pc dest))
    (hA : ValRep L D s.m (s.m rA) l) (hl : l.toList? = some xs)
    (hroom : s.m rHP + (xs.length + 1) ≤ Hmax) :
    BodyPost Q L Hmax a D s dest (.array xs.toArray) (xs.length + 1) (s.pc + 20) := by
  have ha1 := pre.one_le_a
  have ha := pre.ha
  have hheap := pre.heap_le
  have hrh := pre.regHeap
  have h1 := pre.inv.one
  have hDlt : ∀ x, D x → regEnd ≤ x ∧ x < s.m rHP := fun x hx ↦
    ⟨pre.inv.noReg x hx, Nat.lt_of_not_le fun h ↦ pre.inv.fresh x h hx⟩
  obtain ⟨h₀, hh⟩ : ∃ h₀, s.m rHP = h₀ := ⟨_, rfl⟩
  rw [hh] at hroom hheap hDlt
  have hP1 := pre.inv.static.1 1 (by have := pre.pool; omega)
  have hP2 := pre.inv.static.1 2 (by have := pre.pool; omega)
  have hP1' := hDlt _ hP1.1
  have hP2' := hDlt _ hP2.1
  set n := xs.length with hn
  refine finish_alloc (c := 5 * a + 4 + n * (7 * a + 4)) (n := n + 1) (X := rD) pre
    (by decide) (by decide) (by omega) le_rfl ?_ (hc.drop 17) ?_
  · simp only [hh]
    rstep hc 0 a [hh, h1]
    refine RunsTo.seq (ofList_loop (h₀ := h₀) (n := n) (H := Hmax) hc ha (by omega) hn.symm
      (fun x hx ↦ hDlt x hx) ⟨hP1.1, hP2.1⟩ (by step_simp [hP1.2]) (by step_simp [hP2.2])
      (by step_simp [hh]) (by step_simp [h1]) (by step_close []) (by step_simp [hh, h1])
      (by step_simp []; exact hA.mono (Extends.update_reg (by decide) pre.inv.noReg)) hl)
      (c₂ := 0) (fun s₂ h₂ ↦ ?_) (by omega)
    obtain ⟨hpc₂, hD₂, hsz₂, hent₂, hkeep₂⟩ := h₂
    have hrest : ∀ x, x < rT ∨ regEnd ≤ x → x < h₀ ∨ h₀ + (n + 1) ≤ x → s₂.m x = s.m x := by
      intro x hx hx'
      rw [hkeep₂ x (by reg_omega) (by reg_omega) (by reg_omega) (by reg_omega) (by reg_omega)
        (by omega)]
      step_simp []
    refine RunsTo.stop ⟨by step_close [hpc₂], hrest, by step_close [hD₂], ?_⟩
    refine valRep_alloc (m₀ := s.m) hDlt (fun x hx hx' ↦ hrest x (.inr hx) (.inl hx'))
      (by simp [hn]) (by rw [hsz₂]; simp [hn]) fun k u hk ↦ ?_
    have := hent₂ k u (by simpa using hk)
    exact this.mono (Extends.of_eq fun x hx ↦ by have := (hDlt x hx).1; step_simp [])
  · unfold reserve
    have h₁ : n * (7 * a + 4) ≤ n * (20 * a + 16) := Nat.mul_le_mul_left _ (by omega)
    have h₂ : priceFactor a * (n + 1) = n * (20 * a + 16) + (20 * a + 16) := by
      unfold priceFactor; ring
    omega

/-- `arrayToList`'s loop head at `p + 15` from `s`, `r` entries left: the cons records of the
entries from `r` on, at `[h₀, h₀ + 3j)`, the list at `rP`. -/
abbrev ToListInv (L : Layout) (D : ℕ → Prop) (s : State) (p q h₀ n a c₀ : ℕ)
    (xs : Array MachineValue) (r : ℕ) (s₁ : State) : Prop :=
  ∃ j, j + r = n ∧ s₁.pc = p + 15 ∧ s₁.m rS = q + r ∧ s₁.m rB = q ∧ s₁.m rHP = h₀ + 3 * j ∧
    ValRep L (fun x ↦ D x ∨ (h₀ ≤ x ∧ x < h₀ + 3 * j)) s₁.m (s₁.m rP)
      (MachineValue.ofList (xs.toList.drop r)) ∧
    (∀ x, x < rHP ∨ x = rFP ∨ (regEnd ≤ x ∧ x < h₀) → s₁.m x = s.m x) ∧
    s₁.cost ≤ c₀ + j * (10 * a + 2)

/-- A round of `arrayToList`'s loop: one cons record. -/
theorem toList_round {s : State} {p q h₀ n H c₀ : ℕ} {xs : Array MachineValue}
    (hc : CodeAt Q p (primBodyI L .arrayToList p dest)) (ha : limbs H ≤ a)
    (hH : h₀ + 3 * n ≤ H) (hn : xs.size = n) (hDlt : ∀ x, D x → regEnd ≤ x ∧ x < h₀)
    (hq : regEnd ≤ q) (hqn : q + n ≤ h₀) (hf : FieldsRep L D s.m q xs.toList)
    (hP : D (L.poolBase + 1) ∧ D (L.poolBase + 2) ∧ D (L.poolBase + 3))
    (hp : s.m (L.poolBase + 1) = 1 ∧ s.m (L.poolBase + 2) = 2 ∧ s.m (L.poolBase + 3) = 3)
    (h0 : s.m rZero = 0) (h1 : s.m rOne = 1) (r : ℕ) (s₁ : State)
    (hI : ToListInv L D s p q h₀ n a c₀ xs (r + 1) s₁) :
    Reaches Q s₁ (ToListInv L D s p q h₀ n a c₀ xs r) := by
  have ha1 : 1 ≤ a := (one_le_limbs _).trans ha
  have h16 : regEnd ≤ h₀ := by omega
  obtain ⟨j, hj, hpc₁, hS₁, hB₁, hh₁, hv₁, hk₁, hcost⟩ := hI
  have hP1 := hDlt _ hP.1
  have hP2 := hDlt _ hP.2.1
  have hP3 := hDlt _ hP.2.2
  have hq1 : s₁.m (L.poolBase + 1) = 1 := (hk₁ _ (.inr (.inr hP1))).trans hp.1
  have hq2 : s₁.m (L.poolBase + 2) = 2 := (hk₁ _ (.inr (.inr hP2))).trans hp.2.1
  have hq3 : s₁.m (L.poolBase + 3) = 3 := (hk₁ _ (.inr (.inr hP3))).trans hp.2.2
  have h0₁ : s₁.m rZero = 0 := (hk₁ _ (.inl (by decide))).trans h0
  have h1₁ : s₁.m rOne = 1 := (hk₁ _ (.inl (by decide))).trans h1
  have hsrc : s₁.m (q + r) = s.m (q + r) := hk₁ _ (.inr (.inr ⟨by omega, by omega⟩))
  have hlt : q < q + (r + 1) := by omega
  obtain ⟨P, hPv⟩ : ∃ P, s₁.m rP = P := ⟨_, rfl⟩
  rw [hPv] at hv₁
  have hrun : RunsTo Q s₁ (10 * a + 2) fun s₂ ↦ s₂.pc = p + 15 ∧ s₂.m rS = q + r ∧
      s₂.m rB = q ∧ s₂.m rHP = h₀ + 3 * (j + 1) ∧ s₂.m rP = h₀ + 3 * j ∧
      s₂.m (h₀ + 3 * j) = 1 ∧ s₂.m (h₀ + 3 * j + 1) = s.m (q + r) ∧
      s₂.m (h₀ + 3 * j + 2) = P ∧
      (∀ x, x < rHP ∨ x = rFP ∨ (regEnd ≤ x ∧ x < h₀ + 3 * j) → s₂.m x = s₁.m x) := by
    rstep hc 15 a [hpc₁, hS₁, hB₁]
    rstep hc 16 1 []
    rstep hc 17 1 [hS₁, hB₁, hlt]
    rstep hc 6 a [hS₁, hB₁, h1₁]
    rstep hc 7 a [hS₁, hB₁, h1₁]
    rstep hc 8 a [hS₁, hB₁, h1₁, hh₁]
    rstep hc 9 a [hS₁, hB₁, h1₁, hh₁, hq1]
    rstep hc 10 a [hS₁, hB₁, h1₁, hh₁, hq1]
    rstep hc 11 a [hS₁, hB₁, h1₁, hh₁, hq1, hq2]
    rstep hc 12 a [hS₁, hB₁, h1₁, hh₁, hq1, hq2, hPv]
    rstep hc 13 a [hS₁, hB₁, h1₁, hh₁, hq1, hq2, hPv, h0₁]
    rstep hc 14 a [hS₁, hB₁, h1₁, hh₁, hq1, hq2, hq3, hPv, h0₁]
    refine RunsTo.stop ⟨by step_close [], by step_close [hS₁, h1₁], by step_simp [hB₁],
      by step_close [hh₁, hq3], by step_close [hh₁, h0₁], by step_simp [hh₁, h1₁],
      by step_simp [hh₁, hS₁, h1₁, hq1, Nat.add_sub_cancel, ← Nat.add_assoc, hsrc],
      by step_simp [hh₁, hq2, hPv],
      fun x hx ↦ by step_simp []⟩
  have hrn : r < xs.toList.length := by simp; omega
  refine Reaches.mono hrun fun s₂ ⟨hc₂, hpc₂, hS₂, hB₂, hh₂, hP₂, hm0, hm1, hm2, hk₂⟩ ↦
    ⟨j + 1, by omega, hpc₂, hS₂, hB₂, hh₂, ?_, fun x hx ↦ ?_, ?_⟩
  · rw [hP₂, List.drop_eq_getElem_cons hrn]
    have hD : ∀ x, D x → s₂.m x = s.m x := fun x hx ↦
      (hk₂ x (.inr (.inr ⟨(hDlt x hx).1, by have := (hDlt x hx).2; omega⟩))).trans
        (hk₁ x (.inr (.inr (hDlt x hx))))
    refine .ctor (.inr ⟨by omega, by omega⟩) hm0 (.cons (.inr ⟨by omega, by omega⟩) ?_
      (.cons (.inr ⟨by omega, by omega⟩) ?_ (.nil _)))
    · rw [hm1]
      exact ((hf.get (List.getElem?_eq_getElem hrn)).2).mono fun x hx ↦
        ⟨.inl hx, hD x hx⟩
    · rw [show h₀ + 3 * j + 1 + 1 = h₀ + 3 * j + 2 by omega, hm2]
      exact hv₁.mono fun x hx ↦ ⟨by
        rcases hx with hx | hx
        · exact .inl hx
        · exact .inr ⟨hx.1, by omega⟩, hk₂ x (by
          rcases hx with hx | hx
          · exact .inr (.inr ⟨(hDlt x hx).1, by have := (hDlt x hx).2; omega⟩)
          · exact .inr (.inr ⟨by omega, hx.2⟩))⟩
  · rcases hx with hx | hx | hx
    · rw [hk₂ x (.inl hx)]; exact hk₁ x (.inl hx)
    · rw [hk₂ x (.inr (.inl hx))]; exact hk₁ x (.inr (.inl hx))
    · rw [hk₂ x (.inr (.inr ⟨hx.1, by omega⟩))]; exact hk₁ x (.inr (.inr hx))
  · have : (j + 1) * (10 * a + 2) = j * (10 * a + 2) + (10 * a + 2) := Nat.succ_mul _ _
    omega

/-- The end of `arrayToList`'s loop. -/
theorem toList_exit {s : State} {p q h₀ n H c₀ : ℕ} {xs : Array MachineValue}
    (hc : CodeAt Q p (primBodyI L .arrayToList p dest)) (ha : limbs H ≤ a) (hqH : q ≤ H)
    (h16 : regEnd ≤ h₀) (hDlt : ∀ x, D x → regEnd ≤ x ∧ x < h₀) (s₁ : State)
    (hI : ToListInv L D s p q h₀ n a c₀ xs 0 s₁) :
    Reaches Q s₁ fun s' ↦ s'.cost ≤ c₀ + n * (10 * a + 2) + (a + 2) ∧ s'.pc = p + 18 ∧
      s'.m rHP = h₀ + 3 * n ∧
      ValRep L (fun x ↦ D x ∨ (h₀ ≤ x ∧ x < h₀ + 3 * n)) s'.m (s'.m rP)
        (MachineValue.ofList xs.toList) ∧
      (∀ x, x < rHP ∨ x = rFP ∨ (regEnd ≤ x ∧ x < h₀) → s'.m x = s.m x) := by
  have ha1 : 1 ≤ a := (one_le_limbs _).trans ha
  obtain ⟨j, hj, hpc₁, hS₁, hB₁, hh₁, hv₁, hk₁, hcost⟩ := hI
  have hjn : j = n := by omega
  subst j
  simp only [Nat.add_zero, List.drop_zero] at hS₁ hv₁
  have hrun : RunsTo Q s₁ (a + 2) fun s₂ ↦ s₂.pc = p + 18 ∧ s₂.m rHP = h₀ + 3 * n ∧
      s₂.m rP = s₁.m rP ∧ ∀ x, x ≠ rC → x ≠ rT → s₂.m x = s₁.m x := by
    rstep hc 15 a [hpc₁, hS₁, hB₁]
    rstep hc 16 1 []
    rstep hc 17 1 [hS₁, hB₁, Nat.lt_irrefl]
    exact RunsTo.stop ⟨by step_close [], by step_simp [hh₁], by step_simp [],
      fun x h₁ h₂ ↦ by step_simp []⟩
  refine Reaches.mono hrun fun s₂ ⟨hc₂, hpc₂, hh₂, hP₂, hk₂⟩ ↦ ⟨by omega, hpc₂, hh₂, ?_,
    fun x hx ↦ ?_⟩
  · rw [hP₂]
    exact hv₁.mono fun x hx ↦ ⟨hx, hk₂ x (by
      rcases hx with hx | hx
      · have := (hDlt x hx).1; reg_omega
      · reg_omega) (by
      rcases hx with hx | hx
      · have := (hDlt x hx).1; reg_omega
      · reg_omega)⟩
  · rw [hk₂ x (by reg_omega) (by reg_omega)]
    exact hk₁ x hx

/-- `arrayToList`'s loop from `p + 15`: the cons records of the entries from the last, at
`[h₀, h₀ + 3n)`. -/
theorem toList_loop {s s₁ : State} {p q h₀ n H : ℕ} {xs : Array MachineValue}
    (hc : CodeAt Q p (primBodyI L .arrayToList p dest)) (ha : limbs H ≤ a)
    (hH : h₀ + 3 * n ≤ H) (hn : xs.size = n) (hDlt : ∀ x, D x → regEnd ≤ x ∧ x < h₀)
    (hq : regEnd ≤ q) (hqn : q + n ≤ h₀) (hf : FieldsRep L D s.m q xs.toList)
    (hP : D (L.poolBase + 1) ∧ D (L.poolBase + 2) ∧ D (L.poolBase + 3))
    (hp : s.m (L.poolBase + 1) = 1 ∧ s.m (L.poolBase + 2) = 2 ∧ s.m (L.poolBase + 3) = 3)
    (h0 : s.m rZero = 0) (h1 : s.m rOne = 1) (hT : D L.tagBase ∧ s.m L.tagBase = 0)
    (hpc : s₁.pc = p + 15) (hS : s₁.m rS = q + n) (hB : s₁.m rB = q) (hh : s₁.m rHP = h₀)
    (hP0 : s₁.m rP = L.tagBase)
    (hk : ∀ x, x < rHP ∨ x = rFP ∨ (regEnd ≤ x ∧ x < h₀) → s₁.m x = s.m x) :
    RunsTo Q s₁ (n * (10 * a + 2) + (a + 2)) fun s' ↦ s'.pc = p + 18 ∧
      s'.m rHP = h₀ + 3 * n ∧
      ValRep L (fun x ↦ D x ∨ (h₀ ≤ x ∧ x < h₀ + 3 * n)) s'.m (s'.m rP)
        (MachineValue.ofList xs.toList) ∧
      (∀ x, x < rHP ∨ x = rFP ∨ (regEnd ≤ x ∧ x < h₀) → s'.m x = s.m x) := by
  have h16 : regEnd ≤ h₀ := by omega
  have hTl := hDlt _ hT.1
  refine (Reaches.loop (ToListInv L D s p q h₀ n a s₁.cost xs)
    (toList_round hc ha hH hn hDlt hq hqn hf hP hp h0 h1)
    (toList_exit hc ha (by omega) h16 hDlt) n s₁ ⟨0, by omega, hpc, hS, hB, by simp [hh], ?_, hk,
      by simp⟩).mono fun s' h ↦ ⟨by omega, h.2⟩
  rw [hP0, List.drop_eq_nil_of_le (by simp [hn])]
  exact .ctor (.inl hT.1) ((hk _ (.inr (.inr hTl))).trans hT.2) (.nil _)

/-- `arrayToList`: cons records built from the last entry. -/
theorem body_toList {xs : Array MachineValue}
    (pre : BodyPre L Hmax a D s dest) (hc : CodeAt Q s.pc (primBodyI L .arrayToList s.pc dest))
    (hA : ValRep L D s.m (s.m rA) (.array xs)) (hroom : s.m rHP + (3 * xs.size + 1) ≤ Hmax) :
    BodyPost Q L Hmax a D s dest (.ofList xs.toList) (3 * xs.size + 1) (s.pc + 20) := by
  have ha1 := pre.one_le_a
  have ha := pre.ha
  have hheap := pre.heap_le
  have hrh := pre.regHeap
  have h1 := pre.inv.one
  have h0 := pre.inv.zero
  have hDlt : ∀ x, D x → regEnd ≤ x ∧ x < s.m rHP := fun x hx ↦
    ⟨pre.inv.noReg x hx, Nat.lt_of_not_le fun h ↦ pre.inv.fresh x h hx⟩
  obtain ⟨p, hp⟩ : ∃ p, s.m rA = p := ⟨_, rfl⟩
  obtain ⟨h₀, hh⟩ : ∃ h₀, s.m rHP = h₀ := ⟨_, rfl⟩
  rw [hp] at hA
  rw [hh] at hroom hheap hDlt
  have hlt := hA.array_lt fun x hx ↦ (hDlt x hx).2
  obtain ⟨hDp, hsz, hf⟩ := hA.array_inv
  have hp16 := pre.inv.noReg p hDp
  set n := xs.size with hn
  have hpool := pre.pool
  have hP1 := pre.inv.static.1 1 (by omega)
  have hP2 := pre.inv.static.1 2 (by omega)
  have hP3 := pre.inv.static.1 3 (by omega)
  have hT := pre.inv.static.2.1 0 (by have := pre.tags; omega)
  simp only [Nat.add_zero] at hT
  have hTl := hDlt _ hT.1
  have hrun : RunsTo Q s (4 * a + 5 + n * (10 * a + 2)) fun s₁ ↦ s₁.pc = s.pc + 18 ∧
      s₁.m rHP = h₀ + 3 * n ∧
      ValRep L (fun x ↦ D x ∨ (h₀ ≤ x ∧ x < h₀ + 3 * n)) s₁.m (s₁.m rP)
        (MachineValue.ofList xs.toList) ∧
      (∀ x, x < rHP ∨ x = rFP ∨ (regEnd ≤ x ∧ x < h₀) → s₁.m x = s.m x) := by
    rstep hc 0 1 []
    rstep hc 1 a [hp, h1]
    rstep hc 2 a [hp, h1, hsz]
    rstep hc 3 a [hp, h1, hsz]
    rstep hc 4 1 []
    rstep hc 5 1 [h1]
    refine RunsTo.seq (toList_loop (s := s) (q := p + 1) (h₀ := h₀) (n := n) (H := Hmax) hc ha
      (by omega) hn.symm hDlt (by omega) (by omega) hf ⟨hP1.1, hP2.1, hP3.1⟩
      ⟨hP1.2, hP2.2, hP3.2⟩ h0 h1 hT (by step_close []) (by step_simp [hp, h1, hsz])
      (by step_simp [hp, h1]) (by step_simp [hh]) (by step_simp [])
      (fun x hx ↦ by step_simp [])) (c₂ := 0) (fun s₂ h₂ ↦ RunsTo.stop h₂) (by omega)
  obtain ⟨s₁, hst, hin, hout, hc₁, hpc, hh₁, hv, hk⟩ := hrun
  have hkD : ∀ x, D x → s₁.m x = s.m x := fun x hx ↦ hk x (.inr (.inr (hDlt x hx)))
  have hinv : Inv L (fun x ↦ D x ∨ (h₀ ≤ x ∧ x < h₀ + 3 * n)) s₁ Hmax :=
    (pre.inv.congr (fun x hx ↦ by
        rcases hx with rfl | rfl | hx
        · exact hk _ (.inl (by decide))
        · exact hk _ (.inl (by decide))
        · exact hkD x hx) (by omega) (by omega)).extend (fun x hx ↦ .inl hx)
      fun x hx ↦ hx.imp_right fun h ↦ ⟨by omega, by omega⟩
  refine finish_put pre (by decide) hst hin hout (by rw [hpc]; exact hc.drop 18) (by omega) hinv
    (fun x hx ↦ ⟨.inl hx, hkD x hx⟩) (fun x hx hx' ↦ ?_) (hk _ (.inr (.inl rfl))) (by omega)
    (by omega) hv ?_
  · rcases hx with hx | hx
    · exact absurd hx hx'
    · omega
  · unfold reserve
    have h₁ : n * (10 * a + 2) ≤ n * (60 * a + 48) := Nat.mul_le_mul_left _ (by omega)
    have h₂ : priceFactor a * (3 * n + 1) = n * (60 * a + 48) + (20 * a + 16) := by
      unfold priceFactor; ring
    omega

end Arrays

end

end LeanVM.Ram
