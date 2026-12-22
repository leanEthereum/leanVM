module

public import ProverAsm.Model.Gkr.Vertical.Model

/-!
# The closures' `covered`: `partition_point` as the code runs it

`vertical::covered(ones, s..e)` (`gkr.rs`) is `ones.partition_point(|r| r.start <= s)`, a binary
search, then a test of the run before. The pinned code inlines it as a loop over `(base, size)`:
`half = size / 2`, `mid = base + half`, `base` kept if `ones[mid].start > s` else `mid`,
`size -= half`, while `size > 1`; then `idx = base + [ones[base].start ≤ s]`.

- `pp l s`: the model's index, `(l.takeWhile (·.1 ≤ s)).length` (`Vertical.covered`);
- `BsInv`: the loop's invariant, the index between `base` and `base + size`;
- `bs_init`, `bs_step`, `bs_final`: the loop keeps it and ends at the index, for sorted runs;
- `covered_eq`: the model's `covered` as the code's final test.
-/

namespace ProverAsm.Bus.X64.Products.Closure

open ProverAsm.Model.Gkr

@[expose] public section

/-- The model's `partition_point`: the runs that start at or before `s`. -/
def pp (l : List (Nat × Nat)) (s : Nat) : Nat := (l.takeWhile fun r ↦ r.1 ≤ s).length

/-- The search's invariant: `size ≥ 1`, in range, the index in `[base, base + size]`. -/
def BsInv (l : List (Nat × Nat)) (s base size : Nat) : Prop :=
  1 ≤ size ∧ base + size ≤ l.length ∧ base ≤ pp l s ∧ pp l s ≤ base + size

end

public section

theorem pp_le (l : List (Nat × Nat)) (s : Nat) : pp l s ≤ l.length := by
  induction l with
  | nil => simp [pp]
  | cons r l ih => unfold pp at ih ⊢; rw [List.takeWhile_cons]; split <;> simp; omega

theorem pp_cons (r : Nat × Nat) (l : List (Nat × Nat)) (s : Nat) :
    pp (r :: l) s = if r.1 ≤ s then pp l s + 1 else 0 := by
  unfold pp; rw [List.takeWhile_cons]; split <;> simp_all

/-- Below the index, the runs start at or before `s`. -/
theorem lt_pp {l : List (Nat × Nat)} {s j : Nat} (hj : j < pp l s) : (l.getD j (0, 0)).1 ≤ s := by
  induction l generalizing j with
  | nil => simp [pp] at hj
  | cons r l ih =>
    rw [pp_cons] at hj
    split at hj
    · cases j with
      | zero => simpa
      | succ j => simpa using ih (by omega)
    · omega

/-- At the index, the run starts after `s`. -/
theorem pp_get {l : List (Nat × Nat)} {s : Nat} (h : pp l s < l.length) : s < (l.getD (pp l s) (0, 0)).1 := by
  induction l with
  | nil => simp at h
  | cons r l ih =>
    by_cases hr : r.1 ≤ s
    · simp only [pp_cons, hr, ite_true] at h ⊢
      simp only [List.length_cons] at h
      simpa using ih (by omega)
    · simp only [pp_cons, hr, ite_false]; simp; omega

/-- Sorted runs start strictly increasing. -/
theorem sorted_start {l : List (Nat × Nat)} (hs : Sorted l) {i j : Nat} (hij : i < j) (hj : j < l.length) :
    (l.getD i (0, 0)).1 < (l.getD j (0, 0)).1 := by
  have hi : i < l.length := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  have h1 := List.pairwise_iff_getElem.mp hs.1 i j hi hj hij
  have h2 := hs.2 _ (List.getElem_mem hi)
  omega

/-- **For sorted runs, run `j` starts at or before `s` exactly below the index.** -/
theorem le_iff_lt_pp {l : List (Nat × Nat)} (hs : Sorted l) {s j : Nat} (hj : j < l.length) :
    (l.getD j (0, 0)).1 ≤ s ↔ j < pp l s := by
  refine ⟨fun h ↦ ?_, lt_pp⟩
  by_contra hc
  have hp : pp l s < l.length := by omega
  have := pp_get hp
  rcases Nat.lt_or_ge (pp l s) j with hlt | hge
  · have := sorted_start hs hlt hj; omega
  · have hpj : pp l s = j := by omega
    rw [hpj] at this; omega

theorem bs_init {l : List (Nat × Nat)} (s : Nat) (h : 1 ≤ l.length) : BsInv l s 0 l.length :=
  ⟨h, by omega, Nat.zero_le _, by have := pp_le l s; omega⟩

/-- **A step of the search** keeps the invariant. -/
theorem bs_step {l : List (Nat × Nat)} (hs : Sorted l) {s base size : Nat} (h : BsInv l s base size)
    (h1 : 1 < size) :
    base + size / 2 < l.length ∧
      BsInv l s (if s < (l.getD (base + size / 2) (0, 0)).1 then base else base + size / 2)
        (size - size / 2) := by
  obtain ⟨hs1, hlen, hlo, hhi⟩ := h
  have hm : base + size / 2 < l.length := by omega
  refine ⟨hm, ?_⟩
  have key := le_iff_lt_pp hs (s := s) hm
  split
  · rename_i hlt
    have : ¬ base + size / 2 < pp l s := fun h ↦ by have := key.mpr h; omega
    exact ⟨by omega, by omega, hlo, by omega⟩
  · rename_i hge
    have := key.mp (by omega)
    exact ⟨by omega, by omega, by omega, by omega⟩

/-- **The search's end**: with one run left, the index is `base` plus whether it starts at or
before `s`. -/
theorem bs_final {l : List (Nat × Nat)} (hs : Sorted l) {s base : Nat} (h : BsInv l s base 1) :
    pp l s = base + if (l.getD base (0, 0)).1 ≤ s then 1 else 0 := by
  obtain ⟨-, hlen, hlo, hhi⟩ := h
  have key := le_iff_lt_pp hs (s := s) (j := base) (by omega)
  split
  · have := key.mp ‹_›; omega
  · have : ¬ base < pp l s := fun h ↦ ‹¬ _› (key.mpr h)
    omega

/-- **The model's `covered`** as the code's final test, at the index `pp`. -/
theorem covered_eq (l : List (Nat × Nat)) (s e : Nat) :
    Vertical.covered l s e = (decide (0 < pp l s) && decide (e ≤ (l.getD (pp l s - 1) (0, 0)).2)) := by
  rfl

end

end ProverAsm.Bus.X64.Products.Closure
