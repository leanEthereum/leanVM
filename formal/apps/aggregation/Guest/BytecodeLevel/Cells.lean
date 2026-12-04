/-
  Guest.BytecodeLevel.Cells

  The frames' cells `C`: one candidate per cell, within the frame, so they fit and agree for any
  instances; and what a core function's name gives by index.
-/

module

public import Guest.BytecodeLevel.Defs
public import Guest.CheckSound

/-!
# The frames' cells

`C I` keeps one candidate per cell (`frameE`, by `dedupC`): the first, within the frame. So its
cells fit and agree for any instances (`cellsOk_C`). `fn_of_idx`: a function's index gives its
core function, frame size and cells.
-/

namespace LeanVM.Guest.BytecodeLevel

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
  Common.Parameters
open LeanVM.Guest.Exec LeanVM.Guest.Check

@[expose] public section

/-! ## One candidate per cell -/

section Dedup

theorem mem_dedupC : ∀ {L : List (ℕ × E)} {q : ℕ × E}, q ∈ dedupC L → q ∈ L
  | [], _, h => by simp [dedupC] at h
  | x :: L, q, h => by
    simp only [dedupC, List.mem_cons, List.mem_filter] at h
    rcases h with rfl | ⟨h, -⟩
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_dedupC h)

theorem dedupC_key : ∀ {L : List (ℕ × E)} {q q' : ℕ × E}, q ∈ dedupC L → q' ∈ dedupC L →
    q.1 = q'.1 → q = q'
  | [], _, _, h, _, _ => by simp [dedupC] at h
  | x :: L, q, q', h, h', he => by
    simp only [dedupC, List.mem_cons, List.mem_filter, Bool.not_eq_true', beq_eq_false_iff_ne,
      ne_eq] at h h'
    rcases h with rfl | ⟨h, hx⟩ <;> rcases h' with rfl | ⟨h', hx'⟩
    · rfl
    · exact absurd he.symm hx'
    · exact absurd he hx
    · exact dedupC_key h h' he

/-- The candidate kept at a cell is the first at that cell. -/
theorem dedupC_first : ∀ {L1 L2 : List (ℕ × E)} {q : ℕ × E}, q ∈ dedupC (L1 ++ L2) →
    (∃ x ∈ L1, x.1 = q.1) → q ∈ L1
  | [], _, _, _, ⟨_, h, _⟩ => by simp at h
  | x :: L1, L2, q, h, ⟨y, hy, he⟩ => by
    simp only [List.cons_append, dedupC, List.mem_cons, List.mem_filter, Bool.not_eq_true',
      beq_eq_false_iff_ne, ne_eq] at h
    rcases h with rfl | ⟨h, hx⟩
    · exact List.mem_cons_self
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact absurd he.symm hx
      · exact List.mem_cons_of_mem _ (dedupC_first h ⟨y, hy, he⟩)

/-- A candidate before which every candidate at its cell is itself is kept. -/
theorem dedupC_mem : ∀ {L1 L2 : List (ℕ × E)} {q : ℕ × E}, q ∈ L1 → (∀ x ∈ L1, x.1 = q.1 → x = q) →
    q ∈ dedupC (L1 ++ L2)
  | [], _, _, h, _ => by simp at h
  | x :: L1, L2, q, h, hx => by
    simp only [List.cons_append, dedupC, List.mem_cons, List.mem_filter, Bool.not_eq_true',
      beq_eq_false_iff_ne, ne_eq]
    by_cases hxq : x = q
    · exact Or.inl hxq.symm
    · right
      rcases List.mem_cons.mp h with rfl | h
      · exact absurd rfl hxq
      · refine ⟨dedupC_mem h fun y hy ↦ hx y (List.mem_cons_of_mem _ hy), fun he ↦ hxq ?_⟩
        exact hx x List.mem_cons_self he.symm

/-- Candidates with the same cells first keep the same candidates at the other cells. -/
theorem dedupC_swap : ∀ {A A' R : List (ℕ × E)} {q : ℕ × E}, A.map Prod.fst = A'.map Prod.fst →
    q ∈ dedupC (A' ++ R) → q.1 ∉ A'.map Prod.fst → q ∈ dedupC (A ++ R)
  | [], [], _, _, _, h, _ => h
  | [], _ :: _, _, _, he, _, _ => by simp at he
  | _ :: _, [], _, _, he, _, _ => by simp at he
  | a :: A, a' :: A', R, q, he, h, hn => by
    simp only [List.map_cons, List.cons.injEq] at he
    simp only [List.cons_append, dedupC, List.mem_cons, List.mem_filter, Bool.not_eq_true',
      beq_eq_false_iff_ne, ne_eq] at h ⊢
    simp only [List.map_cons, List.mem_cons, not_or] at hn
    rcases h with rfl | ⟨h, hx⟩
    · exact absurd rfl hn.1
    · exact Or.inr ⟨dedupC_swap he.2 h hn.2, by rw [he.1]; exact hx⟩

theorem frameE_append (n : ℕ) (L1 L2 : List (ℕ × E)) :
    frameE n (L1 ++ L2) = dedupC ((L1.filter fun q ↦ Nat.ble 2 q.1 && Nat.blt q.1 n) ++
      (L2.filter fun q ↦ Nat.ble 2 q.1 && Nat.blt q.1 n)) := by
  rw [frameE, List.filter_append]

theorem mem_frameE {n : ℕ} {L : List (ℕ × E)} {q : ℕ × E} (h : q ∈ frameE n L) :
    q ∈ L ∧ 2 ≤ q.1 ∧ q.1 < n := by
  have := mem_dedupC h
  simp only [List.mem_filter, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at this
  exact ⟨this.1, this.2⟩

end Dedup

/-! ## Functions by index -/

section Lookup

theorem coreProgram_length_succ : coreProgram.length + 1 = nFns := by rw [coreProgram_length]; rfl

theorem idxOf_eq_some {f : FnId} {j : ℕ} (h : idxOf f = some j) : j = f ∧ 1 ≤ f ∧ f < nFns := by
  unfold idxOf at h
  split at h
  · exact ⟨(Option.some.inj h).symm, ‹_›⟩
  · cases h

theorem idxOf_eq_none {f : FnId} (h : idxOf f = none) : f = 0 ∨ nFns ≤ f := by
  unfold idxOf at h
  split at h
  · cases h
  · omega

theorem idxOf_of_lt {f : FnId} (h1 : 1 ≤ f) (h2 : f < nFns) : idxOf f = some f := by
  simp only [idxOf, h1, h2, and_self, ↓reduceIte]

theorem find?_none {f : FnId} (h : idxOf f = none) : coreProgram.find? f = none := by
  unfold Program.find?
  rw [List.find?_eq_none]
  intro g hg
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
  rw [coreProgram_getElem_id hi]
  have := coreProgram_length_succ
  have := idxOf_eq_none h
  simp only [beq_iff_eq]; omega

/-- The values' cells in compiled function `j`, the certificate's. -/
noncomputable def cellJ (j : ℕ) (v : V) : ℕ := (certOf j).locs.getD v.idx 0

/-- What the index of core function `i` gives: its compiled function `i + 1`, its frame size, its
cells. -/
theorem fn_of_idx {f : FnId} {j : ℕ} (h : idxOf f = some j) :
    ∃ i, j = i + 1 ∧ ∃ hi : i < coreProgram.length, coreProgram[i].id = f ∧
      coreProgram.find? f = some coreProgram[i] ∧ coreOf j = coreProgram[i] ∧ fs f = fsN j ∧
      (∀ v, cert f v = (certOf j).locs.getD v.idx 0) ∧ 1 ≤ j ∧ j < nFns := by
  obtain ⟨hjf, h1, h2⟩ := idxOf_eq_some h
  rw [hjf] at h ⊢
  have hlt : f - 1 < coreProgram.length := by have := coreProgram_length_succ; omega
  have hf : f - 1 + 1 = f := by omega
  refine ⟨f - 1, hf.symm, hlt, by rw [coreProgram_getElem_id hlt, hf], ?_, ?_, by unfold fs; rw [h],
    fun v ↦ by unfold cert; rw [h], h1, h2⟩
  · rw [← coreProgram_find_succ hlt, hf]
  · unfold coreOf; exact nth_eq hlt

end Lookup

/-! ## The frames' cells -/

section Cells

theorem tailKey_sub (f : FnId) : Memory.tailKey f - 2048 = f := by unfold Memory.tailKey; omega

/-- No function's index is a tail key. -/
theorem idxOf_tailKey (f : FnId) : idxOf (Memory.tailKey f) = none := by
  have : nFns ≤ 2048 := by decide
  have : 2048 ≤ Memory.tailKey f := by unfold Memory.tailKey; omega
  unfold idxOf
  split
  · omega
  · rfl

/-- **A phantom's frame size** is its function's tail. -/
theorem fs_tailKey {f : FnId} {j : ℕ} (hj : idxOf f = some j) : fs (Memory.tailKey f) = tailN j := by
  unfold fs
  rw [idxOf_tailKey]
  unfold tailFs
  rw [tailKey_sub, hj]

theorem lt_envEnd {j : ℕ} {p : ℕ × Sym} (hp : p ∈ (certOf j).facts.env) : p.1 < envEnd j := by
  unfold envEnd
  suffices h : ∀ L : List (ℕ × Sym), p ∈ L → p.1 < (L.map (·.1 + 1)).foldr max 0 from h _ hp
  intro L hL
  induction L with
  | nil => simp at hL
  | cons q L ih =>
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp hL with rfl | hL
    · omega
    · have := ih hL; omega

/-- A phantom's self frame pointer cells in its frame are in its tail. -/
theorem env_lt_tailN {j : ℕ} {p : ℕ × Sym} (hp : p ∈ (certOf j).facts.env) (hn : p.1 < fsN j) :
    p.1 < tailN j :=
  lt_min hn (lt_of_lt_of_le (lt_envEnd hp) (le_max_right _ _))

/-- A phantom's parameters' cells in its frame are in its tail. -/
theorem param_lt_tailN {j k : ℕ} (hk : k < (coreOf j).params.length) (hn : 2 + k < fsN j) :
    2 + k < tailN j :=
  lt_min hn (by omega)

theorem two_le_mainFrame : 2 ≤ mainFrame := by decide

theorem two_le_fsN (j : ℕ) : 2 ≤ fsN j := by
  unfold fsN
  cases Nat.beq j 1
  · exact le_max_left _ _
  · exact two_le_mainFrame

/-- Every compiled frame is below `2^30`, by the kernel. -/
theorem fsAt_lt (j : ℕ) : fsAt j < 2 ^ 30 := by
  have hall : Data.frameSizes.all (fun x ↦ decide (x < 2 ^ 30)) = true := by decide +kernel
  unfold fsAt
  rw [List.getD_eq_getElem?_getD]
  cases hj : Data.frameSizes[j]? with
  | none => simp
  | some x => simpa using of_decide_eq_true (List.all_eq_true.mp hall x (List.mem_of_getElem? hj))

theorem fsN_lt (j : ℕ) : fsN j < 2 ^ 30 := by
  unfold fsN
  cases Nat.beq j 1
  · exact max_lt (by norm_num) (fsAt_lt j)
  · show mainFrame < 2 ^ 30
    unfold mainFrame; decide +kernel

theorem fs_lt (f : FnId) : fs f < 2 ^ 30 := by
  unfold fs
  split
  · exact fsN_lt _
  · unfold tailFs
    split
    · exact lt_of_le_of_lt (min_le_left _ _) (fsN_lt _)
    · norm_num

theorem two_le_tailN (j : ℕ) : 2 ≤ tailN j := by
  unfold tailN
  have := two_le_fsN j
  omega

theorem two_le_tailFs (f : FnId) : 2 ≤ tailFs f := by
  unfold tailFs
  split
  · exact two_le_tailN _
  · exact le_rfl

theorem two_le_fs (f : FnId) : 2 ≤ fs f := by
  unfold fs
  split
  · exact two_le_fsN _
  · exact two_le_tailFs f

/-- A phantom's frame is at most its function's. -/
theorem fs_tailKey_le (f : FnId) : fs (Memory.tailKey f) ≤ fs f := by
  rcases hj : idxOf f with _ | j
  · have h2 : fs (Memory.tailKey f) = 2 := by
      unfold fs tailFs
      rw [idxOf_tailKey, tailKey_sub, hj]
    rw [h2]
    exact two_le_fs f
  · rw [fs_tailKey hj]
    obtain ⟨i, rfl, -, -, -, -, hfs, -⟩ := fn_of_idx hj
    rw [hfs]
    exact min_le_left _ _

theorem two_le_fsz (t : Tree) : 2 ≤ t.fsz fs := by
  cases t with
  | node f _ _ _ => simp only [Tree.fsz]; exact two_le_fs f
  | phantom f _ => simp only [Tree.fsz]; exact two_le_fs (Memory.tailKey f)

theorem C_node {I : Inst} {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree} {j : ℕ}
    (ht : I.t = .node f σ bufs kids) (hj : idxOf f = some j) : C I = frameE (fs f) (nodeE j f σ I) := by
  unfold C
  rw [ht]
  simp only [Tree.name, hj]

theorem C_phantom {I : Inst} {f : FnId} {σ : Val} {j : ℕ} (ht : I.t = .phantom f σ)
    (hj : idxOf f = some j) : C I = frameE (fs (Memory.tailKey f)) (phantomE j f σ I) := by
  unfold C
  rw [ht]
  simp only [Tree.name, hj]

/-- Every frame's cells are some list's candidates, in the frame. -/
theorem C_shape (I : Inst) : ∃ L, C I = frameE (I.t.fsz fs) L ∨ C I = [] := by
  unfold C
  cases ht : I.t with
  | node f σ bufs kids =>
    cases hj : idxOf f with
    | none => exact ⟨[], Or.inr (by simp [Tree.name, hj])⟩
    | some j => exact ⟨nodeE j f σ I, Or.inl (by simp [Tree.name, Tree.fsz, hj])⟩
  | phantom f σ =>
    cases hj : idxOf f with
    | none => exact ⟨[], Or.inr (by simp [Tree.name, hj])⟩
    | some j => exact ⟨phantomE j f σ I, Or.inl (by simp [Tree.name, Tree.fsz, hj])⟩

/-- **The cells fit their frames and agree**, for any instances. -/
theorem cellsOk_C (Is : List Inst) : CellsOk fs C Is where
  two_le I _ := two_le_fsz I.t
  off I _ q hq := by
    obtain ⟨L, h | h⟩ := C_shape I <;> rw [h] at hq
    · exact (mem_frameE hq).2
    · cases hq
  agree I _ q hq q' hq' he := by
    obtain ⟨L, h | h⟩ := C_shape I <;> rw [h] at hq hq'
    · rw [dedupC_key hq hq' he]
    · cases hq

end Cells

end
end LeanVM.Guest.BytecodeLevel
