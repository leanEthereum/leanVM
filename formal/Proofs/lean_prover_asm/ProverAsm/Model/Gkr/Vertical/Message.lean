module

public import ProverAsm.Model.Gkr.Vertical.Sum

/-!
# The message kernel is a tree's round message

`message` of a layer of `2·2^k` rows, stored as `v` with the identity runs `ones` (`Rep`), weighted
by `SplitEq.new vars` (`k = vars.length ≥ 3`), is the tree's message of its round polynomial in the
specification (`message_eq`). Its groups are the logical table's (`load_eq`), the groups it skips
are runs of identity rows whose pairs add nothing (`covered_sound`, `groupMsg_ones`), and the pairs
past its groups are the identity.

`productsInto` writes the products of the leading four-tuples (`productsInto_sound`).
-/

@[expose] public section

namespace ProverAsm.Model.Gkr.Vertical

open LeanVM.Parameters LeanVM.Prover

/-! ## Runs and loads -/

private theorem takeWhile_last (s : Nat) : ∀ ones : List (Nat × Nat),
    0 < (ones.takeWhile fun r ↦ decide (r.1 ≤ s)).length →
      ones.getD ((ones.takeWhile fun r ↦ decide (r.1 ≤ s)).length - 1) (0, 0) ∈ ones ∧
        (ones.getD ((ones.takeWhile fun r ↦ decide (r.1 ≤ s)).length - 1) (0, 0)).1 ≤ s
  | [], h => by simp at h
  | a :: t, h => by
    by_cases ha : a.1 ≤ s
    · rw [List.takeWhile_cons_of_pos (by simpa using ha), List.length_cons]
      by_cases ht : (t.takeWhile fun r ↦ decide (r.1 ≤ s)).length = 0
      · rw [ht]
        exact ⟨by simp, by simpa using ha⟩
      · have := takeWhile_last s t (by omega)
        rw [show (t.takeWhile fun r ↦ decide (r.1 ≤ s)).length + 1 - 1 =
          ((t.takeWhile fun r ↦ decide (r.1 ≤ s)).length - 1) + 1 by omega, List.getD_cons_succ]
        exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩
    · rw [List.takeWhile_cons_of_neg (by simpa using ha)] at h
      simp at h

/-- **A range `covered` says is covered lies in a run of `ones`.** (The converse, that `covered`
finds every covered range, needs `ones` sorted; the kernels need only this direction.) -/
theorem covered_sound {ones : List (Nat × Nat)} {s e : Nat} (h : covered ones s e = true) :
    ∃ r ∈ ones, r.1 ≤ s ∧ e ≤ r.2 := by
  simp only [covered, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hi, he⟩ := h
  obtain ⟨hm, hs⟩ := takeWhile_last s ones hi
  exact ⟨_, hm, hs, he⟩

/-- The logical table's entries: the stored ones, the identity past them. -/
theorem fullT_getD (v : Array E) {n : Nat} (i : Nat) (d : E) (hi : i < 4 * n) :
    (fullT v n).getD i d = v.getD i 1 := by
  simp [fullT, Array.getD_eq_getD_getElem?, hi]

/-- `OnesValid` on the stored entries. -/
theorem onesValid_iff {v : Array E} {n : Nat} {ones : List (Nat × Nat)} (h : v.size ≤ 4 * n)
    (hv : OnesValid (fullT v n) ones) :
    ∀ r ∈ ones, ∀ j, r.1 ≤ j → j < r.2 → ∀ c < 4, v.getD (4 * j + c) 1 = 1 := by
  intro r hr j h1 h2 c hc
  have := hv r hr j h1 h2 c hc
  by_cases hj : 4 * j + c < 4 * n
  · rwa [fullT_getD v _ _ hj] at this
  · simp [Array.getD_eq_getD_getElem?, show ¬ 4 * j + c < v.size by omega]

/-- **A covered group of the logical table is the identity.** -/
theorem loadL_covered {L : Nat → E} {ones : List (Nat × Nat)}
    (hv : ∀ r ∈ ones, ∀ j, r.1 ≤ j → j < r.2 → ∀ c < 4, L (4 * j + c) = 1) {g : Nat}
    (h : covered ones (16 * g) (16 * g + 16) = true) : loadL L g = onesGroup := by
  obtain ⟨r, hr, h1, h2⟩ := covered_sound h
  funext j p
  have := hv r hr (16 * g + 2 * p.1 + j.1 / 4) (by omega) (by omega) (j.1 % 4) (by omega)
  simp only [loadL, onesGroup]
  rw [← this]
  congr 1
  omega

theorem groupMsg_ones (eq : SplitEq) (g : Nat) : groupMsg eq g onesGroup = 0 := by
  simp [groupMsg, onesGroup, pairMsg_ones]

/-- `load` is the logical group of the stored entries. -/
theorem load_eq (v : Array E) (g : Nat) : load v g = loadL (fun i ↦ v.getD i 1) g := by
  funext j p
  simp only [load, loadRuns, loadL]
  rw [Nat.add_assoc]

/-! ## The message -/

/-- **The message kernel is a tree's message of its round polynomial.** -/
theorem message_eq (v : Array E) (ones : List (Nat × Nat)) (vars : List E) (x : E)
    (hrep : Rep v ones (2 * 2 ^ vars.length)) (h3 : 3 ≤ vars.length) :
    message v ones (SplitEq.new vars) = msg4 (treeRound (fullT v (2 * 2 ^ vars.length)) (x :: vars)) := by
  obtain ⟨-, hsize, hvalid⟩ := hrep
  have h3' := SplitEq.three_le_loBits h3
  set L : Nat → E := fun i ↦ v.getD i 1
  have hL := onesValid_iff hsize hvalid
  -- every group's term, skipped or not, is the logical group's
  have hterm : ∀ g, (if covered ones (16 * g) (16 * g + 16) then 0
      else groupMsg (SplitEq.new vars) g (load v g)) = groupMsg (SplitEq.new vars) g (loadL L g) := by
    intro g
    split
    · rename_i hc
      rw [loadL_covered hL hc, groupMsg_ones]
    · rw [load_eq]
  have hk : 2 ^ vars.length = 8 * 2 ^ (vars.length - 3) := by
    rw [show vars.length = vars.length - 3 + 3 by omega, Nat.pow_add]; simp; ring
  rw [message, sumTasks_eq]
  simp only [messageTask]
  simp only [Message.finish_eq, Message.value_foldl _ h3' _ (fun g ↦ covered ones (16 * g) (16 * g + 16)),
    Message.value_new, zero_add]
  rw [show (fun task ↦ ((List.range' (task * TASK) (min (task * TASK + TASK) ((v.size + 63) / 64) - task * TASK)).map
      fun g ↦ if covered ones (16 * g) (16 * g + 16) then 0 else groupMsg (SplitEq.new vars) g (load v g)).sum) =
      fun task ↦ ((chunk ((v.size + 63) / 64) task).map fun g ↦ groupMsg (SplitEq.new vars) g (loadL L g)).sum by
    funext task; rw [chunk, List.map_congr_left fun g _ ↦ hterm g]]
  rw [sum_chunks]
  refine sum_groupMsg vars x L _ (by omega) (fun i hi ↦ ?_) _ fun i hi ↦ fullT_getD v i 0 (by omega)
  simp [L, Array.getD_eq_getD_getElem?, show ¬ i < v.size by omega]

/-! ## The products -/

/-- **`productsInto` writes the products of the leading four-tuples**, at most one per tuple. -/
theorem productsInto_sound (c : Array E) :
    (productsInto c).size ≤ c.size / 4 ∧ ∀ i < (productsInto c).size,
      (productsInto c).getD i 0 =
        c.getD (4 * i) 0 * c.getD (4 * i + 1) 0 * (c.getD (4 * i + 2) 0 * c.getD (4 * i + 3) 0) := by
  refine ⟨by simp [productsInto]; omega, fun i hi ↦ ?_⟩
  have hi' : i < 16 * (c.size / 64) := by simpa [productsInto] using hi
  simp only [productsInto, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hi', dite_true,
    Option.getD_some, loadRuns, vmul]
  simp only [show ((0 : Fin 8) : Nat) = 0 from rfl, show ((1 : Fin 8) : Nat) = 1 from rfl,
    show ((2 : Fin 8) : Nat) = 2 from rfl, show ((3 : Fin 8) : Nat) = 3 from rfl,
    show ((4 : Fin 8) : Nat) = 4 from rfl, show ((5 : Fin 8) : Nat) = 5 from rfl,
    show ((6 : Fin 8) : Nat) = 6 from rfl, show ((7 : Fin 8) : Nat) = 7 from rfl]
  split
  · rename_i h
    rw [show 64 * (i / 16) + (8 * (i % 16 / 2) + 0) = 4 * i by omega,
      show 64 * (i / 16) + (8 * (i % 16 / 2) + 1) = 4 * i + 1 by omega,
      show 64 * (i / 16) + (8 * (i % 16 / 2) + 2) = 4 * i + 2 by omega,
      show 64 * (i / 16) + (8 * (i % 16 / 2) + 3) = 4 * i + 3 by omega]
  · rename_i h
    rw [show 64 * (i / 16) + (8 * (i % 16 / 2) + 4) = 4 * i by omega,
      show 64 * (i / 16) + (8 * (i % 16 / 2) + 5) = 4 * i + 1 by omega,
      show 64 * (i / 16) + (8 * (i % 16 / 2) + 6) = 4 * i + 2 by omega,
      show 64 * (i / 16) + (8 * (i % 16 / 2) + 7) = 4 * i + 3 by omega]

end ProverAsm.Model.Gkr.Vertical

end
