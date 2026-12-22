module

public import ProverAsm.Model.Gkr.Products.Fold

/-!
# The scalar round message

`round_message_scalar` on a layer that represents the table `T` is `T`'s message, `msg4` of the
specification's per-tree round polynomial (`roundMessageScalar_eq`): its windows cover the full
pairs, the identity pairs and the pairs past the stored rows add nothing, and an odd last row pairs
with the identity.
-/

@[expose] public section

namespace ProverAsm.Model.Gkr

open LeanVM.Parameters LeanVM.Prover

/-- Pair `b`'s weighted message in the table `T` against the point `vars`. -/
def pairTerm (T : Array E) (vars : List E) (b : Nat) : Msg :=
  scale ((eqTable vars).getD b 0) (msg4 (lineProd 2 T b))

theorem pairTerm_ones {T : Array E} (vars : List E) {b : Nat}
    (h : ∀ c < 8, T.getD (8 * b + c) 0 = 1) : pairTerm T vars b = 0 := by
  rw [pairTerm, msg4_lineProd_ones T b h, scale_zero]

theorem pairTerm_beyond (T : Array E) {vars : List E} {b : Nat} (h : 2 ^ vars.length ≤ b) :
    pairTerm T vars b = 0 := by
  rw [pairTerm, getD_ge (by rw [size_eqTable]; exact h)]
  funext i; simp [scale]

/-- A tree's message as the list sum of its pairs' terms. -/
theorem msg4_treeRound_list (T : Array E) (x : E) (vars : List E) :
    msg4 (treeRound T (x :: vars)) = ((List.range' 0 (2 ^ vars.length)).map (pairTerm T vars)).sum := by
  rw [msg4_treeRound, sum_range'_map]
  simp [pairTerm]

theorem sum_map_zero {G : Nat → Msg} {s k : Nat} (h : ∀ p, s ≤ p → p < s + k → G p = 0) :
    ((List.range' s k).map G).sum = 0 := by
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  rw [List.mem_range'_1] at hp
  exact h p hp.1 hp.2

/-- A pair whose two rows a run of `ones` holds adds nothing, in a table of `2^|vars|` pairs. -/
theorem pairTerm_covered_of {T : Array E} {ones : List (Nat × Nat)} (hv : OnesValid T ones)
    (vars : List E) (hsz : T.size = 8 * 2 ^ vars.length) {b : Nat}
    (hcov : Covered (coarsen ones 1) b) : pairTerm T vars b = 0 := by
  by_cases hb : 2 ^ vars.length ≤ b
  · exact pairTerm_beyond _ hb
  obtain ⟨q, hq, hq1, hq2⟩ := hcov
  obtain ⟨-, q', hq', h1, h2⟩ := mem_coarsen hq
  apply pairTerm_ones
  intro c hc
  rw [getD_of_lt (by omega) 0 1]
  by_cases hc4 : c < 4
  · have := hv q' hq' (2 * b) (by omega) (by omega) c hc4
    rwa [show 4 * (2 * b) + c = 8 * b + c by omega] at this
  · have := hv q' hq' (2 * b + 1) (by omega) (by omega) (c - 4) (by omega)
    rwa [show 4 * (2 * b + 1) + (c - 4) = 8 * b + c by omega] at this

/-- A pair whose two rows a run of `ones` holds adds nothing. -/
theorem pairTerm_covered {v : Array E} {ones : List (Nat × Nat)} {n : Nat} (h : Rep v ones n)
    (vars : List E) (hn : n = 2 * 2 ^ vars.length) {b : Nat} (hcov : Covered (coarsen ones 1) b) :
    pairTerm (fullT v n) vars b = 0 :=
  pairTerm_covered_of h.2.2 vars (by rw [size_fullT]; omega) hcov

/-- The lines of a stored pair are the logical table's. -/
theorem lines_fullT {v : Array E} {n b : Nat} (hb : 8 * b + 8 ≤ v.size) (hle : v.size ≤ 4 * n) :
    LayerState.lines v b (fun c ↦ v.getD (8 * b + 4 + c) 0) =
      LayerState.lines (fullT v n) b (fun c ↦ (fullT v n).getD (8 * b + 4 + c) 0) := by
  funext c
  have hc := c.2
  simp only [LayerState.lines]
  rw [getD_fullT v n (by omega), getD_fullT v n (by omega),
    getD_of_lt (show 8 * b + c.1 < v.size by omega) 0 1,
    getD_of_lt (show 8 * b + 4 + c.1 < v.size by omega) 0 1]

/-- **A window of `round_message_scalar`** is the sum of its pairs' terms in the table. -/
theorem openRuns_sum {V : VerticalKernels} (st : LayerState V) (vars : List E)
    (h : Rep st.values st.ones st.logicalRows) (hs : Sorted st.ones)
    (hn : st.logicalRows = 2 * 2 ^ vars.length) (lo hi : Nat) (hhi : hi ≤ st.values.size / 4 / 2) :
    sumOpenRuns (lo, hi) (coarsen st.ones 1) (fun run ↦ (SplitEq.new vars).sum run
        fun pair w ↦ quarticSummand
          (LayerState.lines st.values pair fun c ↦ st.values.getD (8 * pair + 4 + c) 0) w) =
      ((List.range' lo (hi - lo)).map (pairTerm (fullT st.values st.logicalRows) vars)).sum := by
  have hle := h.2.1
  apply sumOpenRuns_eq (sorted_coarsen hs 1) lo hi _ fun p hp ↦ pairTerm_covered h vars hn hp
  intro run hrun
  exact SplitEq.sum_new vars run _ _ fun p h1 h2 ↦
    ⟨by have := hrun p h1 h2; omega, fun w ↦ by
      rw [lines_fullT (by have := hrun p h1 h2; omega) hle, quarticSummand_lines]⟩

/-- **`round_message_scalar` is the tree's message.** -/
theorem roundMessageScalar_eq {V : VerticalKernels} (threads : Nat) (st : LayerState V)
    (vars : List E) (x : E) (h : Rep st.values st.ones st.logicalRows) (hs : Sorted st.ones)
    (hn : st.logicalRows = 2 * 2 ^ vars.length) :
    st.roundMessageScalar threads (SplitEq.new vars) =
      msg4 (treeRound (fullT st.values st.logicalRows) (x :: vars)) := by
  have h4 := h.1
  have hle := h.2.1
  generalize hT : fullT st.values st.logicalRows = T
  have hwin : ∀ lo hi, hi ≤ st.values.size / 4 / 2 →
      sumOpenRuns (lo, hi) (coarsen st.ones 1) (fun run ↦ (SplitEq.new vars).sum run
        fun pair w ↦ quarticSummand
          (LayerState.lines st.values pair fun c ↦ st.values.getD (8 * pair + 4 + c) 0) w) =
        ((List.range' lo (hi - lo)).map (pairTerm T vars)).sum :=
    fun lo hi hhi ↦ hT ▸ openRuns_sum st vars h hs hn lo hi hhi
  rw [msg4_treeRound_list, LayerState.roundMessageScalar]
  generalize hfp : st.values.size / 4 / 2 = fp
  rw [hfp] at hwin
  have hfpN : fp ≤ 2 ^ vars.length := by omega
  have e1 := range'_split (a := 0) (b := fp) (c := fp + st.values.size / 4 % 2) (by omega)
    (by omega)
  have e2 := range'_split (a := 0) (b := fp + st.values.size / 4 % 2) (c := 2 ^ vars.length)
    (by omega) (by omega)
  simp only [Nat.sub_zero, Nat.add_sub_cancel_left] at e1 e2
  rw [← e2, ← e1]
  rw [List.map_append, List.map_append, List.sum_append, List.sum_append,
    sum_map_zero (G := pairTerm T vars) (s := fp + st.values.size / 4 % 2)
      (k := 2 ^ vars.length - (fp + st.values.size / 4 % 2)) (fun p h1 h2 ↦ by
      by_cases hp : 2 ^ vars.length ≤ p
      · exact pairTerm_beyond _ hp
      apply pairTerm_ones
      intro c hc
      rw [← hT, getD_fullT _ _ (by omega), getD_ge (by omega)]), add_zero]
  generalize hR : windowRows threads fp = R
  have hR0 : 0 < R := hR ▸ windowRows_pos _ _
  rw [show (fun index ↦ sumOpenRuns (index * R, min (index * R + R) fp) (coarsen st.ones 1)
      fun run ↦ (SplitEq.new vars).sum run fun pair w ↦ quarticSummand
        (LayerState.lines st.values pair fun c ↦ st.values.getD (8 * pair + 4 + c) 0) w) =
      fun index ↦ ((List.range' (index * R) (min (index * R + R) fp - index * R)).map
        (pairTerm T vars)).sum from funext fun index ↦ hwin _ _ (by omega),
    sumTasks_windows fp R hR0]
  split
  · rename_i hev
    rw [show st.values.size / 4 % 2 = 0 by omega, List.range'_zero, List.map_nil, List.sum_nil,
      add_zero]
  · rename_i hodd
    rw [show st.values.size / 4 % 2 = 1 by omega, add4_eq]
    congr 1
    rw [SplitEq.sum_new vars (fp, fp + 1) (fun b ↦ msg4 (lineProd 2 T b)) _
      fun p h1 h2 ↦ ⟨by dsimp only at h1 h2; omega, fun w ↦ ?_⟩]
    · simp only [Nat.add_sub_cancel_left]; rfl
    have hp : p = fp := by dsimp only at h1 h2; omega
    subst hp
    rw [← quarticSummand_lines, ← hT]
    congr 1
    funext c
    have hc := c.2
    simp only [LayerState.lines]
    rw [getD_fullT _ _ (by omega), getD_fullT _ _ (by omega),
      getD_ge (v := st.values) (i := 8 * p + 4 + c.1) (by omega),
      getD_of_lt (show 8 * p + c.1 < st.values.size by omega) 0 1]

end ProverAsm.Model.Gkr

end
