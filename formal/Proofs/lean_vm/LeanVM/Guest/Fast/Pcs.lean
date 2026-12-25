module

public import LeanVM.Guest.B1.Pcs.Witness
public import LeanVM.Guest.Fast.FunctionNames
import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«pcs_claim_opening»
import LeanVM.Guest.Data.ValNames.«pcs_queries__L_loop0»

/-!
# A raw leanPCS statement's witness, its frames numbered

`B1.Pcs.pcsWitOf rd σ V` reads a raw leanPCS statement's claims and openings off the frame map `V`,
every frame by its callee's index. Each index it names is a function's (`canon_levelFn`,
`canon_treeFn`, `canon_leafFn`, `canon_queriesFn`, `canon_pcsPathName`, `witness_lists_canon`), so
it reads the same off any frame map that agrees with `V` at the functions' indices
(`pcsWitOf_congr`), and off `V` read through `canonIndex` (**`pcsWitOf_canon`**): the form the
decoder's frame map, keyed by index, gives it.
-/

namespace LeanVM.Guest.Fast

open LeanVM.Parameters LeanVM.Core LeanVM.Guest.B1 LeanVM.Guest.B1.Pcs
open LeanVM.Protocol.Verifier LeanPcs

@[expose] public section

/-! ## The specializations are functions' indices -/

theorem canon_of_all {l : List ℕ} (h : l.all isFunctionIndex = true) {i : ℕ}
    (hi : i < l.length) : canonIndex (l.getD i 0) = l.getD i 0 := by
  rw [List.getD_eq_getElem _ _ hi, canonIndex,
    ite_eq_left (List.all_eq_true.mp h _ (List.getElem_mem hi))]

theorem canon_levelFn (i : ℕ) : canonIndex (levelFn i) = levelFn i := by
  unfold levelFn; split <;> decide +kernel

theorem canon_treeFn (i : ℕ) : canonIndex (treeFn i) = treeFn i := by
  unfold treeFn; split <;> decide +kernel

theorem canon_leafFn (i : ℕ) : canonIndex (leafFn i) = leafFn i := by
  unfold leafFn; split <;> decide +kernel

theorem canon_queriesFn (i : ℕ) {w : ℕ} (hw1 : 1 ≤ w) (hw4 : w ≤ 4) :
    canonIndex (queriesFn i w) = queriesFn i w ∧
      canonIndex (queriesLoopFn i w) = queriesLoopFn i w := by
  have h : ∀ v < 4, (canonIndex (queriesFn 0 (v + 1)) = queriesFn 0 (v + 1) ∧
        canonIndex (queriesLoopFn 0 (v + 1)) = queriesLoopFn 0 (v + 1)) ∧
      canonIndex (queriesFn 1 (v + 1)) = queriesFn 1 (v + 1) ∧
        canonIndex (queriesLoopFn 1 (v + 1)) = queriesLoopFn 1 (v + 1) := by decide +kernel
  have hv := h (w - 1) (by omega)
  rw [show w - 1 + 1 = w by omega] at hv
  by_cases hi : i = 0
  · subst hi; exact hv.1
  · have e1 : queriesFn i w = queriesFn 1 w := by
      unfold queriesFn; rw [ite_eq_right hi, ite_eq_right (by omega)]
    have e2 : queriesLoopFn i w = queriesLoopFn 1 w := by
      unfold queriesLoopFn; rw [ite_eq_right hi, ite_eq_right (by omega)]
    rw [e1, e2]; exact hv.2

theorem witness_lists_canon : pcsPathNames.all isFunctionIndex = true ∧
    shakeWindowNames.all isFunctionIndex = true ∧ shakePartNames.all isFunctionIndex = true ∧
    canonIndex (fn_idx% «verify_lean_pcs_statement») = fn_idx% «verify_lean_pcs_statement» ∧
    canonIndex (fn_idx% «pcs_claim_opening») = fn_idx% «pcs_claim_opening» ∧
    canonIndex (fn_idx% «pcs_open») = fn_idx% «pcs_open» ∧
    canonIndex (fn_idx% «pcs_final») = fn_idx% «pcs_final» := by
  decide +kernel

theorem canon_pcsPathName {c w : ℕ} (hw1 : 1 ≤ w) (hw4 : w ≤ 4) (hc : c < 3 + 6 * w) :
    canonIndex (pcsPathName c w) = pcsPathName c w :=
  canon_of_all witness_lists_canon.1 (ppPlace_shape w hw1 hw4 c hc).1

private theorem idxBelow_lt_bound (w : ℕ) : ∀ (tab : List ℕ) (i m : ℕ), 0 < m →
    idxBelow w tab i m < i + m
  | [], _, _, h => by simp only [idxBelow]; omega
  | _ :: _, _, 0, h => absurd h (Nat.lt_irrefl 0)
  | _ :: ts, i, m + 1, _ => by
    unfold idxBelow
    split
    · omega
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · cases ts <;> simp only [idxBelow] <;> omega
      · have := idxBelow_lt_bound w ts (i + 1) m hm
        omega

/-- The exponent `logGT` finds is below its bound. -/
theorem logGT_lt (x : E) {b : ℕ} (hb : 0 < b) : logGT x b < b := by
  unfold logGT
  split
  · simpa using idxBelow_lt_bound _ gLanes 0 b hb
  · exact hb

/-- The windows of a level of an opening of `2^n` words, `16 ≤ n ≤ 32`: one to four. -/
theorem levelWindows_range {n i : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (hi : i < levelCount n) :
    1 ≤ levelWindows n i ∧ levelWindows n i ≤ 4 :=
  ⟨(levelTables h16 h32 hi).2.2.2.2.2.2.2.2.2.2.2.1,
    (levelTables h16 h32 hi).2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-! ## The witness off frame maps that agree at the functions' indices -/

section Congr

variable {V V' : FrameMap} (h : ∀ f, canonIndex f = f → V f = V' f)
include h

theorem walkFrames_congr (σ : Val) (k0 n : ℕ) : walkFrames V σ k0 n = walkFrames V' σ k0 n := by
  unfold walkFrames
  refine List.map_congr_left fun v _ ↦ ?_
  have hk : logGT (σ (.n (pwAt k0 v))) (2 ^ qw) < shakeWindowNames.length :=
    logGT_lt _ (by decide)
  dsimp only
  rw [h _ (canon_of_all witness_lists_canon.2.1 hk)]

theorem partFrame_congr (σ : Val) (d w : ℕ) : partFrame V σ d w = partFrame V' σ d w := by
  unfold partFrame
  split
  · rfl
  · have ha : logGT (σ (.n (ppPartV (ppB d) (ppMergeX d w)))) pcsPartArms <
        shakePartNames.length := logGT_lt _ (by decide)
    dsimp only
    rw [h _ (canon_of_all witness_lists_canon.2.2.1 ha)]

theorem pathFrames_congr (σ : Val) (c w : ℕ) : pathFrames V σ c w = pathFrames V' σ c w := by
  unfold pathFrames
  rw [walkFrames_congr h, walkFrames_congr h, partFrame_congr h]

theorem pathWitness_congr (c w : ℕ) (rd : Reader) (σ : Val) (q : ℕ) (row : List K) :
    pathWitness c w rd V σ q row = pathWitness c w rd V' σ q row := by
  unfold pathWitness
  rw [pathFrames_congr h]

theorem walkedAt_congr (rd : Reader) (i : ℕ) {w : ℕ} (hw1 : 1 ≤ w) (hw4 : w ≤ 4)
    (links eqw tabs leaves reached : E) (la : List E) (j : ℕ) :
    walkedAt rd V i w links eqw tabs leaves reached la j =
      walkedAt rd V' i w links eqw tabs leaves reached la j := by
  unfold walkedAt
  dsimp only
  rw [h _ (canon_queriesFn i hw1 hw4).2]
  have htie := logGT_lt (V' (queriesLoopFn i w) (gen ^ j :: la) []
    (.n (valf% «pcs_queries» «_loop0» "slot[1]"))) (b := pcsTies w) (by show 0 < 3 + 6 * w; omega)
  generalize logGT (V' (queriesLoopFn i w) (gen ^ j :: la) []
    (.n (valf% «pcs_queries» «_loop0» "slot[1]"))) (pcsTies w) = tie at htie ⊢
  rw [h _ (canon_pcsPathName hw1 hw4 (show tie < 3 + 6 * w from htie)), h _ (canon_leafFn i),
    pathWitness_congr h]

theorem pcsWalkOf_congr (rd : Reader) {n i : ℕ} (hw1 : 1 ≤ levelWindows n i)
    (hw4 : levelWindows n i ≤ 4) (σt : Val) (queries tabs : E) :
    pcsWalkOf rd V n i σt queries tabs = pcsWalkOf rd V' n i σt queries tabs := by
  unfold pcsWalkOf
  dsimp only
  rw [h _ (canon_queriesFn i hw1 hw4).1]
  exact List.map_congr_left fun j _ ↦ walkedAt_congr h rd i hw1 hw4 _ _ _ _ _ _ j

theorem pcsPhaseOf_congr (rd : Reader) {n i : ℕ} (hw1 : 1 ≤ levelWindows n i)
    (hw4 : levelWindows n i ≤ 4) (σt : Val) (queries tabs : E) :
    pcsPhaseOf rd V n i σt queries tabs = pcsPhaseOf rd V' n i σt queries tabs := by
  unfold pcsPhaseOf
  rw [pcsWalkOf_congr h rd hw1 hw4]

theorem pcsLevelOf_congr (rd : Reader) {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (σo : Val)
    (tabs : E) {i : ℕ} (hi : i < levelCount n) :
    pcsLevelOf rd V n σo tabs i = pcsLevelOf rd V' n σo tabs i := by
  obtain ⟨hw1, hw4⟩ := levelWindows_range h16 h32 hi
  unfold pcsLevelOf
  dsimp only
  rw [h _ (canon_levelFn i), h _ (canon_treeFn i), h _ witness_lists_canon.2.2.2.2.2.2]
  split
  · exact pcsPhaseOf_congr h rd hw1 hw4 _ _ _
  · exact pcsPhaseOf_congr h rd hw1 hw4 _ _ _

theorem pcsOpeningOf_congr (rd : Reader) (hl tabs : E) :
    pcsOpeningOf rd V hl tabs = pcsOpeningOf rd V' hl tabs := by
  unfold pcsOpeningOf
  dsimp only
  rw [h _ witness_lists_canon.2.2.2.2.1, h _ witness_lists_canon.2.2.2.2.2.1]
  have hm := logGT_lt (V' (fn_idx% «pcs_claim_opening») [hl, tabs] []
    (.n (val% «pcs_claim_opening» "nsel"))) (b := pcsNSizes) (by decide)
  generalize logGT (V' (fn_idx% «pcs_claim_opening») [hl, tabs] []
    (.n (val% «pcs_claim_opening» "nsel"))) pcsNSizes = m at hm ⊢
  have h16 : 16 ≤ pcsMinVars + m := by show 16 ≤ 16 + m; omega
  have h32 : pcsMinVars + m ≤ 32 := by
    have : m < 17 := hm
    show 16 + m ≤ 32; omega
  refine Prod.ext rfl (congrArg (proofOfRead _ _ _) ?_)
  exact List.map_congr_left fun i hi ↦
    pcsLevelOf_congr h rd h16 h32 _ tabs (List.mem_range.mp hi)

/-- **The witness reads the same off frame maps that agree at the functions' indices.** -/
theorem pcsWitOf_congr (rd : Reader) (σ : Val) : pcsWitOf rd σ V = pcsWitOf rd σ V' := by
  unfold pcsWitOf
  exact List.map_congr_left fun c _ ↦ pcsOpeningOf_congr h rd _ _

end Congr

/-- **The witness off a frame map read through `canonIndex` is the witness off the frame map.** -/
theorem pcsWitOf_canon (rd : Reader) (σ : Val) (V : FrameMap) :
    pcsWitOf rd σ (fun k ↦ V (canonIndex k)) = pcsWitOf rd σ V :=
  pcsWitOf_congr (fun f hf ↦ by rw [hf]) rd σ

end

end LeanVM.Guest.Fast
