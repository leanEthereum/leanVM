module

public import LeanVM.Guest.B1.LeanPcs.Witness
public import LeanVM.Guest.Fast.FunctionNames
import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«lean_pcs_claim_opening_proof»
import LeanVM.Guest.Data.ValNames.«lean_pcs_queries__L_loop0»

/-!
# A raw leanPCS statement's witness, its frames numbered

`B1.LeanPcs.leanPcsWitOf rd σ V` reads a raw leanPCS statement's claims and opening proofs off the frame map
`V`, every frame by its callee's index. Each index it names is a function's (`canon_levelFn`,
`canon_treeFn`, `canon_leafFn`, `canon_queriesFn`, `canon_leanPcsPathName`, `witness_lists_canon`), so
it reads the same off any frame map that agrees with `V` at the functions' indices
(`leanPcsWitOf_congr`), and off `V` read through `canonIndex` (**`leanPcsWitOf_canon`**): the form the
decoder's frame map, keyed by index, gives it.
-/

namespace LeanVM.Guest.Fast

open LeanVM.Parameters LeanVM.Core LeanVM.Guest.B1 LeanVM.Guest.B1.LeanPcs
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

theorem witness_lists_canon : leanPcsPathNames.all isFunctionIndex = true ∧
    shakeWindowNames.all isFunctionIndex = true ∧ shakePartNames.all isFunctionIndex = true ∧
    canonIndex (fn_idx% «verify_lean_pcs_statement») = fn_idx% «verify_lean_pcs_statement» ∧
    canonIndex (fn_idx% «lean_pcs_claim_opening_proof») = fn_idx% «lean_pcs_claim_opening_proof» ∧
    canonIndex (fn_idx% «lean_pcs_open») = fn_idx% «lean_pcs_open» ∧
    canonIndex (fn_idx% «lean_pcs_final») = fn_idx% «lean_pcs_final» := by
  decide +kernel

theorem canon_leanPcsPathName {c w : ℕ} (hw1 : 1 ≤ w) (hw4 : w ≤ 4) (hc : c < 3 + 6 * w) :
    canonIndex (leanPcsPathName c w) = leanPcsPathName c w :=
  canon_of_all witness_lists_canon.1 (ppPlace_shape w hw1 hw4 c hc).1

/-- The windows of a level of an opening proof of `2^n` words, `16 ≤ n ≤ 32`: one to four. -/
theorem levelWindows_range {n i : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (hi : i < levelCount n) :
    1 ≤ levelWindows n i ∧ levelWindows n i ≤ 4 :=
  ⟨(levelTables h16 h32 hi).windows_pos,
    (levelTables h16 h32 hi).windows_le⟩

/-! ## The witness off frame maps that agree at the functions' indices -/

section Congr

variable {V V' : FrameMap} (h : ∀ f, canonIndex f = f → V f = V' f)
include h

private theorem walkFrames_congr (σ : Val) (k0 n : ℕ) :
    walkFrames V σ k0 n = walkFrames V' σ k0 n := by
  unfold walkFrames
  refine List.map_congr_left fun v _ ↦ ?_
  have hk : logGT (σ (.n (pwAt k0 v))) (2 ^ qw) < shakeWindowNames.length :=
    logGT_lt _ (by decide)
  dsimp only
  rw [h _ (canon_of_all witness_lists_canon.2.1 hk)]

private theorem partFrame_congr (σ : Val) (d w : ℕ) : partFrame V σ d w = partFrame V' σ d w := by
  unfold partFrame
  split
  · rfl
  · have ha : logGT (σ (.n (ppPartV (ppB d) (ppMergeX d w)))) leanPcsPartArms <
        shakePartNames.length := logGT_lt _ (by decide)
    dsimp only
    rw [h _ (canon_of_all witness_lists_canon.2.2.1 ha)]

private theorem pathFrames_congr (σ : Val) (c w : ℕ) :
    pathFrames V σ c w = pathFrames V' σ c w := by
  unfold pathFrames
  rw [walkFrames_congr h, walkFrames_congr h, partFrame_congr h]

private theorem pathWitness_congr (c w : ℕ) (rd : Reader) (σ : Val) (q : ℕ) (row : List K) :
    pathWitness c w rd V σ q row = pathWitness c w rd V' σ q row := by
  unfold pathWitness
  rw [pathFrames_congr h]

private theorem walkedAt_congr (rd : Reader) (i : ℕ) {w : ℕ} (hw1 : 1 ≤ w) (hw4 : w ≤ 4)
    (links eqw tabs leaves reached : E) (la : List E) (j : ℕ) :
    walkedAt rd V i w links eqw tabs leaves reached la j =
      walkedAt rd V' i w links eqw tabs leaves reached la j := by
  unfold walkedAt
  dsimp only
  rw [h _ (canon_queriesFn i hw1 hw4).2]
  have htie := logGT_lt (V' (queriesLoopFn i w) (gen ^ j :: la) []
    (.n (valf% «lean_pcs_queries» «_loop0» "slot[1]"))) (b := leanPcsTies w) (by show 0 < 3 + 6 * w; omega)
  generalize logGT (V' (queriesLoopFn i w) (gen ^ j :: la) []
    (.n (valf% «lean_pcs_queries» «_loop0» "slot[1]"))) (leanPcsTies w) = tie at htie ⊢
  rw [h _ (canon_leanPcsPathName hw1 hw4 (show tie < 3 + 6 * w from htie)), h _ (canon_leafFn i),
    pathWitness_congr h]

private theorem leanPcsWalkOf_congr (rd : Reader) {n i : ℕ} (hw1 : 1 ≤ levelWindows n i)
    (hw4 : levelWindows n i ≤ 4) (σt : Val) (queries tabs : E) :
    leanPcsWalkOf rd V n i σt queries tabs = leanPcsWalkOf rd V' n i σt queries tabs := by
  unfold leanPcsWalkOf
  dsimp only
  rw [h _ (canon_queriesFn i hw1 hw4).1]
  exact List.map_congr_left fun j _ ↦ walkedAt_congr h rd i hw1 hw4 _ _ _ _ _ _ j

private theorem leanPcsPhaseOf_congr (rd : Reader) {n i : ℕ} (hw1 : 1 ≤ levelWindows n i)
    (hw4 : levelWindows n i ≤ 4) (σt : Val) (queries tabs : E) :
    leanPcsPhaseOf rd V n i σt queries tabs = leanPcsPhaseOf rd V' n i σt queries tabs := by
  unfold leanPcsPhaseOf
  rw [leanPcsWalkOf_congr h rd hw1 hw4]

private theorem leanPcsLevelOf_congr (rd : Reader) {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (σo : Val)
    (tabs : E) {i : ℕ} (hi : i < levelCount n) :
    leanPcsLevelOf rd V n σo tabs i = leanPcsLevelOf rd V' n σo tabs i := by
  obtain ⟨hw1, hw4⟩ := levelWindows_range h16 h32 hi
  unfold leanPcsLevelOf
  dsimp only
  rw [h _ (canon_levelFn i), h _ (canon_treeFn i), h _ witness_lists_canon.2.2.2.2.2.2]
  split
  · exact leanPcsPhaseOf_congr h rd hw1 hw4 _ _ _
  · exact leanPcsPhaseOf_congr h rd hw1 hw4 _ _ _

private theorem leanPcsOpeningProofOf_congr (rd : Reader) (hl tabs : E) :
    leanPcsOpeningProofOf rd V hl tabs = leanPcsOpeningProofOf rd V' hl tabs := by
  unfold leanPcsOpeningProofOf
  dsimp only
  rw [h _ witness_lists_canon.2.2.2.2.1, h _ witness_lists_canon.2.2.2.2.2.1]
  have hm := logGT_lt (V' (fn_idx% «lean_pcs_claim_opening_proof») [hl, tabs] []
    (.n (val% «lean_pcs_claim_opening_proof» "nsel"))) (b := leanPcsNSizes) (by decide)
  generalize logGT (V' (fn_idx% «lean_pcs_claim_opening_proof») [hl, tabs] []
    (.n (val% «lean_pcs_claim_opening_proof» "nsel"))) leanPcsNSizes = m at hm ⊢
  have h16 : 16 ≤ leanPcsMinVars + m := by show 16 ≤ 16 + m; omega
  have h32 : leanPcsMinVars + m ≤ 32 := by
    have : m < 17 := hm
    show 16 + m ≤ 32; omega
  refine congrArg (LeanVM.Node.OpenedLeanPcsClaim.mk _) (congrArg (proofOfRead _ _ _) ?_)
  exact List.map_congr_left fun i hi ↦
    leanPcsLevelOf_congr h rd h16 h32 _ tabs (List.mem_range.mp hi)

/-- **The witness reads the same off frame maps that agree at the functions' indices.** -/
theorem leanPcsWitOf_congr (rd : Reader) (σ : Val) : leanPcsWitOf rd σ V = leanPcsWitOf rd σ V' := by
  unfold leanPcsWitOf
  exact List.map_congr_left fun c _ ↦ leanPcsOpeningProofOf_congr h rd _ _

end Congr

/-- **The witness off a frame map read through `canonIndex` is the witness off the frame map.** -/
theorem leanPcsWitOf_canon (rd : Reader) (σ : Val) (V : FrameMap) :
    leanPcsWitOf rd σ (fun k ↦ V (canonIndex k)) = leanPcsWitOf rd σ V :=
  leanPcsWitOf_congr (fun f hf ↦ by rw [hf]) rd σ

end

end LeanVM.Guest.Fast
