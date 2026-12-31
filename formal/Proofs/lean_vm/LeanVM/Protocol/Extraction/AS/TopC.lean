module

public import LeanVM.Protocol.Extraction.Fast.Lookup
public import LeanVM.Protocol.Rpm.ExtractF
import LeanVM.Protocol.Rpm.Paths
import LeanVM.Facts.Lanes
import LeanVM.Facts.LanesOf
public import LeanVM.Protocol.Extraction.Fast.Replay
import LeanVM.Protocol.KeccakHash
public import LeanVM.Protocol.Extraction.Fast.Transcript
public import LeanVM.Protocol.Whir.Sound.DescentT
import LeanVM.ToMathlib.Array
public import LeanVM.Protocol.Whir.Sound.DescentC
import LeanVM.Protocol.EndToEnd.Complete.Sumcheck
import LeanVM.Protocol.EndToEnd.Complete.Public
import LeanVM.Protocol.EndToEnd.Complete.BusLayout
import LeanVM.Protocol.EndToEnd.Complete.BusTables

/-!
# The committed words, computed

The agreement-set extractor reads every root's committed word off the adversary's answers. This
module brings that reading to the form the compiled extractor runs, in steps:

* the first forward answers as a sorted map;
* Keccak-256 over the first forward answers is the transcript's evaluations wherever those answer;
* the committed words through the transcript's preimage index (`wordM`, `leavesOf_eq`);
* the same words over arrays, each root's leaves inverted once (`wordsA`, `laneO_wordsA`);
* the levels' shapes as numbers (`wordsC`, `wordsC_eq`).
-/

namespace LeanVM.Extraction.AS

@[expose] public section

/-!
## The first forward answers, indexed

-/

section

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Extraction.Fast Common

attribute [local instance] lexOrd

end

/-!
## Keccak-256 over the first forward answers

A path the transcript's replay holds is a chain of forward queries from the zero state, each the
query that first fixed its edge, so the first forward query at each of its inputs: the sponge over
the transcript's first forward answers absorbs the path's bytes to the path's state. Hence wherever
the transcript's evaluations answer a message, Keccak-256 over the first forward answers gives the
same digest.
-/

/-!
## The committed words on the transcript's indices

Every root's committed word read through the transcript's preimage index (`wordM`): its leaves
are the statement's (`leavesOf`, `leavesOf_eq`).
-/

section

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.Whir.Params
open LeanVM.Extraction.Fast Common
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)

attribute [local instance] lexOrd

/-- **The committed leaves through the preimage index** are the statement's. -/
theorem leavesOf_eq (qs : List (PermutationQuery KeccakState × KeccakState)) (w h : ℕ)
    (root : Digest256) :
    Fast.leavesOf qs w h root =
      let P := keccakEvaluationsOfTranscript qs
      committedLeaves (lookupEvaluation P) (P.map (·.1)) root h w := by
  unfold Fast.leavesOf committedLeaves
  rw [← subtreeLeavesWith_preimage]
  have key : ∀ d, ∀ len ∈ [64, 8 * w],
      preimageIn (transcriptIndex qs (max 64 (8 * w))) d len =
        preimage (answerPairs (lookupEvaluation (keccakEvaluationsOfTranscript qs))
          ((keccakEvaluationsOfTranscript qs).map (·.1))) d len := fun d len hlen ↦ by
    have hL : len ≤ max 64 (8 * w) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlen
      omega
    rw [transcriptIndex, preimageIn_preimageIndex, answerPairs_firstAnswers,
      keccakEvaluationsFast_eq, ← filter_answerPairs, preimage_filter]
    intro p _ hp
    simp [hp, hL]
  exact subtreeLeavesWith_congr (fun d ↦ key d 64 (by simp)) (fun d ↦ key d (8 * w) (by simp)) h root

/-- The committed word of a root, through the preimage index. -/
def wordM (qs : List (PermutationQuery KeccakState × KeccakState)) (root : Digest256) (h w : ℕ) :
    ℕ → List K :=
  leafAt (Fast.leavesOf qs w h root) h w

end

/-!
## The committed words over arrays

Every root's leaves inverted once (`Fast.leavesOf`), its word held column by column (`wordsA`),
lane by lane the word `wordM` gives (`laneO_wordsA`).
-/

section

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.Whir.Params
open LeanVM.Extraction.Fast Common
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)

/-- Every root's word, column by column: its leaves inverted once. -/
def wordsA (μ R : ℕ) (qs : List (PermutationQuery KeccakState × KeccakState))
    (roots : List (Digest256 × ℕ × ℕ)) : List AV :=
  roots.mapIdx fun i x ↦
    let lv := Fast.leavesOf qs x.2.2 x.2.1 x.1
    Array.ofFn fun v : Fin (codesOf μ R i).n ↦ (lanesOf i laneBits (leafAt lv x.2.1 x.2.2 v)).toArray

theorem getD_lanesOf_nil (i ℓ j : ℕ) : (lanesOf i ℓ []).getD j 0 = 0 := by
  by_cases hi : i = 0
  · subst hi
    rw [getD_lanesOf_zero]
    simp
  · rw [lanesOf_of_ne_zero hi]
    rfl

theorem laneO_wordsA (μ R : ℕ) (qs : List (PermutationQuery KeccakState × KeccakState))
    (roots : List (Digest256 × ℕ × ℕ)) (i j : ℕ) (v : Fin (codesOf μ R i).n) :
    laneO i (roots.map fun x ↦ (x.2.1, x.2.2, wordM qs x.1 x.2.1 x.2.2)) (codesOf μ R i).n j v =
      (((wordsA μ R qs roots).getD i #[]).getD v #[]).getD j 0 := by
  unfold laneO Whir.Sound.wordOf wordsA
  by_cases hi : i < roots.length
  · have h1 : (roots.mapIdx fun i x ↦ Array.ofFn fun v : Fin (codesOf μ R i).n ↦
        (lanesOf i laneBits (leafAt (Fast.leavesOf qs x.2.2 x.2.1 x.1) x.2.1 x.2.2 v)).toArray).getD i #[] =
        Array.ofFn fun v : Fin (codesOf μ R i).n ↦ (lanesOf i laneBits (leafAt (Fast.leavesOf qs
          roots[i].2.2 roots[i].2.1 roots[i].1) roots[i].2.1 roots[i].2.2 v)).toArray := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_mapIdx, List.getElem?_eq_getElem hi]
      rfl
    simp only at h1 ⊢
    rw [h1, Array.getD_ofFn _ v.isLt, List.getElem?_map, List.getElem?_eq_getElem hi]
    simp [wordM, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  · have h1 : (roots.mapIdx fun i x ↦ Array.ofFn fun v : Fin (codesOf μ R i).n ↦
        (lanesOf i laneBits (leafAt (Fast.leavesOf qs x.2.2 x.2.1 x.1) x.2.1 x.2.2 v)).toArray).getD i #[] =
        #[] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_mapIdx, List.getElem?_eq_none (by omega)]
      rfl
    simp only at h1 ⊢
    rw [h1, List.getElem?_map, List.getElem?_eq_none (by omega)]
    simp [Array.getD_eq_getD_getElem?]
    rw [← List.getD_eq_getElem?_getD]
    exact getD_lanesOf_nil i _ j

end

/-!
## The committed words, compiled form

`wordsA` with the levels' shapes as numbers (`lvC`): `wordsC`, `wordsC_eq`.
-/

section

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.Whir.Params
open LeanVM.Extraction.Fast Common
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)

/-- Every root's word, column by column, the levels' shapes as numbers. -/
def wordsC (μ R : ℕ) (qs : List (PermutationQuery KeccakState × KeccakState))
    (roots : List (Digest256 × ℕ × ℕ)) : List AV :=
  roots.mapIdx fun i x ↦
    let lv := Fast.leavesOf qs x.2.2 x.2.1 x.1
    Array.ofFn fun v : Fin (2 ^ ((lvC μ R i).1 + (lvC μ R i).2.1)) ↦
      (lanesOf i laneBits (leafAt lv x.2.1 x.2.2 v)).toArray

theorem wordsC_eq (μ R : ℕ) (qs : List (PermutationQuery KeccakState × KeccakState))
    (roots : List (Digest256 × ℕ × ℕ)) : wordsC μ R qs roots = wordsA μ R qs roots := by
  unfold wordsC wordsA
  exact List.mapIdx_eq_mapIdx_iff.mpr fun _ _ ↦ rfl

end

end

end LeanVM.Extraction.AS
