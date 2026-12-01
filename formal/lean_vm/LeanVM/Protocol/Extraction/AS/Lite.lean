/-
  LeanVM.Protocol.Extraction.AS.Lite

  The agreement-set extractor on the store of the transcript's sponge graph, on the layout's
  fields it reads.
-/

module

import LeanVM.Wire.ReadWrite
public import LeanVM.Protocol.LeanVMRpmASC
public import LeanVM.Protocol.Extraction.AS.LiteLayout
public import LeanVM.Protocol.Whir.Sound.StackA
import LeanVM.Prover.Ntt
import LeanVM.ToMathlib.Array
public import LeanVM.Protocol.Whir.Sound.DescentC
public import LeanVM.Protocol.Extraction.Fast.RunVec

open EthLib.Cryptography.Hash.Keccak (State keccakF Lanes4 forward256)

section

/-!
# The extractor on the store of the transcript's sponge graph

`extractM prog input g π`: `extractASF` on the store `g` (`transcriptGraph`): the permutation
answered by its first forward answers (`forward256`), the bytecode's digest Keccak-256 over them
(`graphHash`), and every root's committed word read through its preimages (`graphPreimage`). It is
the skeleton's extractor on the store (`extractM_eq_ASF`).
-/

namespace LeanVM.Extraction.AS

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Params
open LeanVM.Extraction.Fast Common
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)

@[expose] public section

attribute [local instance] lexOrd

variable {D : NearDecoder} (W : ValsDecoder D)

/-- The extractor's finish with the committed words given by `word root height width`. -/
def finishW (prog : LeanIsaProgram) (input : PublicInput) (word : Lanes4 → ℕ → ℕ → ℕ → List K)
    (r : (Bool × ((Verifier.Layout × ℕ) × WhirTrace)) × VerifierProgramState) :
    Option (Execution prog) :=
  if hμ : laneBits ≤ r.1.2.1.1.stackLog then
    if hn : 2 ^ (r.1.2.1.1.stackLog - laneBits) ≤ (codesOf r.1.2.1.1.stackLog r.1.2.1.2 0).n then
      (descendTraceV W (codesOf r.1.2.1.1.stackLog r.1.2.1.2)
        (r.2.roots.map fun x ↦ (x.2.1, x.2.2, word x.1 x.2.1 x.2.2))
        r.1.2.2 0).bind fun T ↦
      if hm : T.1 = laneBits then
        Extraction.candidateExecution prog input r.1.2.1.1 (stackV hμ hn (hm ▸ T.2)).values
      else none
    else none
  else none

theorem finishAS_eq (prog : LeanIsaProgram) (input : PublicInput) (pre : Lanes4 → ℕ → Option Bytes)
    (r : (Bool × ((Verifier.Layout × ℕ) × WhirTrace)) × VerifierProgramState) :
    finishAS W prog input pre r =
      finishW W prog input (fun root h w ↦ Extraction.committedWordR pre root h w) r :=
  rfl

/-- A root's leaves, through the store's preimages. -/
def leavesG (g : Ram.Dict) (w h : ℕ) (root : Lanes4) : Array (List K) :=
  subtreeLeaves (graphPreimage g) w h root

/-- The committed word of a root, through the store's preimages. -/
def wordM (g : Ram.Dict) (root : Lanes4) (h w : ℕ) : ℕ → List K :=
  leafAt (leavesG g w h root) h w

/-- **The agreement-set extractor on the store of the transcript's sponge graph.** -/
def extractM (prog : LeanIsaProgram) (input : PublicInput) (g : Ram.Dict) (π : Proof) :
    Option (Execution prog) :=
  let F := forward256 g
  (seedWithHash (graphHash g) F (bytecodeWords prog) (publicInputDigest input)).bind fun seed ↦
  (skelReplay F skSizes (startState π seed)).bind fun r₁ ↦
  (decSizes (bytecodeWords prog) r₁.1).bind fun a ↦
  (skelReplay F (skBody a.1 a.2) r₁.2).bind fun r₂ ↦
  (decBody a.1 a.2 r₂.1).bind fun tr ↦
  finishW W prog input (wordM g) ((true, (a, tr)), r₂.2)

/-- **It is the skeleton's extractor on the store.** -/
theorem extractM_eq_ASF (prog : LeanIsaProgram) (input : PublicInput) (g : Ram.Dict) (π : Proof) :
    extractM W prog input g π =
      extractASF W prog input (graphHash g) (graphPreimage g) (forward256 g) π := by
  unfold extractM extractASF
  rw [seedRun_leanVmSeed]
  rfl
end
end LeanVM.Extraction.AS

end

section

/-!
# The extractor over arrays

`extractA prog input g π`: `extractM` over one-error decoding, its finish over arrays
(`finishA`): every root's leaves inverted once (`leavesG`), its word held column by column
(`wordsA`), the descent over arrays (`descendTraceA`), level 0's stack from its array (`stackA`).
It is `extractM newtonValsDecoder` (`extractA_eq`).
-/

namespace LeanVM.Extraction.AS

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Params
open LeanVM.Extraction.Fast Common
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)

@[expose] public section

/-- Every root's word, column by column: its leaves inverted once. -/
def wordsA (μ R : ℕ) (g : Ram.Dict)
    (roots : List (Lanes4 × ℕ × ℕ)) : List AV :=
  roots.mapIdx fun i x ↦
    let lv := leavesG g x.2.2 x.2.1 x.1
    Array.ofFn fun v : Fin (codesOf μ R i).n ↦ (lanesOf i (leafAt lv x.2.1 x.2.2 v)).toArray

/-- **The extractor's finish over arrays.** -/
def finishA (prog : LeanIsaProgram) (input : PublicInput)
    (g : Ram.Dict)
    (r : (Bool × ((Verifier.Layout × ℕ) × WhirTrace)) × VerifierProgramState) :
    Option (Execution prog) :=
  if laneBits ≤ r.1.2.1.1.stackLog ∧
      2 ^ (r.1.2.1.1.stackLog - laneBits) ≤ (codesOf r.1.2.1.1.stackLog r.1.2.1.2 0).n then
    (descendTraceA (codesOf r.1.2.1.1.stackLog r.1.2.1.2)
      (wordsA r.1.2.1.1.stackLog r.1.2.1.2 g r.2.roots) r.1.2.2 0).bind fun T ↦
    if T.1 = laneBits then
      Extraction.candidateExecution prog input r.1.2.1.1 (stackA r.1.2.1.1.stackLog T.2)
    else none
  else none

theorem lanesOf_nil (i : ℕ) : lanesOf i [] = [] := by
  unfold lanesOf; split <;> rfl

theorem laneO_wordsA (μ R : ℕ) (g : Ram.Dict)
    (roots : List (Lanes4 × ℕ × ℕ)) (i j : ℕ) (v : Fin (codesOf μ R i).n) :
    laneO i (roots.map fun x ↦ (x.2.1, x.2.2, wordM g x.1 x.2.1 x.2.2)) (codesOf μ R i).n j v =
      (((wordsA μ R g roots).getD i #[]).getD v #[]).getD j 0 := by
  unfold laneO wordOf wordsA
  by_cases hi : i < roots.length
  · have h1 : (roots.mapIdx fun i x ↦ Array.ofFn fun v : Fin (codesOf μ R i).n ↦
        (lanesOf i (leafAt (leavesG g x.2.2 x.2.1 x.1) x.2.1 x.2.2 v)).toArray).getD i #[] =
        Array.ofFn fun v : Fin (codesOf μ R i).n ↦ (lanesOf i (leafAt (leavesG g
          roots[i].2.2 roots[i].2.1 roots[i].1) roots[i].2.1 roots[i].2.2 v)).toArray := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_mapIdx, List.getElem?_eq_getElem hi]
      rfl
    simp only at h1 ⊢
    rw [h1, Array.getD_ofFn _ v.isLt, List.getElem?_map, List.getElem?_eq_getElem hi]
    simp [wordM, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  · have h1 : (roots.mapIdx fun i x ↦ Array.ofFn fun v : Fin (codesOf μ R i).n ↦
        (lanesOf i (leafAt (leavesG g x.2.2 x.2.1 x.1) x.2.1 x.2.2 v)).toArray).getD i #[] =
        #[] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_mapIdx, List.getElem?_eq_none (by omega)]
      rfl
    simp only at h1 ⊢
    rw [h1, List.getElem?_map, List.getElem?_eq_none (by omega)]
    simp [lanesOf_nil, Array.getD_eq_getD_getElem?]

/-- **The finish over arrays is the finish over values**, with one-error decoding. -/
theorem finishA_eq (prog : LeanIsaProgram) (input : PublicInput)
    (g : Ram.Dict)
    (r : (Bool × ((Verifier.Layout × ℕ) × WhirTrace)) × VerifierProgramState) :
    finishA prog input g r = finishW newtonValsDecoder prog input (wordM g) r := by
  unfold finishA finishW
  by_cases hμ : laneBits ≤ r.1.2.1.1.stackLog
  · rw [dite_eq_left hμ]
    by_cases hn : 2 ^ (r.1.2.1.1.stackLog - laneBits) ≤ (codesOf r.1.2.1.1.stackLog r.1.2.1.2 0).n
    · rw [ite_eq_left ⟨hμ, hn⟩, dite_eq_left hn, descendTraceA_eq _ _
        (laneO_wordsA r.1.2.1.1.stackLog r.1.2.1.2 g r.2.roots), Option.bind_map]
      refine congrArg _ (funext fun T ↦ ?_)
      obtain ⟨k, V⟩ := T
      simp only [Function.comp, toAVS]
      by_cases hm : k = laneBits
      · subst hm
        rw [dite_eq_left rfl, stackA_eq hμ hn]
        exact ite_eq_left rfl
      · rw [dite_eq_right hm]
        exact ite_eq_right hm
    · rw [ite_eq_right fun h ↦ hn h.2, dite_eq_right hn]
  · rw [ite_eq_right fun h ↦ hμ h.1, dite_eq_right hμ]

/-- **The agreement-set extractor on the transcript's indices, over arrays.** -/
def extractA (prog : LeanIsaProgram) (input : PublicInput)
    (g : Ram.Dict) (π : Proof) :
    Option (Execution prog) :=
  let F := forward256 g
  (seedWithHash (graphHash g) F (bytecodeWords prog) (publicInputDigest input)).bind fun seed ↦
  (skelReplay F skSizes (startState π seed)).bind fun r₁ ↦
  (decSizes (bytecodeWords prog) r₁.1).bind fun a ↦
  (skelReplay F (skBody a.1 a.2) r₁.2).bind fun r₂ ↦
  (decBody a.1 a.2 r₂.1).bind fun tr ↦
  finishA prog input g ((true, (a, tr)), r₂.2)

theorem extractA_eq (prog : LeanIsaProgram) (input : PublicInput)
    (g : Ram.Dict) (π : Proof) :
    extractA prog input g π = extractM newtonValsDecoder prog input g π := by
  unfold extractA extractM
  simp only [finishA_eq]

end
end LeanVM.Extraction.AS

end

section

/-!
# The extractor, compiled form

`extractC`: `extractA` with the descent in its compiled form (`descendTraceC`) and the levels'
shapes as numbers (`lvC`). It is `extractA` (`extractC_eq`).
-/

namespace LeanVM.Extraction.AS

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Params
open LeanVM.Extraction.Fast Common
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)

@[expose] public section

/-- Every root's word, column by column, the levels' shapes as numbers. -/
def wordsC (μ R : ℕ) (g : Ram.Dict)
    (roots : List (Lanes4 × ℕ × ℕ)) : List AV :=
  roots.mapIdx fun i x ↦
    let lv := leavesG g x.2.2 x.2.1 x.1
    Array.ofFn fun v : Fin (2 ^ ((lvC μ R i).1 + (lvC μ R i).2.1)) ↦
      (lanesOf i (leafAt lv x.2.1 x.2.2 v)).toArray

theorem wordsC_eq (μ R : ℕ) (g : Ram.Dict)
    (roots : List (Lanes4 × ℕ × ℕ)) : wordsC μ R g roots = wordsA μ R g roots := by
  unfold wordsC wordsA
  refine List.mapIdx_eq_mapIdx_iff.mpr fun i _ ↦ ?_
  rw [lvC_eq]

/-- **The extractor's finish, compiled form.** -/
def finishC (prog : LeanIsaProgram) (input : PublicInput)
    (g : Ram.Dict)
    (r : (Bool × ((Verifier.Layout × ℕ) × WhirTrace)) × VerifierProgramState) :
    Option (Execution prog) :=
  if laneBits ≤ r.1.2.1.1.stackLog ∧ 2 ^ (r.1.2.1.1.stackLog - laneBits) ≤
      2 ^ ((lvC r.1.2.1.1.stackLog r.1.2.1.2 0).1 + (lvC r.1.2.1.1.stackLog r.1.2.1.2 0).2.1) then
    (descendTraceC r.1.2.1.1.stackLog r.1.2.1.2
      (wordsC r.1.2.1.1.stackLog r.1.2.1.2 g r.2.roots) r.1.2.2 0).bind fun T ↦
    if T.1 = laneBits then
      Extraction.candidateExecution prog input r.1.2.1.1 (stackA r.1.2.1.1.stackLog T.2)
    else none
  else none

theorem finishC_eq (prog : LeanIsaProgram) (input : PublicInput)
    (g : Ram.Dict)
    (r : (Bool × ((Verifier.Layout × ℕ) × WhirTrace)) × VerifierProgramState) :
    finishC prog input g r = finishA prog input g r := by
  unfold finishC finishA
  rw [descendTraceC_eq, wordsC_eq, lvC_eq]

/-- **The agreement-set extractor, compiled form.** -/
def extractC (prog : LeanIsaProgram) (input : PublicInput)
    (g : Ram.Dict) (π : Proof) :
    Option (Execution prog) :=
  let F := forward256 g
  (seedWithHash (graphHash g) F (bytecodeWords prog) (publicInputDigest input)).bind fun seed ↦
  (skelReplay F skSizes (startState π seed)).bind fun r₁ ↦
  (decSizes (bytecodeWords prog) r₁.1).bind fun a ↦
  (skelReplay F (skBody a.1 a.2) r₁.2).bind fun r₂ ↦
  (decBody a.1 a.2 r₂.1).bind fun tr ↦
  finishC prog input g ((true, (a, tr)), r₂.2)

theorem extractC_eq (prog : LeanIsaProgram) (input : PublicInput)
    (g : Ram.Dict) (π : Proof) :
    extractC prog input g π = extractA prog input g π := by
  unfold extractC extractA
  simp only [finishC_eq]

/-- **The agreement-set extractor, compiled form**: the replay records each event's values
only (`skelReplayP`), the decoders read them (`decSizesP`, `decBodyP`). -/
def extractP (prog : LeanIsaProgram) (input : PublicInput)
    (g : Ram.Dict) (π : Proof) :
    Option (Execution prog) :=
  let F := forward256 g
  (seedWithHash (graphHash g) F (bytecodeWords prog) (publicInputDigest input)).bind fun seed ↦
  (skelReplayP F skSizes (startState π seed)).bind fun r₁ ↦
  (decSizesP (bytecodeWords prog) r₁.1).bind fun a ↦
  (skelReplayP F (skBody a.1 a.2) r₁.2).bind fun r₂ ↦
  (decBodyP a.1 a.2 r₂.1).bind fun tr ↦
  finishC prog input g ((true, (a, tr)), r₂.2)

theorem extractP_eq (prog : LeanIsaProgram) (input : PublicInput)
    (g : Ram.Dict) (π : Proof) :
    extractP prog input g π = extractC prog input g π := by
  unfold extractP extractC
  simp only [skelReplayP_eq, Option.bind_map, Function.comp_def, ← decSizes_eq, ← decBody_eq]

end
end LeanVM.Extraction.AS

end

section

/-!
# The extractor on the lite layout

`extractL` is `extractP` on the lite layout (`Fast.LayoutLite`): its sizes' and body's decoders
and its skeleton are the lite layout's (`AS/LiteLayout.lean`), its words are read through the
store's preimages (`wordsGo`), its candidate run is the indexed runner (`Fast.candidateRunner`);
it is `extractP` (`extractL_eq`).
-/

namespace LeanVM.Extraction.AS

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Params
open LeanVM.Extraction.Fast Common
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)

@[expose] public section

attribute [local instance] lexOrd

/-- Column `v`'s lanes of commitment `i`, from its leaves. -/
def laneRow (i : ℕ) (lv : Array (List K)) (h w v : ℕ) : Array E :=
  (lanesOf i (leafAt lv h w v)).toArray

/-- The `n` columns' lanes of commitment `i`, from its leaves. -/
def laneRows (n i : ℕ) (lv : Array (List K)) (h w : ℕ) : AV :=
  Array.ofFn fun v : Fin n ↦ laneRow i lv h w v

/-- A root's leaves, through the store's preimages. -/
def leavesAt (g : Ram.Dict) (x : Lanes4 × ℕ × ℕ) : Array (List K) :=
  leavesG g x.2.2 x.2.1 x.1

/-- Root `i`'s word, column by column. -/
def wordArrOf (μ R : ℕ) (g : Ram.Dict) (i : ℕ) (x : Lanes4 × ℕ × ℕ) : AV :=
  laneRows (2 ^ ((lvC μ R i).1 + (lvC μ R i).2.1)) i (leavesAt g x) x.2.1 x.2.2

/-- Every root's word from root `i` on. -/
def wordsGo (μ R : ℕ) (g : Ram.Dict) :
    ℕ → List (Lanes4 × ℕ × ℕ) → List AV
  | _, [] => []
  | i, x :: xs => wordArrOf μ R g i x :: wordsGo μ R g (i + 1) xs

theorem wordsGo_eq (μ R : ℕ) (g : Ram.Dict) :
    ∀ (roots : List (Lanes4 × ℕ × ℕ)) (i : ℕ),
      wordsGo μ R g i roots = roots.mapIdx fun j x ↦ wordArrOf μ R g (j + i) x
  | [], _ => rfl
  | x :: xs, i => by
    rw [wordsGo, List.mapIdx_cons, wordsGo_eq μ R g xs (i + 1), Nat.zero_add]
    congr 1
    refine List.mapIdx_eq_mapIdx_iff.mpr fun j _ ↦ ?_
    rw [Nat.add_right_comm, Nat.add_assoc]

/-- The words root by root are the words of `extractC`. -/
theorem wordsGo_zero (μ R : ℕ) (g : Ram.Dict) (roots : List (Lanes4 × ℕ × ℕ)) :
    wordsGo μ R g 0 roots = wordsC μ R g roots := by
  rw [wordsGo_eq]
  rfl

/-- **The extractor's finish on the lite layout**, its candidate run the indexed runner. -/
def finishL (prog : LeanIsaProgram) (input : PublicInput)
    (g : Ram.Dict)
    (r : (Bool × ((LayoutLite × ℕ) × WhirTrace)) × VerifierProgramState) :
    Option (Execution prog) :=
  if laneBits ≤ r.1.2.1.1.stackLog ∧ 2 ^ (r.1.2.1.1.stackLog - laneBits) ≤
      2 ^ ((lvC r.1.2.1.1.stackLog r.1.2.1.2 0).1 + (lvC r.1.2.1.1.stackLog r.1.2.1.2 0).2.1) then
    (descendTraceC r.1.2.1.1.stackLog r.1.2.1.2
      (wordsGo r.1.2.1.1.stackLog r.1.2.1.2 g 0 r.2.roots)
      r.1.2.2 0).bind fun T ↦
    if T.1 = laneBits then
      candidateRunner prog input r.1.2.1.1 (stackA r.1.2.1.1.stackLog T.2)
    else none
  else none

theorem finishL_eq (prog : LeanIsaProgram) (input : PublicInput)
    (g : Ram.Dict) (L : Layout) (ρ : ℕ) (tr : WhirTrace)
    (s : VerifierProgramState) :
    finishL prog input g ((true, ((layoutLite L, ρ), tr)), s) =
      finishC prog input g ((true, ((L, ρ), tr)), s) := by
  unfold finishL finishC
  dsimp only
  rw [candidateRunner_eq, candidateExecutionFast_eq, wordsGo_zero]
  rfl

/-- **The agreement-set extractor on the lite layout.** -/
def extractL (prog : LeanIsaProgram) (input : PublicInput)
    (g : Ram.Dict) (π : Proof) :
    Option (Execution prog) :=
  let F := forward256 g
  (seedWithHash (graphHash g) F (bytecodeWords prog) (publicInputDigest input)).bind fun seed ↦
  (skelReplayP F skSizes (startState π seed)).bind fun r₁ ↦
  (decSizesL (bytecodeWords prog) r₁.1).bind fun a ↦
  (skelReplayP F (skBodyL a.1 a.2) r₁.2).bind fun r₂ ↦
  (decBodyL a.1 a.2 r₂.1).bind fun tr ↦
  finishL prog input g ((true, (a, tr)), r₂.2)

theorem extractL_eq (prog : LeanIsaProgram) (input : PublicInput)
    (g : Ram.Dict) (π : Proof) :
    extractL prog input g π = extractP prog input g π := by
  unfold extractL extractP
  dsimp only
  refine congrArg _ (funext fun seed ↦ congrArg _ (funext fun r₁ ↦ ?_))
  rw [decSizesL_eq]
  rcases ha : decSizesP (bytecodeWords prog) r₁.1 with _ | a
  · rfl
  · obtain ⟨lm, rows, hb⟩ := built_of_sizesOf (Option.bind_eq_some_iff.mp ha).choose_spec.2
    simp only [Option.map_some, Option.bind_some]
    rw [← skBody_built hb]
    refine congrArg _ (funext fun r₂ ↦ ?_)
    rw [← decBodyP_built hb]
    refine congrArg _ (funext fun tr ↦ ?_)
    exact finishL_eq _ _ _ _ _ _ _

/-- **The agreement-set extractor on the lite layout**, on the store of the adversary's
transcript's sponge graph. -/
def transcriptExtractorL : StraightLineExtractor :=
  fun prog input T π ↦ extractL prog input (transcriptGraph (permutationQueries T)) π

end
end LeanVM.Extraction.AS

end
