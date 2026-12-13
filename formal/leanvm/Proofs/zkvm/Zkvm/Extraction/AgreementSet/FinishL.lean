module

public import Zkvm.Extraction.AgreementSet.Lite
public import Zkvm.Extraction.AgreementSet.Lift
public import Zkvm.EndToEnd.Sound.AgreementExtractor
public import Pcs.Whir.Sound.StackA
public import Pcs.Whir.Sound.StackA
public import Zkvm.Extraction.Fast.RunVec
import Snark.Sponge.KeccakHash

/-!
# The finish with lifted rounds

The extractor's finish when only the trace's first `kn` rounds are known: the roots' words, the
descent `descendTraceL` and level 0's stack's run (`finishD`, over a near-tuple decoder), and its
forms as the full extractor's finish has them, each the one before:

* over values (`finishWL`, `finishWL_eq`), level 0's stack from its values (`stackV`);
* over arrays with one-error decoding, the words through the transcript's index (`finishAL`,
  `finishAL_eq`);
* compiled, the shapes as numbers (`finishCL`, `finishCL_eq`);
* on the lite layout with the indexed runner (`finishLL`, `finishLL_eq`).
-/

namespace LeanVM.Extraction.AgreementSet

open Common.Parameters
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier Common.KeccakHash Snark.KeccakHash Pcs.Whir.Sound
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Params
open LeanVM.Extraction.Fast Common Pcs.Whir.Params Iop
open _root_.Pcs (laneBits)

@[expose] public section

/-- **The finish with the trace's first `kn` rounds known**, over the near-tuple decoder `D`: the
roots' words by `word root height width`, the descent, level 0's stack's run. -/
noncomputable def finishD (D : NearDecoder) (prog : LeanIsaProgram) (input : PublicInput)
    (word : Digest256 → ℕ → ℕ → ℕ → List K) (kn : ℕ) (L : Verifier.Layout) (ρ : ℕ)
    (tr : WhirTrace) (roots : List (Digest256 × ℕ × ℕ × ℕ)) : Option (Execution prog) :=
  if hμ : laneBits ≤ L.stackLog then
    if 2 ^ (L.stackLog - laneBits) ≤ (codesOf L.stackLog ρ 0).n then
      (descendTraceL D (codesOf L.stackLog ρ)
        (roots.map fun x ↦ (x.2.1, x.2.2.1, word x.1 x.2.1 x.2.2.1)) kn tr 0).bind fun T ↦
      if hm : T.1 = laneBits then
        Extraction.candidateExecution prog input L (tupleStack hμ (hm ▸ T.2)).values
      else none
    else none
  else none

variable {D : NearDecoder} (W : ValsDecoder D)

/-- **The finish with the first `kn` rounds known, over values.** -/
def finishWL (prog : LeanIsaProgram) (input : PublicInput)
    (word : Digest256 → ℕ → ℕ → ℕ → List K) (kn : ℕ) (L : Verifier.Layout) (ρ : ℕ)
    (tr : WhirTrace) (roots : List (Digest256 × ℕ × ℕ × ℕ)) : Option (Execution prog) :=
  if hμ : laneBits ≤ L.stackLog then
    if hn : 2 ^ (L.stackLog - laneBits) ≤ (codesOf L.stackLog ρ 0).n then
      (descendTraceLV W (codesOf L.stackLog ρ)
        (roots.map fun x ↦ (x.2.1, x.2.2.1, word x.1 x.2.1 x.2.2.1)) kn tr 0).bind fun T ↦
      if hm : T.1 = laneBits then
        Extraction.candidateExecution prog input L (stackV hμ hn (hm ▸ T.2)).values
      else none
    else none
  else none

/-- **The finish over values is the finish over the decoder.** -/
theorem finishWL_eq (prog : LeanIsaProgram) (input : PublicInput)
    (word : Digest256 → ℕ → ℕ → ℕ → List K) (kn : ℕ) (L : Verifier.Layout) (ρ : ℕ)
    (tr : WhirTrace) (roots : List (Digest256 × ℕ × ℕ × ℕ)) :
    finishWL W prog input word kn L ρ tr roots = finishD D prog input word kn L ρ tr roots := by
  unfold finishWL finishD
  by_cases hμ : laneBits ≤ L.stackLog
  · rw [dite_eq_left hμ, dite_eq_left hμ]
    by_cases hn : 2 ^ (L.stackLog - laneBits) ≤ (codesOf L.stackLog ρ 0).n
    · rw [dite_eq_left hn, ite_eq_left hn, descendTraceLV_eq W, Option.bind_map]
      refine congrArg _ (funext fun T ↦ ?_)
      obtain ⟨k, T⟩ := T
      simp only [Function.comp, valsS]
      by_cases hm : k = laneBits
      · subst hm
        refine (dite_eq_left (c := laneBits = laneBits) rfl).trans ?_
        refine Eq.trans ?_ (dite_eq_left (c := laneBits = laneBits) rfl).symm
        exact congrArg (fun q : Column _ ↦ Extraction.candidateExecution prog input L q.values)
          (stackV_valsT hμ _ hn T)
      · simp only [hm, ↓reduceDIte]
    · simp only [hn, ↓reduceDIte, ↓reduceIte]
  · simp only [hμ, ↓reduceDIte]

/-- **The finish with the first `kn` rounds known, over arrays.** -/
def finishAL (prog : LeanIsaProgram) (input : PublicInput)
    (qs : List (PermutationQuery KeccakState × KeccakState)) (kn : ℕ) (L : Verifier.Layout)
    (ρ : ℕ) (tr : WhirTrace) (roots : List (Digest256 × ℕ × ℕ × ℕ)) : Option (Execution prog) :=
  if laneBits ≤ L.stackLog ∧ 2 ^ (L.stackLog - laneBits) ≤ (codesOf L.stackLog ρ 0).n then
    (descendTraceLA (codesOf L.stackLog ρ) (wordsA L.stackLog ρ qs roots) kn tr 0).bind fun T ↦
    if T.1 = laneBits then
      Extraction.candidateExecution prog input L (stackA L.stackLog T.2)
    else none
  else none

/-- **The finish over arrays is the finish over values**, with one-error decoding. -/
theorem finishAL_eq (prog : LeanIsaProgram) (input : PublicInput)
    (qs : List (PermutationQuery KeccakState × KeccakState)) (kn : ℕ) (L : Verifier.Layout)
    (ρ : ℕ) (tr : WhirTrace) (roots : List (Digest256 × ℕ × ℕ × ℕ)) :
    finishAL prog input qs kn L ρ tr roots =
      finishWL newtonValsDecoder prog input (wordM qs) kn L ρ tr roots := by
  unfold finishAL finishWL
  by_cases hμ : laneBits ≤ L.stackLog
  · rw [dite_eq_left hμ]
    by_cases hn : 2 ^ (L.stackLog - laneBits) ≤ (codesOf L.stackLog ρ 0).n
    · rw [ite_eq_left ⟨hμ, hn⟩, dite_eq_left hn, descendTraceLA_eq _ _
        (laneO_wordsA L.stackLog ρ qs roots), Option.bind_map]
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

/-- **The finish with the first `kn` rounds known, compiled form.** -/
def finishCL (prog : LeanIsaProgram) (input : PublicInput)
    (qs : List (PermutationQuery KeccakState × KeccakState)) (kn : ℕ) (L : Verifier.Layout)
    (ρ : ℕ) (tr : WhirTrace) (roots : List (Digest256 × ℕ × ℕ × ℕ)) : Option (Execution prog) :=
  if laneBits ≤ L.stackLog ∧
      2 ^ (L.stackLog - laneBits) ≤ 2 ^ ((lvC L.stackLog ρ 0).1 + (lvC L.stackLog ρ 0).2.1) then
    (descendTraceLC L.stackLog ρ (wordsC L.stackLog ρ qs roots) kn tr 0).bind fun T ↦
    if T.1 = laneBits then
      Extraction.candidateExecution prog input L (stackA L.stackLog T.2)
    else none
  else none

theorem finishCL_eq (prog : LeanIsaProgram) (input : PublicInput)
    (qs : List (PermutationQuery KeccakState × KeccakState)) (kn : ℕ) (L : Verifier.Layout)
    (ρ : ℕ) (tr : WhirTrace) (roots : List (Digest256 × ℕ × ℕ × ℕ)) :
    finishCL prog input qs kn L ρ tr roots = finishAL prog input qs kn L ρ tr roots := by
  unfold finishCL finishAL
  rw [descendTraceLC_eq, wordsC_eq, lvC_eq]

/-- **The finish with the first `kn` rounds known, on the lite layout**, its candidate run the
indexed runner. -/
def finishLL (prog : LeanIsaProgram) (input : PublicInput)
    (qs : List (PermutationQuery KeccakState × KeccakState)) (kn : ℕ) (lay : LayoutLite) (ρ : ℕ)
    (tr : WhirTrace) (roots : List (Digest256 × ℕ × ℕ × ℕ)) : Option (Execution prog) :=
  if laneBits ≤ lay.stackLog ∧
      2 ^ (lay.stackLog - laneBits) ≤ 2 ^ ((lvC lay.stackLog ρ 0).1 + (lvC lay.stackLog ρ 0).2.1) then
    (descendTraceLC lay.stackLog ρ
      (wordsGo lay.stackLog ρ (transcriptIndex qs (capOf roots)) 0 roots) kn tr 0).bind fun T ↦
    if T.1 = laneBits then candidateRunner prog input lay (stackA lay.stackLog T.2) else none
  else none

theorem finishLL_eq (prog : LeanIsaProgram) (input : PublicInput)
    (qs : List (PermutationQuery KeccakState × KeccakState)) (kn : ℕ) (L : Verifier.Layout)
    (ρ : ℕ) (tr : WhirTrace) (roots : List (Digest256 × ℕ × ℕ × ℕ)) :
    finishLL prog input qs kn (layoutLite L) ρ tr roots = finishCL prog input qs kn L ρ tr roots := by
  unfold finishLL finishCL
  rw [candidateRunner_eq, candidateExecutionFast_eq, wordsGo_zero]
  rfl

end

end LeanVM.Extraction.AgreementSet
