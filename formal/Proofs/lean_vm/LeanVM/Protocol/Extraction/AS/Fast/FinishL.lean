module

public import LeanVM.Protocol.Extraction.AS.Fast.Words
public import LeanVM.Protocol.Extraction.AS.Fast.Runner
public import LeanVM.Protocol.Whir.Fast.Erasure
public import LeanVM.Protocol.Extraction.AS.FinishL

/-!
# The finish with lifted rounds, fast form

The fast form of the finish with the trace's first `kn` rounds known (`finishLL`,
`AS/FinishL.lean`), every table in one dictionary holding the transcript's replay: its preimage
index (`preIndexD`, table `tagPre`), the words read from it (`wordsGoD`), the descent with
erasure decoding (`descTraceFL (erasureDecWith ht dc)`, its tables `ht`, `dc` built once), and the
candidate run on the address tables `tagMem`, `tagCode` (`candidateD`) (`finishFL`).
**`finishFL_eq`**: on a dictionary simulating the transcript's replay (`Sim`, `WF`) whose
preimage and address tables are empty, the fast finish is `finishLL`. The descent's equality needs an admissible shape (`descTraceFL_eq`), which the
sizes' check gives wherever the descent runs (`admissible_of_decSizesL`).
-/

namespace LeanVM.Extraction.AS.Direct

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Fast
open LeanVM.Extraction LeanVM.Extraction.Fast LeanVM.Extraction.AS LeanVM.Ram Common
open LeanVM.Protocol.EndToEnd (laneBits)
open LeanVM.Prover (hatTable)

@[expose] public section

/-- The sizes' check admits only admissible shapes. -/
theorem admissible_of_decSizesL {bc : List K} {h : List EvP} {a : LayoutLite × ℕ}
    (ha : decSizesL bc h = some a) : Whir.Admissible a.1.stackLog a.2 := by
  unfold decSizesL at ha
  obtain ⟨ann, -, ha⟩ := Option.bind_eq_some_iff.mp ha
  unfold sizesOfL sizesOfN at ha
  dsimp only at ha
  split_ifs at ha with h1 h2
  obtain ⟨lay, -, ha⟩ := Option.bind_eq_some_iff.mp ha
  split_ifs at ha with h3
  cases ha
  exact ⟨h3.1, h3.2, h2.1, h2.2⟩

/-- Every certificate of an admissible shape has at most `63` variables and rate bits. -/
theorem certsOf_small : ∀ μ < 31, ∀ R < 5, ∀ c ∈ Whir.Params.certsOf μ R, c.κ + c.R < 64 := by
  native_decide

/-- An admissible shape's levels have fewer than `64` variables and rate bits. -/
theorem lvC_lt64 {μ R : ℕ} (h : Whir.Admissible μ R) (i : ℕ) :
    (lvC μ R i).1 + (lvC μ R i).2.1 < 64 := by
  have hc : (Whir.Params.certOf μ R i).κ + (Whir.Params.certOf μ R i).R < 64 := by
    unfold Whir.Params.certOf
    rcases lt_or_ge i (Whir.Params.certsOf μ R).length with hi | hi
    · rw [List.getD_eq_getElem _ _ hi]
      exact certsOf_small μ (by have := h.2.1; unfold Whir.maxLogStack at this; omega) R
        (by have := h.2.2.2; omega) _ (List.getElem_mem hi)
    · rw [List.getD_eq_default _ _ hi]
      native_decide
  simp only [lvC, Whir.Params.codesOf, Whir.Params.mkCode]
  split_ifs <;> simp only <;> omega

/-- **The finish with the trace's first `kn` rounds known, fast form**, on a dictionary holding
the transcript's replay of `n` paths: its preimage index at the roots' longest lookup, the words,
the descent, the run. -/
def finishFL (prog : LeanIsaProgram) (input : PublicInput) (ht : Array (Array K))
    (dc : Array K) (kc : KConsts) (d : Dict) (n kn : ℕ) (lay : LayoutLite) (ρ : ℕ)
    (tr : WhirTrace) (roots : List (Digest256 × ℕ × ℕ × ℕ)) : Dict × Option (Execution prog) :=
  if laneBits ≤ lay.stackLog ∧ 2 ^ (lay.stackLog - laneBits) ≤
      2 ^ ((lvC lay.stackLog ρ 0).1 + (lvC lay.stackLog ρ 0).2.1) then
    let d := preIndexD (capOf roots) n d
    match descTraceFL (erasureDecWith ht dc) ht lay.stackLog ρ (wordsGoD d lay.stackLog ρ 0 roots)
        kn tr 0 with
    | some T =>
      if T.1 = laneBits then candidateD d kc prog input lay (stackA lay.stackLog T.2) else (d, none)
    | none => (d, none)
  else (d, none)

/-- **The words on a replayed dictionary's preimage index are `wordsGo`'s on `transcriptIndex`.** -/
theorem wordsGoD_preIndexD (qs : List (PermutationQuery KeccakState × KeccakState)) {d : Dict}
    {n : ℕ} (hS : ∀ B, Sim B (qs.foldl (ReplayFast.step B) ReplayFast.init) d n) (hW : WF d n)
    (hp : Fresh d tagPre) (μ R : ℕ) (roots : List (Digest256 × ℕ × ℕ × ℕ)) :
    wordsGoD (preIndexD (capOf roots) n d) μ R 0 roots =
      wordsGo μ R (transcriptIndex qs (capOf roots)) 0 roots :=
  wordsGoD_eq (fun x ↦ by
    rw [leavesD_eq, leavesAt, leavesIn]
    exact subtreeLeavesWith_congr (fun _ ↦ preimageInD_preIndexD qs _ (hS _) hW hp _ _)
      (fun _ ↦ preimageInD_preIndexD qs _ (hS _) hW hp _ _) _ _) μ R 0 roots

theorem finishFL_eq (prog : LeanIsaProgram) (input : PublicInput)
    (qs : List (PermutationQuery KeccakState × KeccakState)) {d : Dict} {n : ℕ}
    (hS : ∀ B, Sim B (qs.foldl (ReplayFast.step B) ReplayFast.init) d n) (hW : WF d n)
    (hp : Fresh d tagPre) (hm : Fresh d tagMem) (hc : Fresh d tagCode) (kn : ℕ) (lay : LayoutLite)
    (ρ : ℕ) (tr : WhirTrace) (roots : List (Digest256 × ℕ × ℕ × ℕ))
    (hadm : Whir.Admissible lay.stackLog ρ) :
    (finishFL prog input hatTable derivConsts KConsts.std d n kn lay ρ tr roots).2 =
      finishLL prog input qs kn lay ρ tr roots := by
  have hk := keeps_preIndexD (capOf roots) n d
  unfold finishFL finishLL
  dsimp only
  split_ifs
  · rw [wordsGoD_preIndexD qs hS hW hp,
      descTraceFL_eq (decSpec_erasureDecWith rfl rfl) (lvC_lt64 hadm)]
    cases descendTraceLC lay.stackLog ρ _ kn tr 0 with
    | none => rfl
    | some T =>
      simp only [Option.bind_some]
      split_ifs
      · exact candidateD_eq (hk.fresh (by native_decide) (by native_decide) hm)
          (hk.fresh (by native_decide) (by native_decide) hc) _ _ _ _
      · rfl
  · rfl

end

end LeanVM.Extraction.AS.Direct
