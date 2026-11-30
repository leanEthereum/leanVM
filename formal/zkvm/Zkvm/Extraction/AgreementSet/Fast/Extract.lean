module

public import Zkvm.Extraction.AgreementSet.Fast.Sponge
public import Zkvm.Extraction.AgreementSet.Fast.Words
public import Zkvm.Extraction.AgreementSet.Fast.Runner
public import Pcs.Whir.Fast.Erasure
public import Zkvm.Verifier.Load
public import Zkvm.FiatShamir.WithHash
public import Zkvm.EndToEnd.Errors
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic

/-!
# The extractor, fast form

`extractL` (`AgreementSet/Lite.lean`, what `transcriptExtractor` runs) with every table in one dictionary,
threaded through: the first forward answers (`fwdIndexD`, table `tagFwd`), the seed and the
skeleton's replay reading them (`seedD`, `skelReplayD`), the transcript's preimage index
(`transcriptIndexD`, tables `indexTags`), the words read from it (`wordsGoD`), the descent with
erasure decoding (`descTraceF (erasureDecWith ht dc)`, its tables `ht`, `dc` built once), and the
candidate run on the address tables `tagMem`, `tagCode` (`candidateD`). The sizes' and the body's
decoders are `extractL`'s.

**`extractF_eq`**: `extractF = extractL`, unconditionally. The descent's equality needs an
admissible shape (`descTraceF_eq`), which the sizes' check gives wherever the descent runs
(`admissible_of_decSizesL`); every table starts empty (`Dict.empty`, then `Keeps`).

`extractFD` runs it from a given dictionary and returns the one it leaves (what the RAM's entry
compiles, `Zkvm/Cost/Extractor/CompiledEntry.lean`); `extractF` is it from `Dict.empty`.
-/

namespace LeanVM.Extraction.AgreementSet.Direct

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Fast
open LeanVM.Extraction LeanVM.Extraction.Fast LeanVM.Extraction.AgreementSet LeanVM.Ram Common
open LeanVM.Protocol.EndToEnd (laneBits)
open LeanVM.Prover (hatTable)
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)

@[expose] public section

/-- **The finish, fast form** (`finishL`): the transcript's index, the words, the descent, the
run. -/
def finishF (prog : LeanIsaProgram) (input : PublicInput)
    (qs : List (PermutationQuery KeccakState × KeccakState)) (ht : Array (Array K))
    (dc : Array K) (kc : KConsts) (d : Dict) (lay : LayoutLite) (ρ : ℕ) (tr : WhirTrace)
    (roots : List (Digest256 × ℕ × ℕ)) : Dict × Option (Execution prog) :=
  if laneBits ≤ lay.stackLog ∧ 2 ^ (lay.stackLog - laneBits) ≤
      2 ^ ((lvC lay.stackLog ρ 0).1 + (lvC lay.stackLog ρ 0).2.1) then
    let d := transcriptIndexD qs (capOf roots) d
    match descTraceF (erasureDecWith ht dc) ht lay.stackLog ρ (wordsGoD d lay.stackLog ρ 0 roots)
        tr 0 with
    | some T =>
      if T.1 = laneBits then candidateD d kc prog input lay (stackA lay.stackLog T.2) else (d, none)
    | none => (d, none)
  else (d, none)

/-- **The agreement-set extractor, fast form**, its tables in `d`: the dictionary it leaves, the
execution. -/
def extractFD (d : Dict) (prog : LeanIsaProgram) (input : PublicInput)
    (qs : List (PermutationQuery KeccakState × KeccakState)) (π : Proof) :
    Dict × Option (Execution prog) :=
  let ht := hatTable
  let dc := derivConsts
  let kc := KConsts.std
  let d := fwdIndexD qs d
  let bc := bytecodeWordsF prog
  match seedD d bc (publicInputDigest input) with
  | none => (d, none)
  | some seed =>
    match skelReplayD d skSizes (startState π seed) with
    | none => (d, none)
    | some r₁ =>
      match decSizesL bc r₁.1 with
      | none => (d, none)
      | some a =>
        match skelReplayD d (skBodyL a.1 a.2) r₁.2 with
        | none => (d, none)
        | some r₂ =>
          match decBodyL a.1 a.2 r₂.1 with
          | none => (d, none)
          | some tr => finishF prog input qs ht dc kc d a.1 a.2 tr r₂.2.roots

/-- **The agreement-set extractor, fast form**, from the empty dictionary. -/
def extractF (prog : LeanIsaProgram) (input : PublicInput)
    (qs : List (PermutationQuery KeccakState × KeccakState)) (π : Proof) :
    Option (Execution prog) :=
  (extractFD Dict.empty prog input qs π).2

/-- The sizes' check admits only admissible shapes. -/
theorem admissible_of_decSizesL {bc : List K} {h : List EvP} {a : LayoutLite × ℕ}
    (ha : decSizesL bc h = some a) : Whir.Admissible a.1.stackLog a.2 := by
  unfold decSizesL at ha
  obtain ⟨ann, -, ha⟩ := Option.bind_eq_some_iff.mp ha
  unfold sizesOfL at ha
  dsimp only at ha
  split_ifs at ha with h1 h2
  obtain ⟨lay, -, ha⟩ := Option.bind_eq_some_iff.mp ha
  split_ifs at ha with h3
  cases ha
  exact ⟨h3.1, h3.2, h2.1, h2.2⟩

theorem finishF_eq (prog : LeanIsaProgram) (input : PublicInput)
    (qs : List (PermutationQuery KeccakState × KeccakState)) {d : Dict}
    (hfr : ∀ t < 256, t ≠ tagFwd → Fresh d t) (lay : LayoutLite) (ρ : ℕ) (tr : WhirTrace)
    (s : VerifierProgramState) (hadm : Whir.Admissible lay.stackLog ρ) :
    (finishF prog input qs hatTable derivConsts KConsts.std d lay ρ tr s.roots).2 =
      finishL prog input qs ((true, ((lay, ρ), tr)), s) := by
  have hk := keeps_transcriptIndexD qs (capOf s.roots) d
  have hfi : ∀ t ∈ indexTags, Fresh d t := fun t ht ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false, tagPre, tagIn, tagOut, tagCap, tagNode]
      at ht
    exact hfr t (by omega) (by simp only [tagFwd]; omega)
  unfold finishF finishL
  dsimp only
  split_ifs
  · rw [wordsGoD_transcriptIndexD qs hfi,
      descTraceF_eq (decSpec_erasureDecWith rfl rfl) (LeanVM.Protocol.Whir.Params.lvC_lt64 hadm)]
    cases descendTraceC lay.stackLog ρ _ tr 0 with
    | none => rfl
    | some T =>
      simp only [Option.bind_some]
      split_ifs
      · exact candidateD_eq (hk.fresh (by decide) (by decide) (hfr tagMem (by decide) (by decide)))
          (hk.fresh (by decide) (by decide) (hfr tagCode (by decide) (by decide))) _ _ _ _
      · rfl
  · rfl

/-- **The fast extractor is `extractL`**, hence `transcriptExtractor`'s. -/
theorem extractF_eq (prog : LeanIsaProgram) (input : PublicInput)
    (qs : List (PermutationQuery KeccakState × KeccakState)) (π : Proof) :
    extractF prog input qs π = extractL prog input qs π := by
  have hF : fwdD (fwdIndexD qs Dict.empty) = fwdF (fwdIndex qs) :=
    fwdD_fwdIndexD qs fun _ ↦ rfl
  have hfr : ∀ t < 256, t ≠ tagFwd → Fresh (fwdIndexD qs Dict.empty) t := fun t ht hn ↦
    (keeps_fwdIndexD qs Dict.empty).fresh ht (by simpa using hn) fun _ ↦ rfl
  unfold extractF extractFD extractL
  simp only [← hF, ← seedD_eq, ← skelReplayD_eq, bytecodeWordsF_eq]
  cases seedD (fwdIndexD qs Dict.empty) (bytecodeWords prog) (publicInputDigest input) with
  | none => rfl
  | some seed =>
    simp only [Option.bind_some]
    cases skelReplayD (fwdIndexD qs Dict.empty) skSizes (startState π seed) with
    | none => rfl
    | some r₁ =>
      simp only [Option.bind_some]
      cases ha : decSizesL (bytecodeWords prog) r₁.1 with
      | none => rfl
      | some a =>
        simp only [Option.bind_some]
        cases skelReplayD (fwdIndexD qs Dict.empty) (skBodyL a.1 a.2) r₁.2 with
        | none => rfl
        | some r₂ =>
          simp only [Option.bind_some]
          cases decBodyL a.1 a.2 r₂.1 with
          | none => rfl
          | some tr =>
            exact finishF_eq prog input qs hfr a.1 a.2 tr r₂.2 (admissible_of_decSizesL ha)

end

end LeanVM.Extraction.AgreementSet.Direct
