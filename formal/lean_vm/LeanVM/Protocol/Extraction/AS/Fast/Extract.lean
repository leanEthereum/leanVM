module

public import LeanVM.Protocol.Extraction.AS.Fast.Sponge
public import LeanVM.Protocol.Extraction.AS.Fast.Words
public import LeanVM.Protocol.Extraction.AS.Fast.Runner
public import LeanVM.Protocol.Whir.Fast.Erasure

open EthLib.Cryptography.Hash.Keccak (State keccakF Lanes4 transcriptGraphOn256)

/-!
# The extractor, fast form

`extractL` (`AS/Lite.lean`, what `transcriptExtractor` runs) with every table in one dictionary,
threaded through: the store of the transcript's sponge graph (EthLib's `transcriptGraphOn256`,
tables `0` to `9`), the seed and the skeleton's replay reading its first forward answers
(`seedD`, `skelReplayD`), the words read from its preimages (`wordsGoD`), the descent with erasure
decoding (`descTraceF (erasureDecWith ht dc)`, its tables `ht`, `dc` built once), and the
candidate run on the address tables `tagMem`, `tagCode` (`candidateD`). The sizes' and the body's
decoders are `extractL`'s.

**`extractF_eq`**: `extractF = extractL` on the store from the empty dictionary, unconditionally.
The descent's equality needs an admissible shape (`descTraceF_eq`), which the sizes' check gives
wherever the descent runs (`Direct.admissible_of_decSizesL`, `AS/LiteLayout.lean`); the address tables
start empty, since the store's replay keeps them (`keepsTags_transcriptGraphOn256`).

`extractFD` runs it from a given dictionary and returns the one it leaves (what the RAM's entry
compiles, `Ram/Extractor/CompiledEntry.lean`); `extractF` is it from `Dict.empty`.
-/

namespace LeanVM.Extraction.AS.Direct

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Fast
open LeanVM.Extraction LeanVM.Extraction.Fast LeanVM.Extraction.AS LeanVM.Ram Common
open LeanVM.Protocol.EndToEnd (laneBits)
open LeanVM.Prover (hatTable)
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)

@[expose] public section

/-- **The finish, fast form** (`finishL`): the words, the descent, the run. -/
def finishF (prog : LeanIsaProgram) (input : PublicInput) (ht : Array (Array K))
    (dc : Array K) (kc : KConsts) (d : Dict) (lay : LayoutLite) (ρ : ℕ) (tr : WhirTrace)
    (roots : List (Lanes4 × ℕ × ℕ)) : Dict × Option (Execution prog) :=
  if laneBits ≤ lay.stackLog ∧ 2 ^ (lay.stackLog - laneBits) ≤
      2 ^ ((lvC lay.stackLog ρ 0).1 + (lvC lay.stackLog ρ 0).2.1) then
    match descTraceF (erasureDecWith ht dc) ht lay.stackLog ρ (wordsGoD d lay.stackLog ρ 0 roots)
        tr 0 with
    | some T =>
      if T.1 = laneBits then candidateD d kc prog input lay (stackA lay.stackLog T.2) else (d, none)
    | none => (d, none)
  else (d, none)

/-- **The agreement-set extractor, fast form**, its tables in `d`: the dictionary it leaves, the
execution. -/
def extractFD (d : Dict) (prog : LeanIsaProgram) (input : PublicInput)
    (qs : PermutationTranscript) (π : Proof) :
    Dict × Option (Execution prog) :=
  let ht := hatTable
  let dc := derivConsts
  let kc := KConsts.std
  let d := transcriptGraphOn256 d qs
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
          | some tr => finishF prog input ht dc kc d a.1 a.2 tr r₂.2.roots

/-- **The agreement-set extractor, fast form**, from the empty dictionary. -/
def extractF (prog : LeanIsaProgram) (input : PublicInput)
    (qs : PermutationTranscript) (π : Proof) :
    Option (Execution prog) :=
  (extractFD Dict.empty prog input qs π).2

theorem finishF_eq (prog : LeanIsaProgram) (input : PublicInput) {d : Dict}
    (hm : Fresh d tagMem) (hc : Fresh d tagCode) (lay : LayoutLite) (ρ : ℕ) (tr : WhirTrace)
    (s : VerifierProgramState) (hadm : Whir.Admissible lay.stackLog ρ) :
    (finishF prog input hatTable derivConsts KConsts.std d lay ρ tr s.roots).2 =
      finishL prog input d ((true, ((lay, ρ), tr)), s) := by
  unfold finishF finishL
  dsimp only
  split_ifs
  · rw [wordsGoD_eq,
      descTraceF_eq (decSpec_erasureDecWith rfl rfl) (LeanVM.Protocol.Whir.Params.lvC_lt64 hadm)]
    cases descendTraceC lay.stackLog ρ _ tr 0 with
    | none => rfl
    | some T =>
      simp only [Option.bind_some]
      split_ifs
      · exact candidateD_eq hm hc _ _ _ _
      · rfl
  · rfl

/-- **The fast extractor is `extractL` on the transcript's store**, hence `transcriptExtractor`'s. -/
theorem extractF_eq (prog : LeanIsaProgram) (input : PublicInput)
    (qs : PermutationTranscript) (π : Proof) :
    extractF prog input qs π = extractL prog input (transcriptGraph qs) π := by
  have hk := SpongeStore.keepsTags_transcriptGraphOn256 Dict.empty qs
  have hm : Fresh (transcriptGraph qs) tagMem := hk.fresh (by decide) (by decide) (fresh_empty _)
  have hc : Fresh (transcriptGraph qs) tagCode := hk.fresh (by decide) (by decide) (fresh_empty _)
  unfold extractF extractFD extractL
  simp only [← seedD_eq, ← skelReplayD_eq, bytecodeWordsF_eq]
  simp only [transcriptGraph] at hm hc ⊢
  cases seedD (transcriptGraphOn256 Dict.empty qs) (bytecodeWords prog) (publicInputDigest input) with
  | none => rfl
  | some seed =>
    simp only [Option.bind_some]
    cases skelReplayD (transcriptGraphOn256 Dict.empty qs) skSizes (startState π seed) with
    | none => rfl
    | some r₁ =>
      simp only [Option.bind_some]
      cases ha : decSizesL (bytecodeWords prog) r₁.1 with
      | none => rfl
      | some a =>
        simp only [Option.bind_some]
        cases skelReplayD (transcriptGraphOn256 Dict.empty qs) (skBodyL a.1 a.2) r₁.2 with
        | none => rfl
        | some r₂ =>
          simp only [Option.bind_some]
          cases decBodyL a.1 a.2 r₂.1 with
          | none => rfl
          | some tr =>
            exact finishF_eq prog input hm hc a.1 a.2 tr r₂.2 (admissible_of_decSizesL ha)

end

end LeanVM.Extraction.AS.Direct
