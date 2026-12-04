module

public import Zkvm.Cost.Extractor.CompiledRunner
public import Zkvm.Cost.Lang.Flat.Read
public import Zkvm.Cost.Lang.Flat.Encode
public import Zkvm.EndToEnd.KnowledgeSoundness
public import Zkvm.Verifier.Load
public import Zkvm.FiatShamir.WithHash
public import Zkvm.EndToEnd.Errors
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic

/-!
# The fast extractor compiled: the finish, the extractor, the entry

The finish (`finishF`), the extractor from a dictionary (`extractFD`), and the entry
(`extractorFlatD`): the flat input read (`Zkvm/Cost/Lang/Flat/Read.lean`'s `readExtractorInput`), the
extractor run from the dictionary it is given, the execution flattened (`flatExecution`). The
program's function `0` calls the entry with the empty dictionary's token; from the empty
dictionary, on an encoded input, the entry's output is the extraction's encoding
(**`extractorFlatD_encode`**).
-/

namespace LeanVM.Ram.Extractor

open Cost.Ram

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile Iop Snark
open LeanVM.Extraction.AgreementSet LeanVM.Extraction.AgreementSet.Direct LeanVM.Ram.Lang.Flat Common

@[expose] public section

ram_compile finishFC := finishF

ram_compile extractFDC := extractFD

ram_measure readKs := fun _ n _ ↦ n
ram_measure readU64s := fun _ n _ ↦ n
ram_measure readEs := fun _ n _ ↦ n
ram_measure readDigests := fun _ n _ ↦ n
ram_measure readInstrs := fun _ n _ ↦ n
ram_measure readQueries := fun _ n _ ↦ n
ram_measure readOpenings := fun _ n _ ↦ n
ram_measure readPhases := fun _ n _ ↦ n

ram_compile readExtractorInputC := readExtractorInput

ram_measure flatMemoryFrom := fun n _ i _ ↦ n - i

ram_compile flatExecutionC := @flatExecution

/-- **The flat extractor from the dictionary `d`**: the input read, the extractor run from `d`,
its execution flattened, or nothing; the dictionary it leaves. -/
def extractorFlatD (d : Dict) (a : Array ℕ) : Dict × List ℕ :=
  match readExtractorInput a with
  | some (prog, input, qs, π) =>
    match extractFD d prog input qs π with
    | (d, some t) => (d, flatExecution t)
    | (d, none) => (d, [])
  | none => (d, [])

ram_compile extractorFlatDC := extractorFlatD

/-- **The entry's output from the empty dictionary on an encoded input**: the extraction's
encoding, nothing where it fails. -/
theorem extractorFlatD_encode (prog : LeanIsaProgram) (input : PublicInput) (T : OracleQueryLog)
    (π : Proof) :
    (extractorFlatD Dict.empty
        (CostMachine.encodeLeanVmKnowledgeExtractorInput prog input T π).toArray).2 =
      match transcriptExtractor (prog, input) T π with
      | some t => Cost.Machine.encode t
      | none => [] := by
  have h := extractF_eq prog input (permutationQueries T) π
  unfold extractF at h
  change _ = match extractL (prog, input).1 (prog, input).2 (permutationQueries T) π with
    | some t => Cost.Machine.encode t
    | none => []
  rw [extractorFlatD, readExtractorInput_encode, ← h]
  dsimp only
  rcases extractFD Dict.empty prog input (permutationQueries T) π with ⟨d, _ | t⟩
  · rfl
  · exact flatExecution_eq t

end

end LeanVM.Ram.Extractor
