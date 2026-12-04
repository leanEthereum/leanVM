module

public import Guest.Cost.Lang.Flat.Read
public import Guest.Cost.Decoder.CompiledSigs

/-!
# The fast decoder compiled: the witness, the decoder, the entry

The witness (`decWitR`: the children, the raw signatures, the direct DA check), the decoder from
a dictionary leaving it (`decodeSitesD`: `decodeSites` with the replay's dictionary returned,
`decodeSitesD_snd`), and the entry (`decoderFlatD`): the flat input read (`readDecoderInput`), the
decoder run from the dictionary it is given with the fallback logarithm in its tables built once
(`discreteLogWith discreteLogTables`, which is `discreteLog`), its decoding flattened
(`flatDecoding`). The program's function `0` calls the entry with the empty dictionary's token;
from the empty dictionary, on the input of a valid execution of the guest, the entry's output is
the decoding's encoding (**`decoderFlatD_encode`**).
-/

namespace LeanVM.Ram.Decoder

open Cost.Ram

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.DecodeR LeanVM.Guest.Located
  Common.Parameters
open LeanVM.Extraction.Fast LeanVM.Ram.Lang.Flat

@[expose] public section

-- The recursions compiled on demand here, by the parameter they decrease: the compiler would
-- otherwise try the earlier parameters' measures first, compiling the body and its callees for each.
ram_measure LeanVM.Guest.Fast.squaresFrom := fun _ n ↦ n
ram_measure LeanVM.Guest.Fast.powsFrom := fun _ n ↦ n

ram_compile decKidRC := @decKidR

ram_compile kidsRC := @kidsR

ram_compile rawXmssRC := @rawXmssR

ram_compile rawSphincsRC := @rawSphincsR

ram_compile daOptRC := @daOptR

ram_compile decWitRC := @decWitR

/-- **The fast decoder from the dictionary `d`** (`decodeSites`), the dictionary it leaves; the
sites' cells built once. -/
def decodeSitesD (d : Dict) (dl₀ : K → Option ℕ) (prog : LeanIsaProgram) {κ : ℕ}
    (L : MemoryImage κ) (S : ℕ) : Dict × Node.Decoding :=
  let d := replayR dl₀ prog L Fast.genPows S (tablesR d κ prog) Registers.initial
  let T := cellTabs
  (d, ⟨decIvR T d L, decStmtR T d L dl₀, decWitR T Fast.whirTabs d L dl₀⟩)

theorem decodeSitesD_snd (d : Dict) (dl₀ : K → Option ℕ) (prog : LeanIsaProgram) {κ : ℕ}
    (L : MemoryImage κ) (S : ℕ) : (decodeSitesD d dl₀ prog L S).2 = decodeSites d dl₀ prog L S :=
  rfl

ram_compile decodeSitesDC := @decodeSitesD

/-- **The flat decoder from the dictionary `d`**: the input read, the decoder run from `d`, its
decoding flattened, or nothing; the dictionary it leaves. -/
def decoderFlatD (d : Dict) (a : Array ℕ) : Dict × List ℕ :=
  match readDecoderInput a with
  | some ⟨prog, t⟩ =>
    match decodeSitesD d (discreteLogWith discreteLogTables) prog t.memory t.stepCount with
    | (d, D) => (d, flatDecoding D)
  | none => (d, [])

ram_compile decoderFlatDC := decoderFlatD

/-- **The entry's output from the empty dictionary on a valid execution's input**: the
decoding's encoding. -/
theorem decoderFlatD_encode {input : PublicInput} {t : Execution guestProgram}
    (hv : ValidExecution guestProgram input t) (hl : WithinLimits t) :
    (decoderFlatD Dict.empty (CostMachine.encodeGuestWitnessDecoderInput guestProgram t).toArray).2 =
      Cost.Machine.encode (End.decode t.memory) := by
  have h := decodeSites_eq (fresh_empty tagLanes) (fresh_empty tagEntries)
    Fast.discreteLog_discreteLogSpec hv hl
  rw [decoderFlatD, readDecoderInput_encode]
  dsimp only
  rw [← flatDecoding_eq, ← h, ← decodeSitesD_snd]
  rfl

end

end LeanVM.Ram.Decoder
