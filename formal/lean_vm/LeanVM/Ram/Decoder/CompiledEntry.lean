module

public import LeanVM.Ram.Decoder.CompiledWalk
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main
public import LeanVM.Ram.Decoder.CompiledSigs
public import LeanVM.Ram.Decoder.CompiledReplay
public import LeanVM.Ram.Decoder.CompiledLog
import LeanVM.Guest.Fast.DiscreteLog
import LeanVM.Ram.Compiler

/-!
# The fast decoder compiled: the witness, the decoder, the entry

The witness (`decWitR`: the children of their walks, the raw checks, the direct DA check), the
decoder from a dictionary leaving it (`decodeSitesD`: `decodeSites` with the replay's dictionary
returned and the children's walks from the bytecode's length, `kidOutsK`; `decodeSitesD_snd`), and
the entry (`decoderFlatD`): the flat input read (`readDecoderInput`), the
decoder run from the dictionary it is given with the fallback logarithm in its tables built once
(`discreteLogWith discreteLogTables`, which is `discreteLog`) and the deployed positions
(`End.decoderPcs`), its decoding flattened
(`flatDecoding`). The program's function `0` calls the entry with the empty dictionary's token;
from the empty dictionary, on the input of a valid execution of the guest, the entry's output is
the decoding's encoding (**`decoderFlatD_encode`**).
-/

namespace LeanVM.Ram.Decoder

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.DecodeR LeanVM.Guest.Located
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

/-- **The raw leanXMSS checks split in one pass** (`splitXmss_one`): each check's claim and its
cells built once. -/
def splitXmssOne : List (List E × LeanXmss.SignatureFields) →
    List (Node.LeanXmssClaim × LeanXmss.Signature) × List (List E)
  | [] => ([], [])
  | r :: rs =>
    let c := Node.LeanXmssClaim.ofCells r.1
    let s := splitXmssOne rs
    if c.cells = r.1 then ((c, r.2.toSignature) :: s.1, s.2) else (s.1, r.1 :: s.2)

/-- The raw leanSPHINCS checks split in one pass (`splitSphincs_one`). -/
def splitSphincsOne : List (List E × Sphincs.Signature) →
    List (Node.LeanSphincsClaim × Sphincs.Signature) × List (List E)
  | [] => ([], [])
  | r :: rs =>
    let c := Node.LeanSphincsClaim.ofCells r.1
    let s := splitSphincsOne rs
    if c.cells = r.1 then ((c, r.2) :: s.1, s.2) else (s.1, r.1 :: s.2)

theorem splitXmss_one : ∀ raws, B1.Main.splitXmss raws = splitXmssOne raws
  | [] => rfl
  | r :: rs => by
    rw [splitXmssOne, ← splitXmss_one rs]
    by_cases h : (Node.LeanXmssClaim.ofCells r.1).cells = r.1 <;>
      simp [B1.Main.splitXmss, h]

theorem splitSphincs_one : ∀ raws, B1.Main.splitSphincs raws = splitSphincsOne raws
  | [] => rfl
  | r :: rs => by
    rw [splitSphincsOne, ← splitSphincs_one rs]
    by_cases h : (Node.LeanSphincsClaim.ofCells r.1).cells = r.1 <;>
      simp [B1.Main.splitSphincs, h]

ram_rewrite splitXmss_one
ram_rewrite splitSphincs_one

ram_compile decWitRC := @decWitR

/-- **The fast decoder from the dictionary `d`** (`decodeSites`), the dictionary it leaves; the
sites' cells built once, the children's walks from the bytecode's length. -/
def decodeSitesD (d : Dict) (dl₀ : K → Option ℕ) (P : End.DecoderPcs) (prog : LeanIsaProgram) {κ : ℕ}
    (L : MemoryImage κ) (R : List (Registers K × Vector UInt8 18)) (S : ℕ) : Dict × Node.Decoding :=
  let d := replayR dl₀ prog L Fast.genPows S (tablesR (fileRows d R) κ prog) Registers.initial
  let T := cellTabs
  let outs := kidOutsK T Fast.whirTabs (16 * 2 ^ prog.logSize) d L dl₀
    (gLogR d dl₀ (mw T d L (val% «main» "meta[6]"))) 0
  (d, ⟨decIvR T d L, decStmtR T d L dl₀, decWitR T d L dl₀ P outs⟩)

theorem decodeSitesD_snd (d : Dict) (dl₀ : K → Option ℕ) (P : End.DecoderPcs) (prog : LeanIsaProgram)
    {κ : ℕ} (L : MemoryImage κ) (R : List (Registers K × Vector UInt8 18)) (S : ℕ) :
    (decodeSitesD d dl₀ P prog L R S).2 = decodeSites d dl₀ P prog L R S := by
  unfold decodeSitesD decodeSites
  dsimp only
  rw [← length_bytecodeWords, kidOutsK_eq]

ram_compile decodeSitesDC := @decodeSitesD

/-- **The flat decoder from the dictionary `d`**: the input read, the decoder run from `d`, its
decoding flattened, or nothing; the dictionary it leaves. -/
def decoderFlatD (d : Dict) (a : Array ℕ) : Dict × List ℕ :=
  match readDecoderInput a with
  | some ⟨prog, t⟩ =>
    match decodeSitesD d (discreteLogWith discreteLogTables) End.decoderPcs prog t.memory t.keccakFree
      t.stepCount with
    | (d, D) => (d, flatDecoding D)
  | none => (d, [])

ram_compile decoderFlatDC := decoderFlatD

/-- **The entry's output from the empty dictionary on a valid execution's input**: the
decoding's encoding. -/
theorem decoderFlatD_encode {input : PublicInput} {t : Execution guestProgram}
    (hv : ValidExecution guestProgram input t) :
    (decoderFlatD Dict.empty (CostMachine.encodeGuestWitnessDecoderInput guestProgram t).toArray).2 =
      CostMachine.encode (End.decode End.decoderPcs t.memory t.keccakFree) := by
  have h := decodeSites_eq (fresh_empty tagLanes) (fresh_empty tagEntries) (fresh_empty tagRows)
    Fast.discreteLog_discreteLogSpec End.decoderPcs hv
  rw [decoderFlatD, readDecoderInput_encode]
  dsimp only
  rw [← flatDecoding_eq, ← h, ← decodeSitesD_snd]
  rfl

end

end LeanVM.Ram.Decoder
