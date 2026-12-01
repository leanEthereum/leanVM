module

public import LeanVM.Ram.Library
public import LeanVM.Ram.Extractor.Rewrites
public import LeanVM.Protocol.Extraction.AS.LiteLayout
public import LeanVM.Protocol.Extraction.AS.Fast.Runner
public import LeanVM.Protocol.Whir.Fast.Erasure
public import LeanVM.Protocol.Whir.Fast.Descent
public import LeanVM.Protocol.Whir.Sound.StackA
import EthLib.Base.Proofs.ByteList
import all LeanVM.Protocol.Extraction.Fast.AfterRoot
import all Statement.LeanVmVerifier

/-!
# The fast extractor's library, for `ram_compile`

The encodings of the fast extractor's types and its rewrites (`Ram/Extractor/Rewrites.lean`),
registered for `ram_compile` over the compiler's library (`Ram/Library.lean`). It starts the chain
that the extractor and the decoder share, so it imports the lite layout's decoders
(`AS/LiteLayout.lean`), the runner's constants, the descent and the stack, and not the extractor
on the store (`AS/Fast/Extract.lean`); that, and the store's and Keccak's registrations, which
only the extractor needs, are in `Ram/Extractor/GraphLib.lean`.
-/

namespace LeanVM.Ram.Extractor

open LeanVM.Ram.Lang LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Whir.Sound
open LeanVM.Extraction.Fast LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

ram_enc LeanVM.Protocol.Compile.Sponge
ram_enc LeanVM.Protocol.Compile.VerifierProgramState
ram_enc LeanVM.Protocol.Verifier.Placement
ram_enc LeanVM.Protocol.Verifier.Form
ram_enc LeanVM.Protocol.Verifier.BusBlock
ram_enc LeanVM.Protocol.Verifier.Layout
ram_enc LeanVM.Parameters.Whir.Level
ram_enc LeanVM.Semantics.Registers
ram_enc LeanVM.Parameters.Opcode
ram_enc LeanVM.Protocol.EndToEnd.Sound.Op
ram_enc LeanVM.Extraction.Fast.LayoutLite
ram_enc LeanVM.Protocol.Verifier.FoldRound
ram_enc LeanVM.Extraction.AS.Direct.KConsts

/-- A trace's encoding, constructor by constructor. -/
def encTrace : WhirTrace → MachineValue
  | .final rounds folded => .constructor 0 [encodeValue rounds, encodeValue folded]
  | .mid rounds high rest => .constructor 1 [encodeValue rounds, encodeValue high, encTrace rest]

@[instance_reducible] instance : MachineEncoding WhirTrace := ⟨encTrace⟩

ram_rewrite LeanVM.Ram.Extractor.decideEqRegisters
ram_rewrite LeanVM.Ram.Extractor.decideIsInK
ram_rewrite LeanVM.Ram.Extractor.keccakOutputFlagsCases
ram_rewrite LeanVM.Ram.Extractor.kToNatLane
ram_rewrite LeanVM.Ram.Extractor.tablesLength
ram_rewrite LeanVM.Ram.Extractor.tableWidthsLit
ram_rewrite LeanVM.Ram.Extractor.globalColumnBasesLit
ram_rewrite LeanVM.Ram.Extractor.keccakOutputColumnsLit
ram_rewrite LeanVM.Ram.Extractor.columnKappasLit
ram_rewrite LeanVM.Ram.Extractor.keccakSlotOfLit
ram_rewrite LeanVM.Ram.Extractor.opcodeCodeLit

/-- A column's stack index, the default placement's `0` where none is placed. -/
def placementIndexLite (layout : LayoutLite) (column : ℕ) : ℕ :=
  match layout.placements.getD column none with
  | some p => p.index
  | none => 0

theorem placement_index_eq (layout : LayoutLite) (column : ℕ) :
    (layout.placement column).index = placementIndexLite layout column := by
  unfold LayoutLite.placement placementIndexLite
  cases layout.placements.getD column none <;> rfl

ram_rewrite placement_index_eq

/- The deployed fold table (`AffineCombiner.foldTable`), a literal of the program and not code
that builds it entry by entry. -/
ram_literal LeanVM.Protocol.Whir.AffineCombiner.foldTable

/-- A byte string's list: its array's. -/
theorem byteArrayToList (a : ByteArray) : a.toList = a.data.toList :=
  EthLib.Base.toList_eq_data_toList a

ram_rewrite byteArrayToList

/-- `K`'s embedding in `E`: the limbs `(a, 0)`. -/
theorem ofBase_eq (a : K) : (CompPoly.Extension.Ext.ofBase a : E) = E.ofLimbs a 0 :=
  ofK_eq_ofLimbs a

ram_rewrite ofBase_eq

/-- The zero vector (`Vector.zero`, not exposed). -/
theorem vecZero {α : Type} [Zero α] {n : ℕ} :
    (Vector.zero : Vector α n) = Vector.mk (Array.replicate n 0) Array.size_replicate := by
  ext i hi
  exact (Vector.getElem_zero i hi).trans (by simp)

ram_rewrite vecZero

end

end LeanVM.Ram.Extractor
