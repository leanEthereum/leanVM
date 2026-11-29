module

public import LeanVM.Ram.Library
public import LeanVM.Cost.FastLib
public import LeanVM.Protocol.Extraction.AS.Fast.Extract
import all LeanVM.Protocol.Extraction.Fast.AfterRoot
import all Statement.LeanVmVerifier

/-!
# The fast extractor's library, for `ram_compile`

The encodings of the fast extractor's types, and the rewrites of the old route
(`Cost/FastLib.lean`, `Cost/Extractor/Runner.lean`, `Cost/AS/Replay.lean`) registered for
`ram_compile`, over the compiler's library (`Ram/Library.lean`).
-/

namespace LeanVM.Ram.Extractor

open LeanVM.Cost LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Whir.Sound
open LeanVM.Extraction.Fast LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

ram_enc LeanVM.Protocol.EndToEnd.Sound.Op
ram_enc LeanVM.Extraction.Fast.LayoutLite
ram_enc LeanVM.Protocol.Verifier.FoldRound
ram_enc LeanVM.Extraction.AS.Direct.Node
ram_enc LeanVM.Extraction.AS.Direct.KConsts

/-- A trace's encoding, constructor by constructor. -/
def encTrace : WhirTrace → MachineValue
  | .final rounds folded => .constructor 0 [encodeValue rounds, encodeValue folded]
  | .mid rounds high rest => .constructor 1 [encodeValue rounds, encodeValue high, encTrace rest]

@[instance_reducible] instance : MachineEncoding WhirTrace := ⟨encTrace⟩

ram_rewrite LeanVM.Cost.FastLib.decideEqRegisters
ram_rewrite LeanVM.Cost.FastLib.decideIsInK
ram_rewrite LeanVM.Cost.FastLib.decideKeccakCells
ram_rewrite LeanVM.Cost.FastLib.keccakOutputFlagsCases
ram_rewrite LeanVM.Cost.FastLib.kToNatLane
ram_rewrite LeanVM.Cost.FastLib.tablesLength
ram_rewrite LeanVM.Cost.FastLib.tableWidthsLit
ram_rewrite LeanVM.Cost.FastLib.globalColumnBasesLit
ram_rewrite LeanVM.Cost.FastLib.keccakOutputColumnsLit
ram_rewrite LeanVM.Cost.FastLib.columnKappasLit
ram_rewrite LeanVM.Cost.FastLib.keccakSlotOfLit
ram_rewrite LeanVM.Cost.FastLib.opcodeCodeLit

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

/-- The version tag's bytes, `"leanvm-v1"`. -/
theorem versionTag_eq : versionTag = [108, 101, 97, 110, 118, 109, 45, 118, 49] := by
  unfold versionTag
  rw [String.toUTF8_eq_toByteArray, ← String.utf8Encode_toList]
  have hc : "leanvm-v1".toList = [Char.ofNat 108, Char.ofNat 101, Char.ofNat 97, Char.ofNat 110,
      Char.ofNat 118, Char.ofNat 109, Char.ofNat 45, Char.ofNat 118, Char.ofNat 49] := by
    simp
  rw [hc]
  simp [List.utf8Encode, String.utf8EncodeChar]
  have hb : ([108, 101, 97, 110, 118, 109, 45, 118, 49] : List UInt8).toByteArray =
      ⟨#[108, 101, 97, 110, 118, 109, 45, 118, 49]⟩ := by
    cases h : ([108, 101, 97, 110, 118, 109, 45, 118, 49] : List UInt8).toByteArray with
    | mk d => rw [← List.data_toByteArray, h]
  rw [hb]
  decide +kernel

ram_rewrite versionTag_eq

end

end LeanVM.Ram.Extractor
