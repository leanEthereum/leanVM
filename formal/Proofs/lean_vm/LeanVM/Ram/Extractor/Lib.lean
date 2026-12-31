module

-- What `ram_compile` reads, compiles or rewrites with, for the compiled extractors.
public import LeanVM.Ram.Library  -- shake: keep
public import LeanVM.Ram.Extractor.Rewrites  -- shake: keep
public import LeanVM.Facts.Layout  -- shake: keep
public import LeanVM.Protocol.Extraction.AS.Fast.Sponge
public import LeanVM.Protocol.Extraction.AS.Fast.Words  -- shake: keep
public import LeanVM.Protocol.Extraction.AS.Fast.Runner
public import LeanVM.Protocol.Whir.Fast.Erasure  -- shake: keep
import all LeanVM.Protocol.Extraction.Fast.AfterRoot
import all Spec.Verifier.Parameters
public import LeanVM.Protocol.Extraction.AS.Fast.Replay
public import LeanVM.Ram.Lang.Encoding
import LeanVM.Ram.Compiler

/-!
# The fast extractor's library, for `ram_compile`

The encodings of the fast extractor's types and its rewrites (`Ram/Extractor/Rewrites.lean`, and
the virtual columns' literal form, `Facts/Layout.lean`'s `keccakVirtualColumns_eq`), registered for
`ram_compile` over the compiler's library (`Ram/Library.lean`).
-/

namespace LeanVM.Ram.Extractor

open LeanVM.Ram.Lang LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Whir.Sound
open LeanVM.Extraction.Fast LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

ram_enc LeanVM.Protocol.Compile.Sponge
ram_enc LeanVM.Extraction.AS.Direct.ReplayState
ram_enc LeanVM.Protocol.Verifier.Placement
ram_enc LeanVM.Protocol.Verifier.Form
ram_enc LeanVM.Protocol.Verifier.BusBlock
ram_enc LeanVM.Protocol.Verifier.Layout
ram_enc LeanVM.Parameters.Whir.Level
ram_enc LeanVM.Semantics.Registers
ram_enc LeanVM.Semantics.KeccakFlagBits
ram_enc LeanVM.Semantics.KeccakFlags
ram_enc LeanVM.Parameters.Opcode
ram_enc LeanVM.Protocol.EndToEnd.Sound.Op
ram_enc LeanVM.Extraction.Fast.LayoutLite
ram_enc LeanVM.Extraction.AS.Direct.Node
ram_enc LeanVM.Extraction.AS.Direct.KConsts
ram_enc LeanVM.Protocol.Whir.Params.Cert

/-- A trace's encoding, constructor by constructor. -/
def encTrace : WhirTrace → MachineValue
  | .final rounds folded => .constructor 0 [encodeValue rounds, encodeValue folded]
  | .mid rounds rest => .constructor 1 [encodeValue rounds, encTrace rest]

@[instance_reducible] instance : MachineEncoding WhirTrace := ⟨encTrace⟩

ram_rewrite LeanVM.Ram.Extractor.decideEqRegisters
ram_rewrite LeanVM.Ram.Extractor.decideIsInK
ram_rewrite LeanVM.Ram.Extractor.decideEqSome
ram_rewrite LeanVM.Ram.Extractor.keccakFlagWordBits
ram_rewrite LeanVM.Ram.Extractor.keccakFlagsWritten
ram_rewrite LeanVM.Ram.Extractor.kToNatLane
ram_rewrite LeanVM.Ram.Extractor.takeBytes_eq_walk
ram_rewrite LeanVM.Ram.Extractor.tablesLength
ram_rewrite LeanVM.Ram.Extractor.tableWidthsLit
ram_rewrite LeanVM.Ram.Extractor.globalColumnBasesLit
ram_rewrite LeanVM.Protocol.Verifier.keccakVirtualColumns_eq
ram_rewrite LeanVM.Ram.Extractor.columnKappasLit
ram_rewrite LeanVM.Ram.Extractor.keccakSlotOfLit
ram_rewrite LeanVM.Ram.Extractor.keccakInLit
ram_rewrite LeanVM.Ram.Extractor.opcodeCodeLit

/-- A level's shape `(κ, R, ℓ, A)` from its certificate and folds, as `mkCode` builds its code. -/
def lvCC (μ R i : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let c := Whir.Params.certOf μ R i
  let ℓ := Whir.Params.foldOf μ R i
  if c.κ + c.R ≤ 64 then if 1 ≤ c.R then (c.κ, c.R, ℓ, c.thrHi) else (0, 1, ℓ, 1) else (0, 1, ℓ, 1)

theorem lvC_eq_lvCC (μ R i : ℕ) : lvC μ R i = lvCC μ R i := by
  unfold lvC lvCC Whir.Params.codesOf Whir.Params.mkCode
  by_cases h1 : (Whir.Params.certOf μ R i).κ + (Whir.Params.certOf μ R i).R ≤ 64 <;>
    by_cases h2 : 1 ≤ (Whir.Params.certOf μ R i).R <;> simp [h1, h2]

ram_rewrite lvC_eq_lvCC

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

/-- The zero vector (`Vector.zero`, not exposed). -/
theorem vecZero {α : Type} [Zero α] {n : ℕ} :
    (Vector.zero : Vector α n) = Vector.mk (Array.replicate n 0) Array.size_replicate := by
  ext i hi
  exact (Vector.getElem_zero i hi).trans (by simp)

ram_rewrite vecZero

/-- A lane of bytes in one pass over them (`leWordGo`), not a walk to each byte. -/
theorem littleEndianLane_eq_walk (bytes : List UInt8) (i : ℕ) :
    KeccakHash.littleEndianLane bytes i =
      LeanVM.Extraction.AS.Direct.leWordGo 8 (bytes.drop (8 * i)) 0 0 := by
  rw [LeanVM.Extraction.AS.Direct.leWordGo_eq, KeccakHash.littleEndianLane]
  simp only [Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_drop]

ram_rewrite littleEndianLane_eq_walk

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
