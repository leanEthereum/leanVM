/-
  LeanVM.Protocol.Extraction.Sound

  The hash inputs of a log cover its hash answers.
-/

module

public import LeanVM.Protocol.Extraction.Merkle
public import LeanVM.Protocol.Compile.Rom.Extract
import LeanVM.Protocol.EndToEnd.Complete.Public

/-!
# The hash inputs of a log

`keysCover_lookH`: the hash inputs of a log cover its hash answers, so the classically enumerated
keys of a log's answers (`ExtractProofs.keysCover_supportKeys`) are the extractor's keys. At a hash
kit, the messages of a log (`HashKit.messages`) cover its answers on messages (`keysCover_hashAt`).
-/

namespace LeanVM.Protocol.EndToEnd.Sound

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Rom
open OracleComp OracleSpec

@[expose] public section

/- The enumerations of `Digest256` and `KState` must never be unfolded by unification. -/
attribute [local irreducible] instFintypeDigest instFintypeKState

variable {prog : LeanIsaProgram} {input : PublicInput}

/-- **The hash inputs of a log cover its hash answers.** -/
theorem keysCover_lookH (ℓ : Log 4) : Extraction.MerkleProofs.KeysCover (lookH ℓ) (hIns ℓ) := by
  intro x d h
  obtain ⟨i, hi, hei, -⟩ := (lookH_eq_some_iff ℓ x d).mp h
  have hmem : (.inl (x, d) : Entry 4) ∈ ℓ := by
    rw [← hei]
    exact List.getElem_mem hi
  exact List.mem_map.mpr ⟨(x, d), mem_leftOf.mpr hmem, rfl⟩

/-- The messages of a log at a hash kit: its hash inputs that end with the kit's suffix, the
suffix removed. -/
def _root_.LeanVM.Protocol.Compile.HashKit.messages {dw : ℕ} (kit : HashKit dw) (ℓ : Log dw) :
    List Bytes :=
  (hIns ℓ).filterMap fun y ↦
    if kit.tag <:+ y then some (y.take (y.length - kit.tag.length)) else none

/-- **The messages of a log cover its hash answers on messages**, at a hash kit. -/
theorem keysCover_hashAt {dw : ℕ} (kit : HashKit dw) (ℓ : Log dw) :
    Extraction.MerkleProofs.KeysCover (kit.hashAt ℓ) (kit.messages ℓ) := by
  intro x d h
  obtain ⟨i, hi, hei, -⟩ := (hashAt_eq_some_iff kit ℓ x d).mp h
  have hmem : (.inl (x ++ kit.tag, d) : Entry dw) ∈ ℓ := by
    rw [← hei]
    exact List.getElem_mem hi
  refine List.mem_filterMap.mpr ⟨x ++ kit.tag,
    List.mem_map.mpr ⟨(x ++ kit.tag, d), mem_leftOf.mpr hmem, rfl⟩, ?_⟩
  simp only [List.suffix_append, ↓reduceIte, List.length_append, Nat.add_sub_cancel,
    List.take_left']

end
end LeanVM.Protocol.EndToEnd.Sound
