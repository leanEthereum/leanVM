/-
  LeanVM.Guest.B1.Sig.SphincsVerify

  The signature `verify_lean_sphincs` reads, as the parts of `Sphincs.verifyBytes`: `R`, the FORS
  signature, and each layer's counter, chains and path.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsSig
public import LeanVM.Guest.B1.Sig.SpVerifyParts
import Mathlib.Tactic.Ring

/-!
# The signature the check reads, by parts

The signature the check reads (`spSigBytes`) is the concatenation (`spSigBytes_eq`) of `R`, the FORS
signature and the three layers' signatures, `n`-byte values cut back by `chunks`
(`SpVerifyParts.chunks_flatMap`), and `spSigOf` keeps its bytes (`spSigOf_bytes`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics Sphincs
open HashSig (HashInput)
open LeanVM.Guest.Value.Keccak (cellBytes)

@[expose] public section

/-- The FORS signature: per tree its secret and its path. -/
noncomputable def spForsBytes (ρ : SphName → E) : HashInput :=
  (List.range forsTreeCount).flatMap fun ch => slotValue (ρ (.fsec ch 0)) (ρ (.fsec ch 1)) ++
    (List.range forsTreeHeight).flatMap fun z => slotValue (ρ (.fsib ch (2 * z))) (ρ (.fsib ch (2 * z + 1)))

/-- Layer `l`'s chains' values. -/
noncomputable def spChainBytes (ρl : LName → E) : HashInput :=
  (List.range chainCount).flatMap fun i => spChainValue ρl i

/-- Layer `l`'s path. -/
noncomputable def spPathBytes (ρ : SphName → E) (l : ℕ) : HashInput :=
  (List.range (layerHeights.getD l 0)).flatMap fun z => slotValue (ρ (.sib l (2 * z))) (ρ (.sib l (2 * z + 1)))

/-- Layer `l`'s signature: its counter, its chains, its path. -/
noncomputable def spLayerBytes (ρ : SphName → E) (ρl : ℕ → LName → E) (l : ℕ) : HashInput :=
  spCounterBytes (ρl l) ++ spChainBytes (ρl l) ++ spPathBytes ρ l

theorem spSigBytes_eq (ρ : SphName → E) (ρl : ℕ → LName → E) :
    spSigBytes ρ ρl = spRandBytes ρ ++ spForsBytes ρ ++ spLayerBytes ρ ρl 0 ++
      spLayerBytes ρ ρl 1 ++ spLayerBytes ρ ρl 2 := by
  unfold spSigBytes
  rw [show List.range 3 = [0, 1, 2] from rfl]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, spForsBytes,
    spLayerBytes, spChainBytes, spPathBytes, Sphincs.forsTreeCount, Sphincs.forsTreeHeight,
    Sphincs.chainCount]

/-- **A layer's path cut back into its siblings**. -/
theorem chunks_spPathBytes (ρ : SphName → E) (l : ℕ) :
    chunks (spPathBytes ρ l) valueBytes = (List.range (layerHeights.getD l 0)).map fun z =>
      slotValue (ρ (.sib l (2 * z))) (ρ (.sib l (2 * z + 1))) :=
  chunks_flatMap (f := fun z => slotValue (ρ (.sib l (2 * z))) (ρ (.sib l (2 * z + 1)))) (by decide)
    (fun _ => length_slotValue _ _) _

theorem length_spRandBytes (ρ : SphName → E) : (spRandBytes ρ).length = valueBytes := by
  simp [spRandBytes, cellBytes, K.toBytes, valueBytes]

theorem length_spChainValue (ρl : LName → E) (i : ℕ) : (spChainValue ρl i).length = 20 := by
  unfold spChainValue
  split
  · split
    · exact length_slotValue _ _
    · exact length_gridValue _ _
  · exact length_slotValue _ _

theorem length_spForsBytes (ρ : SphName → E) :
    (spForsBytes ρ).length = forsTreeCount * (forsTreeHeight + 1) * valueBytes := by
  rw [spForsBytes, length_flatMap_range (k := (forsTreeHeight + 1) * 20) fun ch => by
    rw [List.length_append, length_slotValue, length_flatMap_range (fun _ => length_slotValue _ _)]; ring]
  simp [valueBytes, Nat.mul_assoc]

theorem length_spLayerBytes (ρ : SphName → E) (ρl : ℕ → LName → E) (l : ℕ) :
    (spLayerBytes ρ ρl l).length = 4 + chainCount * valueBytes + layerHeights.getD l 0 * valueBytes := by
  simp only [spLayerBytes, spChainBytes, spPathBytes, spCounterBytes, List.length_append, List.length_map,
    List.length_range, length_flatMap_range (length_spChainValue (ρl l)),
    length_flatMap_range (fun _ => length_slotValue _ _), valueBytes]

/-- **`spSigOf` keeps its bytes**: `spSigBytes` has `signatureByteCount` of them. -/
theorem spSigOf_bytes (ρ : SphName → E) (ρl : ℕ → LName → E) :
    (spSigOf ρ ρl).bytes.toList = spSigBytes ρ ρl := by
  have hl : (spSigBytes ρ ρl).length = signatureByteCount := by
    rw [spSigBytes_eq]
    simp only [List.length_append, length_spRandBytes, length_spForsBytes, length_spLayerBytes]
    rfl
  apply List.ext_getElem (by simp [hl])
  intro i h1 h2
  simp [spSigOf, Signature.ofBytes, List.getD_eq_getElem?_getD, h2]

end
end LeanVM.Guest.B1.Sig
