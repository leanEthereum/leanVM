/-
  LeanVM.Guest.B1.Sig.IfaceBase

  The readers the signature checks are stated at, and what leanSPHINCS's check establishes. No
  guest data.
-/

module

public import Spec.Guest.Prover
public import Common.LeanSphincs.OverPermutation
public import Common.MessageValue
public import LeanVM.Guest.Core
public import LeanVM.Guest.Word

/-!
# The readers and leanSPHINCS's output

`ByteBits` and `ImageReader` are what a check's soundness is stated at (`InterfaceP`); `SphincsOut`
is what `verify_lean_sphincs(p, bb)` establishes. A leanSPHINCS check hashes the hinted
`root ‖ P ‖ M` and writes it, so the five words at `p` are the cells of the claim of a key and a
message (`ClaimCellsAt`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core

@[expose] public section

/-- **The window table's bytes**: the table `tabs` `main` passes (`exponent_tables`,
`lean_ethereum.py`) holds at `g^v`, for every byte `v`, the word whose bits spell `v`. -/
def ByteBits (rd : K → Option E) (bb : E) : Prop := ∀ v < 256, LoadHolds rd bb v (word v 0)

/-- **The reader is a memory image's** of at most `2^32` cells: a range check then pins its word to
a power of `g` (`rangeCheck_iff`; the window table's `256` byte reads give the image at least `2^8`
cells). -/
def ImageReader (rd : K → Option E) : Prop :=
  ∃ κ, 1 ≤ κ ∧ κ ≤ 32 ∧ ∃ L : MemoryImage κ, rd = L.read

/-- **The five words at `p` are the cells `cs`**. -/
def ClaimCellsAt (rd : K → Option E) (p : E) (cs : List E) : Prop :=
  ∀ i < 5, LoadHolds rd p i (cs.getD i 0)

/-- **What `verify_lean_sphincs(p, bb)` establishes for a key `pk`, a message `m` and the signature
`sig`**: the five words at `p` are the cells of their claim (`LeanSphincsClaim.bytes`), and, on a
memory image's reader and the window table `bb`, `sig` verifies `m` under `pk`. -/
def SphincsOut (rd : K → Option E) (p bb : E) (pk : Sphincs.PublicKey) (m : HashSig.Message)
    (sig : Sphincs.Signature) : Prop :=
  ClaimCellsAt rd p (Prover.cellsOfBytes (Node.LeanSphincsClaim.bytes (pk, m))) ∧
    (ImageReader rd → ByteBits rd bb → Sphincs.OverPermutation.verifyWithKeccak pk m sig = true)

end
end LeanVM.Guest.B1.Sig
