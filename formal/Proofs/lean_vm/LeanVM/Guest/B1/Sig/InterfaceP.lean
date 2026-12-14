/-
  LeanVM.Guest.B1.Sig.InterfaceP

  The interface of B1's signature verifiers: what a check establishes for its claim cells and its
  signature, and the readers it is stated at. No guest data.
-/

module

public import Security.LeanVmGuestSoundness
public import Spec.Prover.Guest
public import LeanVM.Guest.XmssFields
public import Common.LeanSphincs.Bridge
public import Common.MessageValue
public import LeanVM.Guest.B1.Main.FramesP
public import LeanVM.Guest.B1.Sig.Frame
public import LeanVM.Guest.B1.Sig.Bytes
public import LeanVM.Guest.B1.Sig.ClaimCanonDefs

/-!
# The signature verifiers' interface

`verify_lean_xmss(signer)` and `verify_lean_sphincs(signer)` (`lean_ethereum.py`) are
inline in `main`'s raw-signature loops (`main_loop2`, `main_loop3`): each is a segment of its
loop's statements. Each writes the claim its eight hinted claim cells `cs` hold into the five cells
at `signer` (`lxRaw`, `spRaw`) and checks one signature of that claim.

**What a check establishes** (`XmssOut rd p bb cs sig`, `SphincsOut rd p bb cs sig`): the five words
at `p` are the claim written from the cells `cs`, `cs` are the cells of a claim
(`Node.LeanXmssClaim.cells`, `canonical_claim`), and when they are the cells of `(pk, m)`, `sig`
verifies `m` under `pk` with Keccak-256. The cells and the signature are read off the check's
valuation, so a decoder names them.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Protocol.KeccakHash

@[expose] public section

/-! ## What a check establishes -/

/-- **The five words at `p` are the claim `c`'s cells**. -/
def ClaimAt (rd : K → Option E) (p : E) (c : Node.Claim) : Prop :=
  ∀ i < 5, LoadHolds rd p i (c.toList.getD i 0)

/-- **The window table's bytes**: the table `tabs` `main` passes (`exponent_tables`,
`lean_ethereum.py`) holds at `g^v`, for every byte `v`, the word whose bits spell `v`. -/
def ByteBits (rd : K → Option E) (bb : E) : Prop := ∀ v < 256, LoadHolds rd bb v (word v 0)

/-- **The reader is a memory image's** of at most `2^32` cells: a range check then pins its word to
a power of `g` (`rangeCheck_iff`; the window table's `256` byte reads give the image at least `2^8`
cells). -/
def ImageReader (rd : K → Option E) : Prop :=
  ∃ κ, 1 ≤ κ ∧ κ ≤ 32 ∧ ∃ L : MemoryImage κ, rd = L.read

/-- **What `verify_lean_xmss(p, bb)` establishes for the cells `cs` and the signature `sig`**: the
five words at `p` are the claim written from `cs` (`lxRaw`), `cs` are a claim's cells, and, on a
memory image's reader and the window table `bb`, `sig` verifies that claim. -/
def XmssOut (rd : K → Option E) (p bb : E) (cs : List E) (sig : LeanXmss.SignatureFields) : Prop :=
  ClaimAt rd p (lxRaw cs) ∧ (∃ c : Node.LeanXmssClaim, c.cells = cs) ∧
    ∀ pk m, cs = Node.LeanXmssClaim.cells (pk, m) →
    ImageReader rd → ByteBits rd bb → LeanXmss.verifyWithKeccak pk m sig.toSignature = true

/-- **What `verify_lean_sphincs(p, bb)` establishes for the cells `cs` and the signature `sig`**: as
`XmssOut`, the claim `spRaw cs`. -/
def SphincsOut (rd : K → Option E) (p bb : E) (cs : List E) (sig : Sphincs.Signature) : Prop :=
  ClaimAt rd p (spRaw cs) ∧ (∃ c : Node.LeanSphincsClaim, c.cells = cs) ∧
    ∀ pk m, cs = Node.LeanSphincsClaim.cells (pk, m) →
    ImageReader rd → ByteBits rd bb → Sphincs.OverPermutation.verifyWithKeccak pk m sig = true

/-! ## Preconditions -/


/-- The memory holds a word at each of the first `n` addresses `g^i`: a range check below `n` has
its witnesses. -/
def MemOK (rd : K → Option E) (n : ℕ) : Prop := ∀ i < n, (rd (addressOfIndex i)).isSome

end
end LeanVM.Guest.B1.Sig
