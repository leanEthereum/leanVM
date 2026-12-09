/-
  LeanVM.Guest.B1.Sig.InterfaceP

  The interface of B1's signature verifiers: what a check establishes for its claim cells and its
  signature, and the readers it is stated at. No guest data.
-/

module

public import Statement.LeanVmGuest
public import Statement.LeanVmGuestProver
public import Statement.LeanSphincs
public import Common.MessageValue
public import LeanVM.Guest.B1.Main.FramesP
public import LeanVM.Guest.B1.Sig.Frame
public import LeanVM.Guest.B1.Sig.Bytes

/-!
# The signature verifiers' interface

`verify_lean_xmss(signer)` and `verify_lean_sphincs(signer, byte_bits)` (`lean_ethereum.py`) are
inline in `main`'s raw-signature loops (`main_loop2`, `main_loop3`): each is a segment of its
loop's statements. Each hashes eight hinted claim cells `cs` into the two cells at `signer`
(`keccak_cells`) and checks one signature of the claim those cells hold.

**What a check establishes** (`XmssOut rd p cs sig`, `SphincsOut rd p cs sig`): the two words at
`p` are the digest of the cells `cs` (`Node.cellsDigest`), and when `cs` are the cells of a claim
`(pk, m)` (`Node.LeanXmssClaim.cells`), `sig` verifies `m` under `pk` with Keccak-256. The cells
and the signature are read off the check's valuation, so a decoder names them.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Protocol.KeccakHash

@[expose] public section

/-! ## What a check establishes -/

/-- **The two words at `p` are the claim `c`'s cells** (`digestCells`). -/
def ClaimAt (rd : K → Option E) (p : E) (c : Node.Claim) : Prop :=
  LoadHolds rd p 0 ((digestCells c).getD 0 0) ∧ LoadHolds rd p 1 ((digestCells c).getD 1 0)

/-- **What `verify_lean_xmss(p)` establishes for the cells `cs` and the signature `sig`**: the two
words at `p` are the digest of `cs`, and `sig` verifies the claim whose cells `cs` are, if any. -/
def XmssOut (rd : K → Option E) (p : E) (cs : List E) (sig : LeanXmss.SignatureFields) : Prop :=
  ClaimAt rd p (Node.cellsDigest cs) ∧ ∀ pk m, cs = Node.LeanXmssClaim.cells (pk, m) →
    LeanXmss.verifyWithKeccak pk m sig.toSignature = true

/-- **What `verify_lean_sphincs(p, _)` establishes for the cells `cs` and the signature `sig`**:
as `XmssOut`. -/
def SphincsOut (rd : K → Option E) (p : E) (cs : List E) (sig : Sphincs.SignatureFields) : Prop :=
  ClaimAt rd p (Node.cellsDigest cs) ∧ ∀ pk m, cs = Node.LeanSphincsClaim.cells (pk, m) →
    Sphincs.verifyWithKeccak pk m sig.toSignature = true

/-! ## Preconditions -/

/-- **The byte table** `main` writes (`lean_ethereum.py`): `byte_bits[g^v] = v` for every
byte `v`, the word whose bits spell `v`. -/
def ByteBits (rd : K → Option E) (bb : E) : Prop := ∀ v < 256, LoadHolds rd bb v (word v 0)

/-- The memory holds a word at each of the first `n` addresses `g^i`: a range check below `n` has
its witnesses. -/
def MemOK (rd : K → Option E) (n : ℕ) : Prop := ∀ i < n, (rd (addressOfIndex i)).isSome

/-- **A table reader of a small memory**: the `KECCAK` table's (`free = false`) with at most `2^30`
rows, over a memory image of at most `2^32` words. -/
def SigReader (rd : Reader) : Prop :=
  rd.free = false ∧ rd.rows ≤ 2 ^ 30 ∧ ∃ κ, κ ≤ 32 ∧ ∃ L : MemoryImage κ, rd.read = L.read

end
end LeanVM.Guest.B1.Sig
