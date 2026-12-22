/-
  LeanVM.Guest.B1.Sig.InterfaceP

  The interface of B1's signature verifiers: what a check establishes for its claim cells and its
  signature, and the readers it is stated at. No guest data.
-/

module

public import Security.GuestSoundness
public import Spec.Guest.Prover
public import LeanVM.Guest.XmssFields
public import Common.LeanSphincs.Bridge
public import Common.MessageValue
public import LeanVM.Guest.B1.Main.FramesP
public import LeanVM.Guest.B1.Sig.Frame
public import LeanVM.Guest.B1.Sig.Bytes
public import LeanVM.Guest.ClaimCells
public import LeanVM.Guest.B1.Sig.IfaceBase

/-!
# The signature verifiers' interface

`verify_lean_xmss(signer)` and `verify_lean_sphincs(signer)` (`lean_ethereum.py`) are
inline in `main`'s raw-signature loops (`main_loop3`, `main_loop4`): each is a segment of its
loop's statements. Each writes a claim into the five cells at `signer` and checks one signature of
it.

**What a check establishes** (`XmssOut` in `XmssSound`, `SphincsOut rd p bb pk m sig` in `IfaceBase`):
leanSPHINCS's check hashes the hinted `root ‖ P ‖ M` and writes it, so the five words at `p` are the cells of the
claim of a key `pk` and a message `m`, and `sig` verifies `m` under `pk` with Keccak-256 on a memory
image's reader and the window table. The key, the message and the signature are read off the
check's valuation, so a decoder names them.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Protocol.KeccakHash

@[expose] public section

/-! ## What a check establishes -/

/-- **The five words at `p` are the claim `c`'s cells**. -/
def ClaimAt (rd : K → Option E) (p : E) (c : Node.Claim) : Prop :=
  ∀ i < 5, LoadHolds rd p i (c.toList.getD i 0)

/-! ## Preconditions -/

/-- The memory holds a word at each of the first `n` addresses `g^i`: a range check below `n` has
its witnesses. -/
def MemOK (rd : K → Option E) (n : ℕ) : Prop := ∀ i < n, (rd (addressOfIndex i)).isSome

end
end LeanVM.Guest.B1.Sig
