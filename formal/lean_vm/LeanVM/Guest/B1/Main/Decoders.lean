/-
  LeanVM.Guest.B1.Main.Decoders

  What `main` asks of its raw signature checks, and the witness decoder: the children, the raw
  signatures with their claims read from each check's claim cells, the direct DA check's matrix,
  the batching's hints.
-/

module

public import LeanVM.Guest.B1.Main.Interface
public import LeanVM.Guest.B1.Main.Loops2
public import LeanVM.Guest.B1.Main.ClaimParse
public import LeanVM.Guest.B1.Sig.InterfaceP
public import LeanVM.Guest.B1.Sig.XmssSound
import LeanVM.Guest.B1.Main.Basic
import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main
import LeanVM.Guest.Data.ValNames.main_loop2
import LeanVM.Guest.Data.ValNames.main_loop3

/-!
# `main`: the raw checks and the witness decoder

* `Loop2Out`, `Loop3Out`: an iteration of `main_loop2` (`main_loop3`) at its words, its body
  around the check holding and its check read as its meaning (`Sig.XmssOut`, `Sig.SphincsOut`): the
  five words at its signer are the cells of the claim `cl`, and its signature verifies it (at the
  leaf index `e`, for leanXMSS).
* `rawXmss`, `rawSphincs`: the claim, the leaf index (leanXMSS) and the signature of the raw check
  of mark `j`, by the witness functions `wX`, `wS` of the iteration's words: an entry of the
  witness's raw signatures.
* `decWit`: the witness.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node

@[expose] public section

/-! ## The raw checks -/

/-- **An iteration of `main_loop2` at `args`, its leanXMSS check read as its meaning**: a valuation
of its parameters at which its body around the check holds (`l2Fn`) and the check wrote the claim
`cl` at its signer, `sig` verifying it at the leaf index `e`. -/
def Loop2Out (C : CallRel) (rd : Reader) (args : List E) (cl : LeanXmssClaim) (e : LeanXmss.LeafIndex)
    (sig : LeanXmss.Signature) : Prop :=
  ∃ σ : Val, (fn% «main_loop2»).params.map σ = args ∧
    Stmt.HoldsList C rd σ l2Fn.body False (fun rs => rs = []) ∧
    Sig.XmssOut rd (σ (.n (val% «main_loop2» "s3#3"))) cl e sig

/-- **An iteration of `main_loop3` at `args`, its leanSPHINCS check read as its meaning**: as
`Loop2Out`, the check on the byte table its last parameter names (`l3Fn`). -/
def Loop3Out (C : CallRel) (rd : Reader) (args : List E) (cl : LeanSphincsClaim)
    (sig : Sphincs.Signature) : Prop :=
  ∃ σ : Val, (fn% «main_loop3»).params.map σ = args ∧
    Stmt.HoldsList C rd σ l3Fn.body False (fun rs => rs = []) ∧
      Sig.SphincsOut rd (σ (.n (val% «main_loop3» "s3#3"))) (σ (.n 6)) cl.1 cl.2 sig

/-! ## A claim read back from its cells -/

/-- Five words at `p` that are `cs`'s read as `cs`. -/
theorem readCells_of_claimCellsAt {rd : Reader} {p : E} {cs : List E} (h : Sig.ClaimCellsAt rd p cs)
    (hl : cs.length = 5) : readCells rd p 5 = cs := by
  have hr : ReadsAt rd p cs := fun k hk => by
    have := h k (by omega)
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at this
  rw [readCells_eq_memRun, ← hl, ← Digest.readsAt_memRun hr]

/-- **The claim of the five words at `p`**, when they are the cells of the claim `c`: `c`. -/
theorem ofCells_readCells_sphincs {rd : Reader} {p : E} {c : LeanSphincsClaim}
    (h : Sig.ClaimCellsAt rd p (LeanVM.Guest.Prover.cellsOfBytes c.bytes)) :
    LeanSphincsClaim.ofCells (readCells rd p 5) = c := by
  rw [readCells_of_claimCellsAt h (by rw [← LeanSphincsClaim.toList_toClaim]; simp),
    LeanSphincsClaim.ofCells_cells]

/-- **The five words at a raw leanXMSS check's signer are its claim's cells.** -/
theorem claimAt_of_xmssOut {rd : Reader} {p : E} {cl : LeanXmssClaim} {e : LeanXmss.LeafIndex}
    {sig : LeanXmss.Signature} (h : Sig.XmssOut rd p cl e sig) : Sig.ClaimAt rd p cl.toClaim :=
  fun i hi => by rw [LeanXmssClaim.toList_toClaim]; exact h.1 i hi

/-- **The five words at a raw leanSPHINCS check's signer are its claim's cells.** -/
theorem claimAt_of_sphincsOut {rd : Reader} {p bb : E} {cl : LeanSphincsClaim}
    {sig : Sphincs.Signature} (h : Sig.SphincsOut rd p bb cl.1 cl.2 sig) : Sig.ClaimAt rd p cl.toClaim :=
  fun i hi => by rw [LeanSphincsClaim.toList_toClaim]; exact h.1 i hi

/-! ## The witness -/

/-- The claim, the leaf index and the signature of the raw leanXMSS check of mark `j`: `wX` of
`main_loop2`'s iteration `j`'s words (`g^j :: l2Args σ`). -/
def rawXmss (σ : Val) (wX : List E → LeanXmssClaim × LeanXmss.LeafIndex × LeanXmss.Signature)
    (j : ℕ) : LeanXmssClaim × LeanXmss.LeafIndex × LeanXmss.Signature :=
  wX (gen ^ j :: l2Args σ)

/-- The claim and the signature of the raw leanSPHINCS check of mark `n_raw_x + j`: `wS` of
`main_loop3`'s iteration `j`'s words. -/
def rawSphincs (σ : Val) (wS : List E → LeanSphincsClaim × Sphincs.Signature) (j : ℕ) :
    LeanSphincsClaim × Sphincs.Signature :=
  wS (gen ^ j :: l3Args σ)

/-- **The witness**: the children, the raw checks by their marks as signatures, the matrix `da_verify` checks with the claim it returns, the
batching's hints. -/
noncomputable def decWit (σ : Val) (rd : Reader)
    (wX : List E → LeanXmssClaim × LeanXmss.LeafIndex × LeanXmss.Signature)
    (wS : List E → LeanSphincsClaim × Sphincs.Signature) (wD : List E → List E → LeanVM.Da.MatrixWitness)
    (wV : List E → Proof) (wA : List E → BatchingHints) : NodeWitness :=
  { children := (List.range (nKids σ)).map (decKid rd σ wV)
    xmssSignatures := (List.range (nRawX σ)).map (rawXmss σ wX)
    sphincsSignatures := (List.range (nRawS σ)).map (rawSphincs σ wS)
    daMatrix := if nDirect σ = 1 then
      some (dvClaim σ, wD [tabsW σ]
        [σ (.n (val% «main» "root_0")), σ (.n (val% «main» "root_1")), σ (.n (val% «main» "z"))])
      else none
    batchingHints := wA [σ (.n (val% «main» "meta[6]")), σ (.n (val% «main» "child_pi")),
      σ (.n (val% «main» "child_fresh")), σ (.n (val% «main» "child_carried")),
      σ (.n (val% «main» "defer_stmt"))] }

end
end LeanVM.Guest.B1.Main
