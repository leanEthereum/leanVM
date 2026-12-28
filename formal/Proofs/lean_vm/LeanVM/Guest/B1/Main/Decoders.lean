/-
  LeanVM.Guest.B1.Main.Decoders

  What `main` asks of its raw signature checks, and the witness decoder: the children, the raw
  signatures with their claims read from each check's claim cells, the raw leanPCS statement's
  claims and opening proofs, the merge's claim hashes, the direct DA check's matrix, the batching's hints.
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
import LeanVM.Guest.Data.ValNames.main_loop3
import LeanVM.Guest.Data.ValNames.main_loop4

/-!
# `main`: the raw checks and the witness decoder

* `RawXOut`, `RawSOut`: an iteration of `main_loop3` (`main_loop4`) at its words, its body
  around the check holding and its check read as its meaning (`Sig.XmssOut`, `Sig.SphincsOut`): the
  five words at its signer are the cells of the claim `cl`, and its signature verifies it.
* `rawXmss`, `rawSphincs`: the claim and the signature of the raw check
  of mark `j`, by the witness functions `wX`, `wS` of the iteration's words: an entry of the
  witness's raw signatures.
* `rawLeanPcsClaims`: the claims and opening proofs `wP` names at the raw leanPCS check's words, none without
  a raw statement.
* `leanPcsMergeOf`: the claim hashes `wM` names at the merge's words (`mergeArgs`), none without a merge.
* `decWit`: the witness.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node

@[expose] public section

/-! ## The raw checks -/

/-- **An iteration of `main_loop3` at `args`, its leanXMSS check read as its meaning**: a valuation
of its parameters at which its body around the check holds (`rawXFn`) and the check wrote the claim
`cl` at its signer, `sig` verifying it. -/
def RawXOut (C : CallRel) (rd : Reader) (args : List E) (cl : LeanXmssClaim)
    (sig : LeanXmss.Signature) : Prop :=
  ∃ σ : Val, (fn% «main_loop3»).params.map σ = args ∧
    Stmt.HoldsList C rd σ rawXFn.body False (fun rs => rs = []) ∧
    Sig.XmssOut rd (σ (.n (val% «main_loop3» "slot"))) cl sig

/-- **An iteration of `main_loop4` at `args`, its leanSPHINCS check read as its meaning**: as
`RawXOut`, the check on the byte table its last parameter names (`rawSFn`). -/
def RawSOut (C : CallRel) (rd : Reader) (args : List E) (cl : LeanSphincsClaim)
    (sig : Sphincs.Signature) : Prop :=
  ∃ σ : Val, (fn% «main_loop4»).params.map σ = args ∧
    Stmt.HoldsList C rd σ rawSFn.body False (fun rs => rs = []) ∧
      Sig.SphincsOut rd (σ (.n (val% «main_loop4» "slot"))) (σ (.n (val% «main_loop4» "tabs"))) cl.1 cl.2 sig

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
theorem claimAt_of_xmssOut {rd : Reader} {p : E} {cl : LeanXmssClaim}
    {sig : LeanXmss.Signature} (h : Sig.XmssOut rd p cl sig) : Sig.ClaimAt rd p cl.toClaim :=
  fun i hi => by rw [LeanXmssClaim.toList_toClaim]; exact h.1 i hi

/-- **The five words at a raw leanSPHINCS check's signer are its claim's cells.** -/
theorem claimAt_of_sphincsOut {rd : Reader} {p bb : E} {cl : LeanSphincsClaim}
    {sig : Sphincs.Signature} (h : Sig.SphincsOut rd p bb cl.1 cl.2 sig) : Sig.ClaimAt rd p cl.toClaim :=
  fun i hi => by rw [LeanSphincsClaim.toList_toClaim]; exact h.1 i hi

/-! ## The witness -/

/-- The claim and the signature of the raw leanXMSS check of mark `j`: `wX` of
`main_loop3`'s iteration `j`'s words (`g^j :: rawXArgs σ`). -/
def rawXmss (σ : Val) (wX : List E → LeanXmssClaim × LeanXmss.Signature)
    (j : ℕ) : LeanXmssClaim × LeanXmss.Signature :=
  wX (gen ^ j :: rawXArgs σ)

/-- The claim and the signature of the raw leanSPHINCS check of mark `n_raw_x + j`: `wS` of
`main_loop4`'s iteration `j`'s words. -/
def rawSphincs (σ : Val) (wS : List E → LeanSphincsClaim × Sphincs.Signature) (j : ℕ) :
    LeanSphincsClaim × Sphincs.Signature :=
  wS (gen ^ j :: rawSArgs σ)

/-- **The raw leanPCS statement's claims**: the claims and opening proofs `wP` names at its
`verify_lean_pcs_statement` call's words (`leanPcsArgs`), none without a raw statement. -/
noncomputable def rawLeanPcsClaims (rd : Reader) (σ : Val) (wP : List E → List OpenedLeanPcsClaim) :
    List OpenedLeanPcsClaim :=
  if nRawP σ = 1 then wP (leanPcsArgs rd σ) else []

/-- **The merge's claim hashes**: those `wM` names at its `merge_lean_pcs_statements` call's words
(`mergeArgs`), none without a merge. -/
noncomputable def leanPcsMergeOf (rd : Reader) (σ : Val)
    (wM : List E → List _root_.LeanPcs.ClaimHash × List _root_.LeanPcs.ClaimHash) :
    Option (List _root_.LeanPcs.ClaimHash × List _root_.LeanPcs.ClaimHash) :=
  if nMerge σ = 1 then some (wM (mergeArgs rd σ)) else none

/-- **The witness**: the children, the raw checks by their marks as signatures, the raw leanPCS
statement's claims, the merge's claim hashes, the matrix `da_verify` checks with the claim it returns, the batching's
hints. -/
noncomputable def decWit (σ : Val) (rd : Reader)
    (wX : List E → LeanXmssClaim × LeanXmss.Signature)
    (wS : List E → LeanSphincsClaim × Sphincs.Signature)
    (wP : List E → List OpenedLeanPcsClaim)
    (wM : List E → List _root_.LeanPcs.ClaimHash × List _root_.LeanPcs.ClaimHash)
    (wD : List E → List E → LeanVM.Da.MatrixWitness)
    (wV : List E → Proof) (wA : List E → BatchingHints) : NodeWitness :=
  { children := (List.range (nKids σ)).map (decKid rd σ wV)
    xmssSignatures := (List.range (nRawX σ)).map (rawXmss σ wX)
    sphincsSignatures := (List.range (nRawS σ)).map (rawSphincs σ wS)
    leanPcsClaims := rawLeanPcsClaims rd σ wP
    leanPcsMerge := leanPcsMergeOf rd σ wM
    daMatrix := if nDirect σ = 1 then
      some (dvClaim σ, wD [tabsW σ]
        [σ (.n (val% «main» "root_0")), σ (.n (val% «main» "root_1")), σ (.n (val% «main» "z"))])
      else none
    batchingHints := wA [σ (.n (val% «main» "n_children")), σ (.n (val% «main» "child_pi")),
      σ (.n (val% «main» "child_fresh")), σ (.n (val% «main» "child_carried")),
      σ (.n (val% «main» "defer_stmt"))] }

end
end LeanVM.Guest.B1.Main
