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
import LeanVM.Guest.B1.Sig.ClaimRaw
import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main
import LeanVM.Guest.Data.ValNames.main_loop2
import LeanVM.Guest.Data.ValNames.main_loop3

/-!
# `main`: the raw checks and the witness decoder

* `Loop2Out`, `Loop3Out`: an iteration of `main_loop2` (`main_loop3`) at its words, its body
  around the check holding and its check read as its meaning (`Sig.XmssOut`, `Sig.SphincsOut`): the
  claim it writes from its eight claim cells `cs` is at its signer, `cs` are a claim's, and `sig`
  verifies it.
* `rawXmss`, `rawSphincs`: the cells and the signature of the raw check of mark `j`, by the
  witness functions `wX`, `wS` of the iteration's words.
* `sigsXmss`, `sigsSphincs`: each raw check a raw signature of the claim read from its cells
  (`ofCells`).
* `sigsXmss_claims`, `mem_sigsXmss` (and leanSPHINCS's): when the checks' cells are claims', the
  raw signatures' claims are the ones their checks write, read back (`lxRaw_cells`,
  `ofClaim_toClaim`); each raw signature is a check's signature on its cells' claim;
* `decWit`: the witness.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node

@[expose] public section

/-! ## The raw checks -/

/-- **An iteration of `main_loop2` at `args`, its leanXMSS check read as its meaning**: a valuation
of its parameters at which its body around the check holds (`l2Fn`) and the check wrote the claim of
the cells `cs`, a claim's, at its signer, `sig` verifying that claim on the byte table its last
parameter names. -/
def Loop2Out (C : CallRel) (rd : Reader) (args cs : List E) (sig : LeanXmss.SignatureFields) : Prop :=
  ∃ σ : Val, (fn% «main_loop2»).params.map σ = args ∧
    Stmt.HoldsList C rd σ l2Fn.body False (fun rs => rs = []) ∧
    Sig.XmssOut rd (σ (.n (val% «main_loop2» "s3#3"))) (σ (.n 5)) cs sig

/-- **An iteration of `main_loop3` at `args`, its leanSPHINCS check read as its meaning**: as
`Loop2Out` (`l3Fn`). -/
def Loop3Out (C : CallRel) (rd : Reader) (args cs : List E) (sig : Sphincs.Signature) : Prop :=
  ∃ σ : Val, (fn% «main_loop3»).params.map σ = args ∧
    Stmt.HoldsList C rd σ l3Fn.body False (fun rs => rs = []) ∧
      Sig.SphincsOut rd (σ (.n (val% «main_loop3» "s3#3"))) (σ (.n 6)) cs sig

/-! ## The witness -/

/-- The cells and the signature of the raw leanXMSS check of mark `j`: `wX` of `main_loop2`'s
iteration `j`'s words (`g^j :: l2Args σ`). -/
def rawXmss (σ : Val) (wX : List E → List E × LeanXmss.SignatureFields) (j : ℕ) :
    List E × LeanXmss.SignatureFields :=
  wX (gen ^ j :: l2Args σ)

/-- The cells and the signature of the raw leanSPHINCS check of mark `n_raw_x + j`: `wS` of
`main_loop3`'s iteration `j`'s words. -/
def rawSphincs (σ : Val) (wS : List E → List E × Sphincs.Signature) (j : ℕ) :
    List E × Sphincs.Signature :=
  wS (gen ^ j :: l3Args σ)

/-- **The raw leanXMSS signatures**: each raw check's signature on the claim read from its cells. -/
def sigsXmss (raws : List (List E × LeanXmss.SignatureFields)) :
    List (LeanXmssClaim × LeanXmss.Signature) :=
  raws.map fun r ↦ (LeanXmssClaim.ofCells r.1, r.2.toSignature)

/-- **The raw leanSPHINCS signatures**, as `sigsXmss`. -/
def sigsSphincs (raws : List (List E × Sphincs.Signature)) : List (LeanSphincsClaim × Sphincs.Signature) :=
  raws.map fun r ↦ (LeanSphincsClaim.ofCells r.1, r.2)

/-! ## The raw signatures -/

/-- **The raw signatures' claims are the ones their checks write, read back** (`ofClaim`), when
their cells are claims': a check writes its claim's `toClaim` (`lxRaw_cells`). -/
theorem sigsXmss_claims {raws : List (List E × LeanXmss.SignatureFields)}
    (h : ∀ r ∈ raws, ∃ c : LeanXmssClaim, c.cells = r.1) :
    (sigsXmss raws).map (·.1) = raws.map fun r ↦ LeanXmssClaim.ofClaim (Sig.lxRaw r.1) := by
  rw [sigsXmss, List.map_map]
  exact List.map_congr_left fun r hr ↦ by
    obtain ⟨c, hc⟩ := h r hr
    simp only [Function.comp_apply]
    rw [← hc, Sig.lxRaw_cells, LeanXmssClaim.ofClaim_toClaim, LeanXmssClaim.ofCells_cells]

/-- Likewise for leanSPHINCS. -/
theorem sigsSphincs_claims {raws : List (List E × Sphincs.Signature)}
    (h : ∀ r ∈ raws, ∃ c : LeanSphincsClaim, c.cells = r.1) :
    (sigsSphincs raws).map (·.1) = raws.map fun r ↦ LeanSphincsClaim.ofClaim (Sig.spRaw r.1) := by
  rw [sigsSphincs, List.map_map]
  exact List.map_congr_left fun r hr ↦ by
    obtain ⟨c, hc⟩ := h r hr
    simp only [Function.comp_apply]
    rw [← hc, Sig.spRaw_cells, LeanSphincsClaim.ofClaim_toClaim, LeanSphincsClaim.ofCells_cells]

/-- **A raw signature** is a raw check's signature on the claim of its cells. -/
theorem mem_sigsXmss {raws : List (List E × LeanXmss.SignatureFields)}
    {x : LeanXmssClaim × LeanXmss.Signature} (hx : x ∈ sigsXmss raws) :
    ∃ r ∈ raws, x = (LeanXmssClaim.ofCells r.1, r.2.toSignature) := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
  exact ⟨r, hr, rfl⟩

theorem mem_sigsSphincs {raws : List (List E × Sphincs.Signature)}
    {x : LeanSphincsClaim × Sphincs.Signature} (hx : x ∈ sigsSphincs raws) :
    ∃ r ∈ raws, x = (LeanSphincsClaim.ofCells r.1, r.2) := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
  exact ⟨r, hr, rfl⟩

/-- **The witness**: the children, the raw checks by their marks as signatures (`sigsXmss`,
`sigsSphincs`), the matrix `da_verify` checks with the claim it returns, the
batching's hints. -/
noncomputable def decWit (σ : Val) (rd : Reader)
    (wX : List E → List E × LeanXmss.SignatureFields)
    (wS : List E → List E × Sphincs.Signature) (wD : List E → List E → LeanVM.Da.MatrixWitness)
    (wV : List E → Proof) (wA : List E → BatchingHints) : NodeWitness :=
  { children := (List.range (nKids σ)).map (decKid rd σ wV)
    xmssSignatures := sigsXmss ((List.range (nRawX σ)).map (rawXmss σ wX))
    sphincsSignatures := sigsSphincs ((List.range (nRawS σ)).map (rawSphincs σ wS))
    daMatrix := if nDirect σ = 1 then
      some (dvClaim σ, wD [tabsW σ]
        [σ (.n (val% «main» "root_0")), σ (.n (val% «main» "root_1")), σ (.n (val% «main» "z"))])
      else none
    batchingHints := wA [σ (.n (val% «main» "meta[6]")), σ (.n (val% «main» "child_pi")),
      σ (.n (val% «main» "child_fresh")), σ (.n (val% «main» "child_carried")),
      σ (.n (val% «main» "defer_stmt")), σ (.n (val% «main» "s60.e.s0#1"))] }

end
end LeanVM.Guest.B1.Main
