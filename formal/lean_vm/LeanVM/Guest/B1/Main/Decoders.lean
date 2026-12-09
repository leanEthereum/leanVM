/-
  LeanVM.Guest.B1.Main.Decoders

  What `main` asks of its raw signature checks, and the witness decoder: the children, the raw
  signatures with their claims read from the cells each check hashed, the cells that are no
  claim's, the direct DA check's matrix, the batching's hints.
-/

module

public import LeanVM.Guest.B1.Main.Interface
public import LeanVM.Guest.B1.Main.Loops2
public import LeanVM.Guest.B1.Main.ClaimParse
public import LeanVM.Guest.B1.Sig.InterfaceP
import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main
import LeanVM.Guest.Data.ValNames.main_loop2
import LeanVM.Guest.Data.ValNames.main_loop3

/-!
# `main`: the raw checks and the witness decoder

* `Loop2Out`, `Loop3Out`: an iteration of `main_loop2` (`main_loop3`) at its words, its body
  around the check holding and its check read as its meaning (`Sig.XmssOut`, `Sig.SphincsOut`): the
  digest of the eight cells `cs` it hashed is the claim at its signer, and `sig` verifies the claim
  of `cs` if `cs` are a claim's.
* `rawXmss`, `rawSphincs`: the cells and the signature of the raw check of mark `j`, by the
  witness functions `wX`, `wS` of the iteration's words.
* `splitXmss`, `splitSphincs`: raw checks whose cells are a claim's (`ofCells_cells`) are raw
  signatures of that claim, the others other cells (`NodeWitness.xmssOtherCells`).
* `splitXmss_perm`, `mem_splitXmss_sigs`, `noneHas_splitXmss` (and leanSPHINCS's): the split's
  claims are the raw checks' cells' digests, its signatures sign their cells' claims, its other
  cells are no claim's;
* `decWit`: the witness.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node

@[expose] public section

/-! ## The raw checks -/

/-- **An iteration of `main_loop2` at `args`, its leanXMSS check read as its meaning**: a valuation
of its parameters at which its body around the check holds (`l2Fn`) and the check hashed the cells
`cs` into the claim at its signer, `sig` verifying the claim of `cs` if they are a claim's. -/
def Loop2Out (C : CallRel) (rd : Reader) (args cs : List E) (sig : LeanXmss.SignatureFields) : Prop :=
  ∃ σ : Val, (fn% «main_loop2»).params.map σ = args ∧
    Stmt.HoldsList C rd σ l2Fn.body False (fun rs => rs = []) ∧
    Sig.XmssOut rd (σ (.n (val% «main_loop2» "s3#1"))) cs sig

/-- **An iteration of `main_loop3` at `args`, its leanSPHINCS check read as its meaning**: as
`Loop2Out` (`l3Fn`), when its byte table holds. -/
def Loop3Out (C : CallRel) (rd : Reader) (args cs : List E) (sig : Sphincs.SignatureFields) : Prop :=
  ∃ σ : Val, (fn% «main_loop3»).params.map σ = args ∧
    (Sig.ByteBits rd (σ (.n (val% «main_loop3» "byte_bits"))) →
      Stmt.HoldsList C rd σ l3Fn.body False (fun rs => rs = []) ∧
        Sig.SphincsOut rd (σ (.n (val% «main_loop3» "s3#1"))) cs sig)

/-! ## The witness -/

/-- The cells and the signature of the raw leanXMSS check of mark `j`: `wX` of `main_loop2`'s
iteration `j`'s words (`g^j :: l2Args σ`). -/
def rawXmss (σ : Val) (wX : List E → List E × LeanXmss.SignatureFields) (j : ℕ) :
    List E × LeanXmss.SignatureFields :=
  wX (gen ^ j :: l2Args σ)

/-- The cells and the signature of the raw leanSPHINCS check of mark `n_raw_x + j`: `wS` of
`main_loop3`'s iteration `j`'s words. -/
def rawSphincs (σ : Val) (wS : List E → List E × Sphincs.SignatureFields) (j : ℕ) :
    List E × Sphincs.SignatureFields :=
  wS (gen ^ j :: l3Args σ)

/-- **The raw leanXMSS checks split**: those whose cells are the cells of the claim read from them,
as signatures of that claim; the other cells. -/
def splitXmss (raws : List (List E × LeanXmss.SignatureFields)) :
    List (LeanXmssClaim × LeanXmss.Signature) × List (List E) :=
  (raws.filterMap fun r ↦ if (LeanXmssClaim.ofCells r.1).cells = r.1 then
      some (LeanXmssClaim.ofCells r.1, r.2.toSignature) else none,
    raws.filterMap fun r ↦ if (LeanXmssClaim.ofCells r.1).cells = r.1 then none else some r.1)

/-- **The raw leanSPHINCS checks split**, as `splitXmss`. -/
def splitSphincs (raws : List (List E × Sphincs.SignatureFields)) :
    List (LeanSphincsClaim × Sphincs.Signature) × List (List E) :=
  (raws.filterMap fun r ↦ if (LeanSphincsClaim.ofCells r.1).cells = r.1 then
      some (LeanSphincsClaim.ofCells r.1, r.2.toSignature) else none,
    raws.filterMap fun r ↦ if (LeanSphincsClaim.ofCells r.1).cells = r.1 then none else some r.1)

/-! ## The split -/

/-- **A raw check's claim is its cells' digest**, whichever side of the split it lands on: the raw
signatures' claims and the other cells' digests are the raw checks' cells' digests, permuted. -/
theorem splitXmss_perm (raws : List (List E × LeanXmss.SignatureFields)) :
    ((splitXmss raws).1.map (·.1.toClaim) ++ (splitXmss raws).2.map cellsDigest).Perm
      (raws.map (cellsDigest ·.1)) := by
  induction raws with
  | nil => simp [splitXmss]
  | cons r rs ih =>
    by_cases h : (LeanXmssClaim.ofCells r.1).cells = r.1
    · simp only [splitXmss, List.filterMap_cons, h, ite_true, List.map_cons, List.cons_append]
      rw [LeanXmssClaim.toClaim, h]
      exact ih.cons _
    · simp only [splitXmss, List.filterMap_cons, h, ite_false, List.map_cons]
      exact List.perm_middle.trans (ih.cons _)

/-- Likewise for leanSPHINCS. -/
theorem splitSphincs_perm (raws : List (List E × Sphincs.SignatureFields)) :
    ((splitSphincs raws).1.map (·.1.toClaim) ++ (splitSphincs raws).2.map cellsDigest).Perm
      (raws.map (cellsDigest ·.1)) := by
  induction raws with
  | nil => simp [splitSphincs]
  | cons r rs ih =>
    by_cases h : (LeanSphincsClaim.ofCells r.1).cells = r.1
    · simp only [splitSphincs, List.filterMap_cons, h, ite_true, List.map_cons, List.cons_append]
      rw [LeanSphincsClaim.toClaim, h]
      exact ih.cons _
    · simp only [splitSphincs, List.filterMap_cons, h, ite_false, List.map_cons]
      exact List.perm_middle.trans (ih.cons _)

/-- **A raw signature of the split** is a raw check's signature on the claim of its cells, which
are that claim's. -/
theorem mem_splitXmss_sigs {raws : List (List E × LeanXmss.SignatureFields)}
    {x : LeanXmssClaim × LeanXmss.Signature} (hx : x ∈ (splitXmss raws).1) :
    ∃ r ∈ raws, x = (LeanXmssClaim.ofCells r.1, r.2.toSignature) ∧ x.1.cells = r.1 := by
  obtain ⟨r, hr, hx⟩ := List.mem_filterMap.mp hx
  by_cases h : (LeanXmssClaim.ofCells r.1).cells = r.1
  · simp only [h, ite_true, Option.some.injEq] at hx
    exact ⟨r, hr, hx.symm, by rw [← hx]; exact h⟩
  · simp [h] at hx

theorem mem_splitSphincs_sigs {raws : List (List E × Sphincs.SignatureFields)}
    {x : LeanSphincsClaim × Sphincs.Signature} (hx : x ∈ (splitSphincs raws).1) :
    ∃ r ∈ raws, x = (LeanSphincsClaim.ofCells r.1, r.2.toSignature) ∧ x.1.cells = r.1 := by
  obtain ⟨r, hr, hx⟩ := List.mem_filterMap.mp hx
  by_cases h : (LeanSphincsClaim.ofCells r.1).cells = r.1
  · simp only [h, ite_true, Option.some.injEq] at hx
    exact ⟨r, hr, hx.symm, by rw [← hx]; exact h⟩
  · simp [h] at hx

/-- **The other cells of the split** are no claim's. -/
theorem noneHas_splitXmss {raws : List (List E × LeanXmss.SignatureFields)} :
    ∀ cs ∈ (splitXmss raws).2, LeanXmssClaim.NoneHas cs := by
  intro cs hcs
  obtain ⟨r, -, hx⟩ := List.mem_filterMap.mp hcs
  by_cases h : (LeanXmssClaim.ofCells r.1).cells = r.1
  · simp [h] at hx
  · simp only [h, ite_false, Option.some.injEq] at hx
    exact hx ▸ LeanXmssClaim.noneHas_of_ne h

theorem noneHas_splitSphincs {raws : List (List E × Sphincs.SignatureFields)} :
    ∀ cs ∈ (splitSphincs raws).2, LeanSphincsClaim.NoneHas cs := by
  intro cs hcs
  obtain ⟨r, -, hx⟩ := List.mem_filterMap.mp hcs
  by_cases h : (LeanSphincsClaim.ofCells r.1).cells = r.1
  · simp [h] at hx
  · simp only [h, ite_false, Option.some.injEq] at hx
    exact hx ▸ LeanSphincsClaim.noneHas_of_ne h

/-- **The witness**: the children, the raw checks by their marks split into signatures and other
cells (`splitXmss`, `splitSphincs`), the matrix `da_verify` checks with the claim it returns, the
batching's hints. -/
noncomputable def decWit (σ : Val) (rd : Reader)
    (wX : List E → List E × LeanXmss.SignatureFields)
    (wS : List E → List E × Sphincs.SignatureFields) (wD : List E → List E → LeanVM.Da.MatrixWitness)
    (wV : List E → Proof) (wA : List E → BatchingHints) : NodeWitness :=
  let xs := splitXmss ((List.range (nRawX σ)).map (rawXmss σ wX))
  let ss := splitSphincs ((List.range (nRawS σ)).map (rawSphincs σ wS))
  { children := (List.range (nKids σ)).map (decKid rd σ wV)
    xmssSignatures := xs.1
    sphincsSignatures := ss.1
    daMatrix := if nDirect σ = 1 then
      some (dvClaim σ, wD [σ (.n (val% «main» "byte_bits"))]
        [σ (.n (val% «main» "root_0")), σ (.n (val% «main» "root_1")), σ (.n (val% «main» "z"))])
      else none
    batchingHints := wA [σ (.n (val% «main» "meta[6]")), σ (.n (val% «main» "child_pi")),
      σ (.n (val% «main» "child_fresh")), σ (.n (val% «main» "child_carried")),
      σ (.n (val% «main» "defer_stmt")), σ (.n (val% «main» "s61.e.s0#1"))]
    xmssOtherCells := xs.2
    sphincsOtherCells := ss.2 }

end
end LeanVM.Guest.B1.Main
