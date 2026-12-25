/-
  LeanVM.Guest.Program.LeanPcsStatements

  The guest's section "leanPCS statements".
-/

module

public import LeanVM.Guest.Program.LeanPcsOpenings

/-!
# leanPCS statements

A leanPCS list holds statements, PCS_CELLS cells each. A statement is attested by the openings of its claims, which this node verifies (`verify_lean_pcs_statement`), or by a child.
-/

namespace LeanVM.Guest.Program

open LeanVM.Parameters LeanVM.Core LeanVM.Dsl

@[expose] public section

/-- One claim of a statement: its bytes read and hashed (`pcs_claim`), its hash's five lanes left at `hl`, and its opening verified (`pcs_open`). Its size is hinted as g^(n - PCS_MIN_VARIABLES), which the claim's bytes hold. Returns nothing. -/
guest_fn pcsClaimOpening (hl tabs : Word) : Unit := do
  let nsel ← hint_witness "pcs_n"  -- advice, pinned by the claim's bytes, which `pcs_claim` hashes
  assert log nsel < PCS_N_SIZES
  let point ← B.heapBuf PCS_MAX_VARIABLES
  let oodp ← B.heapBuf PCS_MAX_VARIABLES
  let crec ← B.heapBuf PCS_CLAIM_REC
  pcsClaim.call nsel tabs point oodp crec
  for j in [0:5] do
    hl[GEN ^ j] := crec[GEN ^ (10 + j)]
  pcsOpen.call nsel crec point oodp tabs

/-- A raw statement: its claims, g^(their count - 1) hinted, 1 to PCS_MAX_CLAIMS of them, each with its opening verified, and the statement of their hashes written to the slot (`pcs_statement`). Returns g^(their count). -/
guest_fn verifyLeanPcsStatement (slot tabs : Word) : Word := do
  let last ← hint_witness "pcs_claims"  -- advice, pinned by the statement's hash over that many claim hashes
  assert log last < PCS_MAX_CLAIMS
  let hl ← B.heapBuf (5 * PCS_MAX_CLAIMS)
  let count ← B.stackBuf 1
  count[0] := last * GEN
  let nClaims := count[0]
  for xc in mul_range 1 nClaims carrying hl, tabs do
    pcsClaimOpening.call (hl * xc ^ 5) tabs
  pcsStatement.call hl slot last
  return nClaims

end
end LeanVM.Guest.Program
