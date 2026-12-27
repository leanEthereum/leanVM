/-
  LeanVM.Guest.Program.LeanPcsStatements

  The guest's section "leanPCS statements".
-/

module

public import LeanVM.Guest.Program.LeanPcsOpeningProofs

/-!
# leanPCS statements

A leanPCS list holds statements, CLAIM_CELLS cells each: a statement's 40 bytes, then 40 zero bytes. A statement is attested by the opening proofs of its claims, which this node verifies (`verify_lean_pcs_statement`), or by a child.
-/

namespace LeanVM.Guest.Program

open LeanVM.Parameters LeanVM.Core LeanVM.Dsl

@[expose] public section

/-- One claim of a statement: its bytes read and hashed (`lean_pcs_claim`), its hash's five lanes left at `hl`, and its opening proof verified (`lean_pcs_open`). Its size is hinted as g^(n - LEAN_PCS_MIN_VARIABLES), which the claim's bytes hold. Returns nothing. -/
guest_fn leanPcsClaimOpeningProof (hl tabs : Word) : Unit := do
  let nsel ← hint_witness "lean_pcs_n"  -- advice, pinned by the claim's bytes, which `lean_pcs_claim` hashes
  assert log nsel < LEAN_PCS_N_SIZES
  let point ← B.heapBuf LEAN_PCS_MAX_VARIABLES
  let oodp ← B.heapBuf LEAN_PCS_MAX_VARIABLES
  let crec ← B.heapBuf LEAN_PCS_CLAIM_REC
  leanPcsClaim.call nsel tabs point oodp crec
  for j in [0:5] do
    hl[GEN ^ j] := crec[GEN ^ (CR_HASH + j)]
  leanPcsOpen.call nsel crec point oodp tabs

/-- A raw statement: its claims, g^(their count - 1) hinted, 1 to LEAN_PCS_MAX_CLAIMS of them, each with its opening proof verified, and the statement of their hashes written to the slot's first three cells (`lean_pcs_statement`). Returns nothing. -/
guest_fn verifyLeanPcsStatement (slot tabs : Word) : Unit := do
  let last ← hint_witness "lean_pcs_claims"  -- advice, pinned by the statement's hash over that many claim hashes
  assert log last < LEAN_PCS_MAX_CLAIMS
  let hl ← B.heapBuf (5 * LEAN_PCS_MAX_CLAIMS)
  let nClaims ← val (last * GEN)
  for xc in mul_range 1 nClaims carrying hl, tabs do
    leanPcsClaimOpeningProof.call (hl * xc ^ 5) tabs
  leanPcsStatement.call hl slot last

end
end LeanVM.Guest.Program
