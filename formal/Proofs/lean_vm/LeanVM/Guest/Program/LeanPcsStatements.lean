/-
  LeanVM.Guest.Program.LeanPcsStatements

  The guest's section "leanPCS statements".
-/

module

public import LeanVM.Guest.Program.LeanPcsOpeningProofs

/-!
# leanPCS statements

A leanPCS list holds statements, CLAIM_CELLS cells each: a statement's 40 bytes, then 40 zero bytes. A statement is attested by the opening proofs of its claims, which this node verifies (`verify_lean_pcs_statement`), by two statements its children attest, whose claims it has (`merge_lean_pcs_statements`), or by a child.
-/

namespace LeanVM.Guest.Program

open LeanVM.Parameters LeanVM.Core LeanVM.Dsl

@[expose] public section

/-- One claim of a statement: its bytes read and hashed (`lean_pcs_claim`), its hash's five lanes left at `hl`, and its opening proof verified (`lean_pcs_open`). Its size is hinted as g^(n - LEAN_PCS_MIN_VARIABLES), which the claim's bytes hold. -/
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

/-- A raw statement: its claims, g^(their count - 1) hinted, 1 to LEAN_PCS_MAX_RAW_CLAIMS of them, each with its opening proof verified, and the statement of their hashes written to the slot's first three cells (`lean_pcs_statement`). -/
guest_fn verifyLeanPcsStatement (slot tabs : Word) : Unit := do
  let last ← hint_witness "lean_pcs_claims"  -- advice, pinned by the statement's hash over that many claim hashes
  assert log last < LEAN_PCS_MAX_RAW_CLAIMS
  let hl ← B.heapBuf (5 * LEAN_PCS_MAX_RAW_CLAIMS)
  let nClaims ← val (last * GEN)
  for xc in mul_range 1 nClaims carrying hl, tabs do
    leanPcsClaimOpeningProof.call (hl * xc ^ 5) tabs
  leanPcsStatement.call hl slot last tabs

/-- A statement a child attests, of the claims whose hashes are at `hl`, ksel = g^(their count - 1): its slot, at the offset `off` into the leanPCS region `table`, marked by a child, its mark MARK · markG with markG at least `childMarks`, and the statement of the hashes written over its first three cells. In write-once memory both writes assert what is there. -/
inline_fn leanPcsMergeInput (table lastG childMarks hl ksel tabs off markG : Word) : Unit := do
  assert log off ≤ log lastG
  let slot ← val (table * off)
  assert log childMarks ≤ log markG
  slot[GEN ^ CLAIM_CELLS] := MARK * markG
  leanPcsStatement.call hl slot ksel tabs

/-- A merged statement: two statements the children attest, of a and b claims, and the hashes of their claims, five lanes each, asserted in K. The statement of the a + b claims, the first's then the second's, is written to the slot's first three cells. The hint is g^(a - 1), g^(b - 1), the offsets of the two statements' slots and their marks over MARK. -/
guest_fn mergeLeanPcsStatements (slot table lastG childMarks tabs : Word) : Unit := do
  let m ← B.stackBuf 6
  hint_witness m "lean_pcs_merge"  -- advice, pinned by the range checks, the marks and the two statements' hashes
  assert log m[0] < LEAN_PCS_MAX_CLAIMS
  assert log m[1] < LEAN_PCS_MAX_CLAIMS
  let both ← val (m[0] * m[1] * GEN)
  assert log both < LEAN_PCS_MAX_CLAIMS
  let nClaims ← val (both * GEN)
  let hl ← B.heapBufDyn (← val (nClaims ^ 5))
  for xc in mul_range 1 nClaims carrying hl do
    let h ← B.stackBuf 5
    hint_witness h "lean_pcs_merge_hashes"  -- advice, pinned by the two statements' hashes
    assert_in_k h[0] h[1]
    assert_in_k h[2] h[3]
    assert_in_k h[4] h[4]
    let at_ ← val (hl * xc ^ 5)
    for j in [0:5] do
      at_[GEN ^ j] := h[j]
  let second ← val (hl * (m[0] * GEN) ^ 5)
  leanPcsMergeInput table lastG childMarks hl m[0] tabs m[2] m[4]
  leanPcsMergeInput table lastG childMarks second m[1] tabs m[3] m[5]
  leanPcsStatement.call hl slot both tabs

end
end LeanVM.Guest.Program
