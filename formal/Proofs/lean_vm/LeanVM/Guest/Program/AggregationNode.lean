/-
  LeanVM.Guest.Program.AggregationNode

  The guest's section "the aggregation node".
-/

module

public import LeanVM.Guest.Program.LeanDa
public import LeanVM.Guest.Program.LeanSphincs
public import LeanVM.Guest.Program.InnerProofVerification
public import LeanVM.Guest.Program.LeanPcsStatements

/-!
# The aggregation node
-/

namespace LeanVM.Guest.Program

open LeanVM.Parameters LeanVM.Core LeanVM.Dsl

@[expose] public section

set_option maxHeartbeats 4000000 in
/-- Every child contributes two claims on the stacked bytecode: the one IT deferred (carried in its statement) and the fresh one raised by verifying its proof. A fresh transcript binds all of them, samples the batching coefficient, and one sumcheck reduces the lot to one claim, which is what the node then defers in its own statement.

Takes `g^n_children`, the children's statement digests (`childPi`, two words a child), their fresh and carried claims (`childFresh`, `childCarried`, a claim a run) and the node's own deferred-claim run `deferStmt`, which it writes; returns nothing. -/
guest_fn aggregateClaims (nChildrenG childPi childFresh childCarried deferStmt : Word) : Unit := do
  let bcMsgs ← B.heapBuf (BC_ROUND_WORDS * BYTECODE_VARS)  -- each round's words
  hint_witness bcMsgs[0 : BC_ROUND_WORDS * BYTECODE_VARS] "bc_sumcheck_msgs"
  let bytecodeStar ← hint_witness "bc_star_hint"
  -- ---- one transcript over every child's statement and both its claim sets ---- The count, padded to a full rate, then each child's words, padded likewise: a child starts by permuting the full rate the previous one left waiting, which every record carries (PEND_SLOTS) beside its sponge. The count, a statement's digest halves and the padding are words whose top limb is zero (`fs_pack_cell`).
  let freshRow ← B.heapBufDyn nChildrenG
  let carriedRow ← B.heapBufDyn nChildrenG
  let seed ← B.stackBuf KECCAK_STATE
  keccak_cells [AGG_LABEL_0, AGG_LABEL_1, 0, 0] seed (final := false)
  let rate ← B.stackBuf 8
  fsPackCell rate 0 nChildrenG DS_OBSERVE
  for j in [1:4] do
    fsPackCell rate j 0 DS_OBSERVE
  let absorb ← B.heapBufDyn (← val ((nChildrenG * GEN) ^ PEND_SLOTS))
  fsStore (Shifted.of absorb) 0 1 seed
  for j in [0:8] do
    absorb[GEN ^ (1 + j)] := rate[j]
  for xc in mul_range 1 nChildrenG carrying absorb, childFresh, freshRow, childCarried, carriedRow, childPi do
    let row ← val (absorb * xc ^ PEND_SLOTS)
    let mut st ← fsPermPending row
    let mut rate ← B.stackBuf 8
    let pi ← val (xc * xc)
    let fresh ← val (childFresh * xc ^ DEFER_SIZE)
    freshRow[xc] := fresh
    let carried ← val (childCarried * xc ^ DEFER_STMT_CELLS)
    carriedRow[xc] := carried
    for pos in [0:AGG_CHILD_WORDS + AGG_CHILD_PAD] do
      if pos % 4 = 0 ∧ pos ≠ 0 then
        st ← fsPerm st rate 4
        rate ← B.stackBuf 8
      if pos / 2 = 0 then
        fsPackCell rate (pos % 4) (← val childPi[pi * GEN ^ pos]) DS_OBSERVE
      else if (pos - 2) / DEFER_SIZE = 0 then
        fsPack rate (pos % 4) (← val fresh[GEN ^ (pos - 2)]) DS_OBSERVE
      else if (pos - 2 - DEFER_SIZE) / DEFER_STMT_CELLS = 0 then
        fsPack rate (pos % 4) (← val carried[GEN ^ (pos - 2 - DEFER_SIZE)]) DS_OBSERVE
      else
        fsPackCell rate (pos % 4) 0 DS_OBSERVE
    let nxt : Shifted := ⟨row, PEND_SLOTS⟩
    fsStore nxt 0 1 st
    for j in [0:8] do
      nxt[GEN ^ (1 + j)] := rate[j]
  let absorbed ← val (absorb * nChildrenG ^ PEND_SLOTS)
  -- ---- the batching sumcheck (BYTECODE_VARS variables, 2 claims per child) ---- One challenge lam, the permutation of the last full rate: child i's fresh claim takes lam^(2i), its carried one lam^(2i+1). Fresh and carried share one layout (point, then value), so the two differ only in which buffer they come from. Each record holds the child's power of lam^2, then the running value.
  let st ← fsPermPending absorbed
  let lam ← challengeFromState st
  let lamSq ← val (lam * lam)
  let bcChain ← B.heapBufDyn (← val ((nChildrenG * GEN) ^ PAIR_SLOTS))
  bcChain[GEN ^ 0] := 1
  bcChain[GEN ^ 1] := 0
  for xc in mul_range 1 nChildrenG carrying bcChain, freshRow, carriedRow, lamSq, lam do
    let row ← val (bcChain * xc ^ PAIR_SLOTS)
    let lamPow ← val row[GEN ^ 0]
    let fresh ← val freshRow[xc]
    let carried ← val carriedRow[xc]
    let nxt : Shifted := ⟨row, PAIR_SLOTS⟩
    nxt[GEN ^ 0] := lamPow * lamSq
    nxt[GEN ^ 1] := row[GEN ^ 1] + lamPow * (fresh[GEN ^ FRESH_BC_VALUE] + lam * carried[GEN ^ DEFER_STMT_BC_VALUE])
  let bcEnd ← val (bcChain * nChildrenG ^ PAIR_SLOTS)
  let bcRunning ← val bcEnd[GEN ^ 1]
  let bcPoint ← B.heapBuf BYTECODE_VARS
  let (_, bcRunning) ← batchSumcheck.call BYTECODE_VARS (← (Sponge.state st).ptrVal) bcMsgs bcRunning bcPoint
  let bcPoint1 ← B.heapBuf BYTECODE_VARS  -- 1 + bc_point, so an eq factor is one XOR
  for k in [0:BYTECODE_VARS] do
    bcPoint1[GEN ^ k] := 1 + bcPoint[GEN ^ k]
  let bcWsum ← B.heapBufDyn (← val (nChildrenG * GEN))
  bcWsum[GEN ^ 0] := 0
  for xc in mul_range 1 nChildrenG carrying freshRow, carriedRow, bcPoint1, bcChain, bcWsum, lam do
    let fresh ← val freshRow[xc]
    let carried ← val carriedRow[xc]
    let mut eqFresh : Word := default
    let mut eqCarried : Word := default
    for k in [0:BYTECODE_VARS] do
      let rk1 ← val bcPoint1[GEN ^ k]
      if k = 0 then
        eqFresh ← val (fresh[GEN ^ k] + rk1)
        eqCarried ← val (carried[GEN ^ k] + rk1)
      else
        eqFresh ← val (eqFresh * (fresh[GEN ^ k] + rk1))
        eqCarried ← val (eqCarried * (carried[GEN ^ k] + rk1))
    let row ← val (bcChain * xc ^ PAIR_SLOTS)
    let sum ← val (bcWsum[xc] + row[GEN ^ 0] * (eqFresh + lam * eqCarried))
    bcWsum[xc * GEN] := sum
  assert bcRunning == bytecodeStar * bcWsum[nChildrenG]
  for k in [0:BYTECODE_VARS] do
    deferStmt[GEN ^ k] := bcPoint[GEN ^ k]
  deferStmt[GEN ^ DEFER_STMT_BC_VALUE] := bytecodeStar

/-- The slot of a leanPCS statement the node proves itself, at an offset into the leanPCS region hinted in the stream `name`, marked `mark`. The statement's check writes its 40 bytes, three cells. The writer owns its slot's five claim cells: the last two are zero. -/
inline_fn leanPcsOwnSlot (table lastG : Word) (mark : Ex) (name : String) : Word := do
  let offHint ← hint_witness name
  assert log offHint ≤ log lastG
  let slot ← val (table * offHint)
  for c in [3:CLAIM_CELLS] do
    slot[GEN ^ c] := 0
  slot[GEN ^ CLAIM_CELLS] := mark
  return slot

/-- The duplicate slots of a list's table, g^dups of them after its g^n declared entries: they ride the same table but outside the hashed prefix. Each one's cells are hinted. -/
inline_fn dupSlots (table nG dupsG : Word) : Unit := do
  for xd in mul_range 1 dupsG carrying table, nG do
    let dup ← val (table * (nG * xd) ^ SLOT_CELLS)
    hint_witness dup[0:CLAIM_CELLS] "dup_claims"

set_option maxHeartbeats 4000000 in
/-- One node of an aggregation tree: n_raw_lean_xmss leanXMSS signatures, n_raw_lean_sphincs leanSPHINCS signatures, at most one leanPCS statement (n_raw_lean_pcs), at most one merge of two leanPCS statements its children attest (n_merge_lean_pcs) and n_children sub-proofs OF THIS SAME BYTECODE. A claim of either scheme is a public key and the message it signed, and each signature is verified against the claim in its own coverage slot; a leanXMSS signature carries its own leaf index. A raw leanPCS statement is verified by the opening proofs of its claims, a merged one by its two statements' claim hashes. The node publishes at most one DA digest: that of the blob matrix it checks, or one of its children's, or none.

The declared lists are what the node publishes; the duplicate slots absorb claims a child covers that the set does not declare. The coverage table is one region per list, each its declared entries then its own duplicates:

[leanXMSS: declared | dup][leanSPHINCS: declared | dup][leanPCS: declared | dup]

so one range check per write keeps each writer inside its own region: that is what makes the statement's split mean which scheme verified which claim. A slot is SLOT_CELLS cells: five claim cells, then its coverage mark. A claim of either scheme is its key and message bytes, which a raw signature's check writes from its pinned claim cells; a leanPCS statement is its 40 bytes then 40 zero bytes.

Takes nothing: everything is advice from the witness streams, and the node's statement, two words, must equal the public input. -/
guest_fn main : Unit := do
  let meta_ ← B.stackBuf 12
  hint_witness meta_ "meta"  -- every count in the exponent
  let nLxG := meta_[0]
  let nXdupG := meta_[1]
  let nRawXG := meta_[2]
  let nLeanSphincsG := meta_[3]
  let nSdupG := meta_[4]
  let nRawSG := meta_[5]
  let nPcG := meta_[6]
  let nPdupG := meta_[7]
  let nRawPG := meta_[8]
  let nMergePG := meta_[9]
  let nChildrenG := meta_[10]
  let nDirectDaG := meta_[11]
  -- A run writes the jump tables of a kind of raw check, or those for children, only if it has raw checks of the kind, or children.
  B.guardLoops nRawXG
  B.guardLoops nRawSG
  B.guardLoops nRawPG
  B.guardLoops nMergePG
  B.guardLoops nChildrenG
  assert_gpow nLxG
  assert_gpow nXdupG
  assert_gpow nRawXG
  assert_gpow nLeanSphincsG
  assert_gpow nSdupG
  assert_gpow nRawSG
  assert_gpow nPcG
  assert_gpow nPdupG
  assert log nRawPG < 2
  assert log nMergePG < 2
  assert log nChildrenG < MAX_RECURSIONS + 1
  assert log nDirectDaG < 2
  let lxSlotsG ← val (nLxG * nXdupG)
  let leanSphincsSlotsG ← val (nLeanSphincsG * nSdupG)
  let pcSlotsG ← val (nPcG * nPdupG)
  -- The sum of the three regions bounds the claim offsets, so it is what has to be a memory address: its log is then below 2^30 and the runtime bounds below mean what they say. An honest node holds its claim tables in memory, so it fits.
  let nTotalG ← val (lxSlotsG * leanSphincsSlotsG * pcSlotsG)
  assert_gpow nTotalG
  -- The proving environment (the proof system's version and this bytecode) as one digest. It rides the statement rather than the bytecode, so nothing here has to know its own hash; the outer verifier pins it, and every child statement rebuilt below copies it, which is what keeps a whole tree on one bytecode.
  let fiatShamirIv ← B.stackBuf 2
  hint_witness fiatShamirIv "fiat_shamir_iv"
  let iv0 := fiatShamirIv[0]
  let iv1 := fiatShamirIv[1]
  -- Every HeapBuf's size is computed before the first call (`Dsl/README.md`, where a buffer is reserved).
  let lxTableSize ← val (lxSlotsG ^ SLOT_CELLS)
  let leanSphincsTableSize ← val (leanSphincsSlotsG ^ SLOT_CELLS)
  let pcTableSize ← val (pcSlotsG ^ SLOT_CELLS)
  let daDigestsSize ← val ((nChildrenG * GEN) ^ 2)
  let childPiSize ← val (nChildrenG * nChildrenG)
  let childFreshSize ← val (nChildrenG ^ DEFER_SIZE)
  let childCarriedSize ← val (nChildrenG ^ DEFER_STMT_CELLS)
  let writtenSize : Shifted := ⟨nChildrenG, 1⟩
  -- ---- the claim lists ----
  let gSquares ← exponentTables.call
  -- One table per list: its declared entries (strictly sorted, checked by the outer verifier, which holds them) followed by its own duplicate slots. A writer's offset is into its own list's table; the marks count over one space: raw leanXMSS, raw leanSPHINCS, raw leanPCS, the merge, then each child's lists.
  --
  -- Each list's digest is a plain hash of its entries, 80 bytes each, its padding binding its length; the statement carries the three digests side by side.
  let lxTable ← B.heapBufDyn lxTableSize
  let leanSphincsTable ← B.heapBufDyn leanSphincsTableSize
  let pcTable ← B.heapBufDyn pcTableSize
  let (xd0, xd1) ← claimListDigest.call lxTable nLxG
  let (sd0, sd1) ← claimListDigest.call leanSphincsTable nLeanSphincsG
  let (pd0, pd1) ← claimListDigest.call pcTable nPcG
  dupSlots lxTable nLxG nXdupG
  dupSlots leanSphincsTable nLeanSphincsG nSdupG
  dupSlots pcTable nPcG nPdupG
  -- ---- coverage ---- Every one of the n_total slots is marked exactly once. A covered claim takes SLOT_CELLS cells of its region at an offset its writer chooses: five claim cells, their top limbs zero (a KECCAK reads them or wrote their values, or the raw check's limbs in K make them, or the writer sets them to zero), then the mark (1 + Y^2) g^i, its top limb nonzero. Two of them at offsets less than SLOT_CELLS apart would put one's mark on the other's claim cell, and at one offset two different marks in one cell (each writer's marks lie in its own range of counts, and a gap-walked child list never revisits a slot): write-once memory rejects both, so they are disjoint. Each lies inside its own region, which holds as many as it has slots, and the count below says that they are n_total: they tile the three regions, one on every slot. So every declared claim is covered by a direct check of its own kind or by a verified child.
  let lxLastG ← val (lxTableSize / GEN ^ SLOT_CELLS)  -- a region's last slot's offset
  let leanSphincsLastG ← val (leanSphincsTableSize / GEN ^ SLOT_CELLS)
  let pcLastG ← val (pcTableSize / GEN ^ SLOT_CELLS)
  let spMarks ← val (MARK * nRawXG)
  let pcMarks ← val (spMarks * nRawSG)
  -- The window table, tabs[g^v] = v.
  let tabs : Shifted := ⟨gSquares, WIN_TAB_AT⟩
  for xi in mul_range 1 nRawXG carrying lxLastG, lxTable do
    let idx ← hint_witness "raw_index"
    -- The runtime bound is the region's last slot, an exponent below 2^64 that no offset plus its complement wraps. Without it this degenerates to what DEREF alone gives and an offset could reach past the table, which is the whole bijection. The bound is the leanXMSS region, so a raw leanXMSS signature covers no leanSPHINCS claim.
    assert log idx ≤ log lxLastG
    let slot ← val (lxTable * idx)
    slot[GEN ^ CLAIM_CELLS] := MARK * xi
    verifyLeanXmss slot
  for xj in mul_range 1 nRawSG carrying leanSphincsLastG, spMarks, leanSphincsTable, tabs do
    let offHint ← hint_witness "sp_raw_index"
    assert log offHint ≤ log leanSphincsLastG
    let slot ← val (leanSphincsTable * offHint)
    slot[GEN ^ CLAIM_CELLS] := spMarks * xj
    verifyLeanSphincs slot tabs
  -- At most one raw statement.
  for xp in mul_range 1 nRawPG carrying pcLastG, pcMarks, pcTable, tabs do
    let slot ← leanPcsOwnSlot pcTable pcLastG (pcMarks * xp) "lean_pcs_raw_index"
    verifyLeanPcsStatement.call slot tabs
  -- A leanPCS slot holds a statement's 40 bytes, its fifth lane alone in the third cell, then 40 zero bytes. This pins what follows the 40 bytes in every slot, so in those a child covers.
  for xs in mul_range 1 pcSlotsG carrying pcTable do
    let slot ← val (pcTable * xs ^ SLOT_CELLS)
    let fifth ← val slot[GEN ^ 2]
    assert_in_k fifth fifth
    slot[GEN ^ 3] := 0
    slot[GEN ^ 4] := 0
  -- ---- data availability ---- One DA digest per child, read off its statement below, then the node's own: H(root, challenge) of its blob matrix, or zeros without blobs.
  let daDigests ← B.heapBufDyn daDigestsSize
  let ownDa ← val (daDigests * nChildrenG ^ 2)
  vm_if nDirectDaG == GEN then
    let (root0, root1, z) ← daVerify.call tabs
    -- The challenge as its three limbs and a zero lane: z less its top limb, then that limb (`top_limb`).
    let zTop ← topLimb z
    let zLow ← val (z + Y_SQ * zTop)
    keccak [root0, root1] [zLow, zTop] ownDa[0:2]
  else
    ownDa[GEN ^ 0] := 0
    ownDa[GEN ^ 1] := 0
  -- ---- children ----
  let childPi ← B.heapBufDyn childPiSize
  let childFresh ← B.heapBufDyn childFreshSize
  let childCarried ← B.heapBufDyn childCarriedSize
  let written ← B.heapBufDyn (← val writtenSize)  -- loop-carried next mark, one per child
  written[GEN ^ 0] := pcMarks * nRawPG * nMergePG
  for xc in mul_range 1 nChildrenG carrying written, lxTable, lxSlotsG, leanSphincsTable, leanSphincsSlotsG, pcTable, pcSlotsG, childCarried, daDigests, iv0, iv1, childPi do
    let base ← val written[xc]
    -- The child's three list lengths, then its three lists, rebuilt from THIS node's tables through hinted indices: everything hinted there is pinned by the list digests, which the child's statement carries, so a lie about any of it changes the public input its proof has to satisfy.
    let childMeta ← B.stackBuf 3
    hint_witness childMeta "child_meta"  -- n_lean_xmss, n_lean_sphincs, n_lean_pcs
    let nsubXG := childMeta[0]
    let nsubSG := childMeta[1]
    let nsubPG := childMeta[2]
    assert_gpow nsubXG
    assert_gpow nsubSG
    assert_gpow nsubPG
    let nsubG ← val (nsubXG * nsubSG * nsubPG)
    let (cx0, cx1) ← childClaimListDigest.call lxTable base lxSlotsG nsubXG
    let (cs0, cs1) ← childClaimListDigest.call leanSphincsTable (base * nsubXG) leanSphincsSlotsG nsubSG
    let (cp0, cp1) ← childClaimListDigest.call pcTable (base * nsubXG * nsubSG) pcSlotsG nsubPG
    let carried ← val (childCarried * xc ^ DEFER_STMT_CELLS)
    hint_witness carried[0:DEFER_STMT_CELLS] "child_defer"
    let childDa ← val (daDigests * xc ^ 2)
    hint_witness childDa[0:2] "child_da"
    let (pi0, pi1) ← statementDigest.call iv0 iv1 cx0 cx1 cs0 cs1 cp0 cp1 childDa[GEN ^ 0] childDa[GEN ^ 1] carried
    let pi ← val (xc * xc)
    childPi[pi] := pi0
    childPi[pi * GEN] := pi1
    let count ← val (base * nsubG)
    written[xc * GEN] := count
  assert written[nChildrenG] == MARK * nTotalG
  -- Each child's proof, of the statement above. A loop of its own: an iteration reads nothing another writes, and children of one shape pop and allocate alike, so an executor can run them in parallel.
  for xc in mul_range 1 nChildrenG carrying childPi, iv0, iv1, gSquares, childFresh do
    let pi ← val (xc * xc)
    verifySub.call childPi[pi] childPi[pi * GEN] iv0 iv1 gSquares (childFresh * xc ^ DEFER_SIZE)
  -- At most one merged statement, of two its children attest, read once the children's loops have written them: its mark follows the raw statement's, and the children's follow it.
  let mergeMarks ← val (pcMarks * nRawPG)
  let childMarksG ← val (mergeMarks * nMergePG / MARK)
  for xm in mul_range 1 nMergePG carrying pcLastG, mergeMarks, childMarksG, pcTable, tabs do
    let slot ← leanPcsOwnSlot pcTable pcLastG (mergeMarks * xm) "lean_pcs_merge_index"
    mergeLeanPcsStatements.call slot pcTable pcLastG childMarksG tabs
  -- The published DA digest: a child's or the node's own, its own if it has blobs.
  let daPick ← hint_witness "da_pick"
  assert log daPick ≤ log nChildrenG
  assert (daPick + nChildrenG) * (nDirectDaG + 1) == 0
  let da ← val (daDigests * daPick ^ 2)
  -- ---- this node's own deferred claim ----
  let deferStmt ← B.heapBuf DEFER_STMT_CELLS
  vm_if nChildrenG == 1 then
    -- A leaf has nothing to batch, so it defers the bytecode at the all-zeros point. The value rides a hint and is checked nowhere here: the outer verifier compares it with the bytecode's evaluation once the proof verifies, so it rejects a lie.
    let leafValue ← hint_witness "leaf_defer"
    for k in [0:BYTECODE_VARS] do
      deferStmt[GEN ^ k] := 0
    deferStmt[GEN ^ DEFER_STMT_BC_VALUE] := leafValue
  else
    aggregateClaims.call nChildrenG childPi childFresh childCarried deferStmt
  let (own0, own1) ← statementDigest.call iv0 iv1 xd0 xd1 sd0 sd1 pd0 pd1 da[GEN ^ 0] da[GEN ^ 1] deferStmt
  -- The statement is the public input, m[0] and m[1], each read through its own pointer, g^0 and g^1.
  let pubPtr ← val (GEN ^ 0)
  assert pubPtr[GEN ^ 0] == own0
  let m1 ← val GEN
  assert m1[GEN ^ 0] == own1

end
end LeanVM.Guest.Program
