/-
  LeanVM.Guest.Program.AggregationNode

  The guest's section "the aggregation node".
-/

module

public import LeanVM.Guest.Program.LeanDa

/-!
# The aggregation node
-/

namespace LeanVM.Guest.Program

open LeanVM.Parameters LeanVM.Core LeanVM.Dsl

@[expose] public section

set_option maxHeartbeats 4000000 in
/-- Every child contributes two claims on the stacked bytecode: the one IT deferred (carried in its statement) and the fresh one raised by verifying its proof. A fresh transcript binds all of them, samples the batching coefficient, and one sumcheck reduces the lot to one claim, which is what the node then defers in its own statement.

Takes `g^n_children`, the children's statement digests (`childPi`, two words a child), their fresh and carried claims (`childFresh`, `childCarried`, a claim a run), the node's own deferred-claim run `deferStmt`, which it writes, and the window table `tabs`; returns nothing. -/
guest_fn aggregateClaims (nChildrenG childPi childFresh childCarried deferStmt tabs : Word) : Unit := do
  let bcMsgs ← B.heapBuf (BC_LAM_WORDS + BC_ROUND_WORDS * BYTECODE_VARS)  -- the batching challenge's nonce, then a round's words
  hint_witness bcMsgs[0 : BC_LAM_WORDS + BC_ROUND_WORDS * BYTECODE_VARS] "bc_sumcheck_msgs"  -- advice, bound by the transcript and the final check
  let bytecodeStar ← hint_witness "bc_star_hint"  -- the bytecode's value at the batched point: checked by the last assert
  -- ---- one transcript over every child's statement and both its claim sets ---- The count, padded to a full rate, then each child's words, padded likewise: a child starts by permuting the full rate the previous one left waiting, which every record carries (PEND_SLOTS) beside its capacity.
  let freshRow ← B.heapBufDyn nChildrenG
  let carriedRow ← B.heapBufDyn nChildrenG
  let seed ← B.stackBuf FS_CELLS
  seed[0] := AGG_SEED_0
  seed[1] := AGG_SEED_1
  seed[2] := AGG_SEED_2
  seed[3] := AGG_SEED_3
  seed[4] := AGG_SEED_4
  let rate ← B.stackBuf 8
  fsPack rate 0 nChildrenG DS_OBSERVE
  for j in [1:4] do
    fsPack rate j 0 DS_OBSERVE
  let absorb ← B.heapBufDyn (← val ((nChildrenG * GEN) ^ PEND_SLOTS))
  for j in [0:FS_CELLS] do
    absorb[GEN ^ j] := seed[j]
  for j in [0:8] do
    absorb[GEN ^ (FS_CELLS + j)] := rate[j]
  for xc in mul_range 1 nChildrenG carrying absorb, childFresh, freshRow, childCarried, carriedRow, childPi do
    let row ← val (absorb * xc ^ PEND_SLOTS)
    let rowCap ← fsLoad row 0 1
    let mut st ← fsPermPending rowCap row FS_CELLS
    let mut rate ← B.stackBuf 8
    let pi ← val (xc * xc)
    let fresh ← val (childFresh * xc ^ DEFER_SIZE)
    freshRow[xc] := fresh
    let carried ← val (childCarried * xc ^ DEFER_STMT_CELLS)
    carriedRow[xc] := carried
    -- The child's words: its statement digest, its fresh claim, its carried claim, then zeros to a full rate; a full rate permutes before the next word.
    for pos in [0:AGG_CHILD_WORDS + AGG_CHILD_PAD] do
      if pos % 4 = 0 ∧ pos ≠ 0 then
        st ← fsPerm st rate 4
        rate ← B.stackBuf 8
      let word : FW ←
        if pos < 2 then fold childPi[GEN ^ pos * pi]
        else if pos - 2 < DEFER_SIZE then fold fresh[GEN ^ (pos - 2)]
        else if pos - 2 - DEFER_SIZE < DEFER_STMT_CELLS then fold carried[GEN ^ (pos - 2 - DEFER_SIZE)]
        else pure 0
      fsPack rate (pos % 4) word DS_OBSERVE
    let nxt : Shifted := ⟨row, PEND_SLOTS⟩
    fsStore nxt 0 1 st
    for j in [0:8] do
      nxt[GEN ^ (FS_CELLS + j)] := rate[j]
  let absorbed ← val (absorb * nChildrenG ^ PEND_SLOTS)
  -- ---- the batching sumcheck (BYTECODE_VARS variables, 2 claims per child) ---- One challenge lam, after a grind whose nonce follows the last full rate: child i's fresh claim takes lam^(2i), its carried one lam^(2i+1). Fresh and carried share one layout (point, then value), so the two differ only in which buffer they come from. Each record holds the child's power of lam^2, then the running value.
  let absorbedCap ← fsLoad absorbed 0 1
  let full ← fsPermPending absorbedCap absorbed FS_CELLS
  let st ← if BATCH_LAM_GRIND_BITS = 0 then pure full else do
      let nonceRate ← B.stackBuf 8
      let st ← fsAbsorbNonce full nonceRate 0 (← val bcMsgs[GEN ^ 0])
      grindCheck st[1] (Shifted.of tabs) BATCH_LAM_GRIND_BITS
      pure st
  let lam := st[0]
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
  -- Returns the sponge's capacity (unused: nothing is drawn after it) and the claim the sumcheck reduces to, at the point it writes to bcPoint.
  let outs ← callN (batchSumcheck BYTECODE_VARS) [st[8], st[9], st[10], st[11], st[12], bcMsgs * GEN ^ BC_LAM_WORDS, bcRunning, bcPoint, tabs] 6
  let bcClaim := outs[5]!
  let bcPoint1 ← B.heapBuf BYTECODE_VARS  -- 1 + bc_point, so an eq factor is one XOR
  for k in [0:BYTECODE_VARS] do
    bcPoint1[GEN ^ k] := 1 + bcPoint[GEN ^ k]
  let bcWsum ← B.heapBufDyn (← val (nChildrenG * GEN))
  bcWsum[GEN ^ 0] := 0
  for xc in mul_range 1 nChildrenG carrying freshRow, carriedRow, bcPoint1, bcChain, bcWsum, lam do
    let fresh ← val freshRow[xc]
    let carried ← val carriedRow[xc]
    -- eq(point, bc_point) of both claims, a factor a variable
    let rk ← val bcPoint1[GEN ^ 0]
    let mut eqFresh ← val (fresh[GEN ^ 0] + rk)
    let mut eqCarried ← val (carried[GEN ^ 0] + rk)
    for k in [1:BYTECODE_VARS] do
      let rk ← val bcPoint1[GEN ^ k]
      eqFresh ← val (eqFresh * (fresh[GEN ^ k] + rk))
      eqCarried ← val (eqCarried * (carried[GEN ^ k] + rk))
    let row ← val (bcChain * xc ^ PAIR_SLOTS)
    let sum ← val (bcWsum[xc] + row[GEN ^ 0] * (eqFresh + lam * eqCarried))
    bcWsum[GEN * xc] := sum
  assert bcClaim == bytecodeStar * bcWsum[nChildrenG]
  for k in [0:BYTECODE_VARS] do
    deferStmt[GEN ^ k] := bcPoint[GEN ^ k]
  deferStmt[GEN ^ DEFER_STMT_BC_VALUE] := bytecodeStar

set_option maxHeartbeats 4000000 in
/-- One node of an aggregation tree: n_raw_lean_xmss leanXMSS signatures, n_raw_lean_sphincs leanSPHINCS signatures and n_children sub-proofs OF THIS SAME BYTECODE. A claim of either scheme is a pubkey and the message it signed, and each signature is verified against the claim in its own coverage slot; a leanXMSS signature carries its own leaf index. It publishes at most one DA digest: that of the blob matrix it checks, or one of its children's, or none.

The declared lists are what the node publishes; the duplicate slots absorb claims a child covers that the set does not declare. The coverage table is one region per scheme, each its declared claims then its own duplicates:

[leanXMSS: declared | dup][leanSPHINCS: declared | dup]

so one range check per write keeps each writer inside its own region: that is what makes the statement's split mean which scheme verified which claim. A slot is four cells, a pubkey and the message that pubkey signed.

Takes nothing: everything is advice from the witness streams, and the node's statement, two words, must equal the public input. -/
guest_fn main : Unit := do
  let counts ← B.stackBuf 8
  hint_witness counts "meta"  -- every count in the exponent
  let nLxG := counts[0]
  let nXdupG := counts[1]
  let nRawXG := counts[2]
  let nLeanSphincsG := counts[3]
  let nSdupG := counts[4]
  let nRawSG := counts[5]
  let nChildrenG := counts[6]
  let nDirectDaG := counts[7]
  assert_gpow nLxG
  assert_gpow nXdupG
  assert_gpow nRawXG
  assert_gpow nLeanSphincsG
  assert_gpow nSdupG
  assert_gpow nRawSG
  assert log nChildrenG < 17
  assert log nDirectDaG < 2
  let lxSlotsG ← val (nLxG * nXdupG)
  let leanSphincsSlotsG ← val (nLeanSphincsG * nSdupG)
  -- The sum of both regions bounds the coverage indices, so it is what has to be a memory address: its log is then below 2^30 and the runtime bounds below mean what they say. An honest node holds its coverage table in memory, so it fits.
  let nTotalG ← val (lxSlotsG * leanSphincsSlotsG)
  assert_gpow nTotalG
  -- The proving environment (the proof system's version and this bytecode) as one digest. It rides the statement rather than the bytecode, so nothing here has to know its own hash; the outer verifier pins it, and every child statement rebuilt below copies it, which is what keeps a whole tree on one bytecode.
  let fsSeed ← B.stackBuf 2
  hint_witness fsSeed "fs_seed"
  let seed0 := fsSeed[0]
  let seed1 := fsSeed[1]
  -- Every HeapBuf's size is computed before the first call (zkDSL.md, where a buffer is reserved).
  let lxTableSize ← val (lxSlotsG ^ 4)
  let leanSphincsTableSize ← val (leanSphincsSlotsG ^ 4)
  let daDigestsSize ← val ((nChildrenG * GEN) ^ 2)
  let childPiSize ← val (nChildrenG * nChildrenG)
  let childFreshSize ← val (nChildrenG ^ DEFER_SIZE)
  let childCarriedSize ← val (nChildrenG ^ DEFER_STMT_CELLS)
  let writtenSize : Shifted := ⟨nChildrenG, 1⟩
  -- ---- the claim lists ----
  let gSquares ← exponentTables.call
  -- One table per scheme: its declared list (strictly sorted, checked by the outer verifier, which holds it) followed by its own duplicate slots. The coverage indices below run over one space: leanXMSS, then leanSPHINCS.
  --
  -- Each list's digest is a plain hash of its claims, 64 bytes a claim, its padding binding its length; the statement carries the two digests side by side.
  let lxTable ← B.heapBufDyn lxTableSize
  let leanSphincsTable ← B.heapBufDyn leanSphincsTableSize
  let (xd0, xd1) ← claimListDigest.call lxTable nLxG
  let (sd0, sd1) ← claimListDigest.call leanSphincsTable nLeanSphincsG
  -- The duplicate slots ride the same tables but outside the hashed prefixes.
  for xd in mul_range 1 nXdupG carrying lxTable, nLxG do
    let dup ← val (lxTable * (nLxG * xd) ^ 4)
    hint_witness dup[0:4] "dup_claims"
  for xd in mul_range 1 nSdupG carrying leanSphincsTable, nLeanSphincsG do
    let dup ← val (leanSphincsTable * (nLeanSphincsG * xd) ^ 4)
    hint_witness dup[0:4] "dup_claims"
  -- ---- coverage ---- Every one of the n_total slots is written exactly once: write-once memory rejects a second write (each writer's marks lie in its own range of counts, and a gap-walked child list never revisits a slot, so two writes to one slot disagree), and the count below rejects a missed one. So every declared claim is covered by a direct check of its own kind or by a verified child. Each writer is confined to its own region.
  let cover ← B.heapBufDyn nTotalG
  let spCover ← val (cover * lxSlotsG)  -- the leanSPHINCS region
  -- byte_bits[g^v] = v, read at a hinted byte's exponent (sp_from_bytes, da_verify).
  let byteBits ← B.heapBuf SP_BYTE_VALUES
  for v in [0:SP_BYTE_VALUES] do
    byteBits[GEN ^ v] := v
  -- The chain indices a leanXMSS chain step hashes after its value, those no other cell holds (`walk`), set once here and carried through the signature loop.
  let lxTags ← B.stackBuf LX_N_TAGS
  for i in [1:LX_V] do
    if arrInt LX_TAG_SLOT i ≠ 0 then
      lxTags[arrInt LX_TAG_SLOT i - 1] := i
  for xi in mul_range 1 nRawXG carrying lxSlotsG, cover, lxTable, lxTags do
    let idx ← hint_witness "raw_index"
    -- The runtime bound is small by `assert_gpow(n_total_g)` above (its log below the memory size). Without it this degenerates to what DEREF alone gives and an index could reach past `cover`, which is the whole bijection. The bound is the leanXMSS region, so a raw leanXMSS signature covers no leanSPHINCS claim.
    assert log idx ≤ log (lxSlotsG * INV_GEN)
    cover[idx] := xi
    verifyLeanXmss (← val (lxTable * idx ^ 4)) lxTags
  for xj in mul_range 1 nRawSG carrying leanSphincsSlotsG, spCover, nRawXG, leanSphincsTable, byteBits do
    let offHint ← hint_witness "sp_raw_index"
    assert log offHint ≤ log (leanSphincsSlotsG * INV_GEN)  -- inside the leanSPHINCS region
    let mark ← val (nRawXG * xj)
    spCover[offHint] := mark
    call verifySigLeanSphincs [leanSphincsTable * offHint ^ 4, byteBits]
  -- ---- data availability ---- One DA digest per child, read off its statement below, then the node's own:
  -- H(root, challenge) of its blob matrix, or zeros without blobs.
  let daDigests ← B.heapBufDyn daDigestsSize
  let ownDa ← val (daDigests * nChildrenG ^ 2)
  vm_if nDirectDaG == GEN then
    let blob ← callN daVerify [byteBits] 3  -- the blob matrix's root, then the challenge
    keccak [blob[0]!, blob[1]!] [blob[2]!, 0] ownDa[0:2]
  else
    ownDa[GEN ^ 0] := 0
    ownDa[GEN ^ 1] := 0
  -- ---- children ----
  let childPi ← B.heapBufDyn childPiSize
  let childFresh ← B.heapBufDyn childFreshSize
  let childCarried ← B.heapBufDyn childCarriedSize
  let written ← B.heapBufDyn (← val writtenSize)  -- loop-carried write count, one per child
  written[GEN ^ 0] := nRawXG * nRawSG
  for xc in mul_range 1 nChildrenG carrying written, lxTable, cover, lxSlotsG, leanSphincsTable, spCover, leanSphincsSlotsG, childCarried, daDigests, seed0, seed1, childPi, gSquares, childFresh do
    let base ← val written[xc]
    -- The child's two list lengths, then its two lists, rebuilt from THIS node's tables through hinted indices: everything hinted there is pinned by the list digests, which the child's statement carries, so a lie about any of it changes the public input its proof has to satisfy.
    let childCounts ← B.stackBuf 2
    hint_witness childCounts "child_meta"  -- n_lean_xmss, n_lean_sphincs
    let nsubXG := childCounts[0]
    let nsubSG := childCounts[1]
    assert_gpow nsubXG
    assert_gpow nsubSG
    let nsubG ← val (nsubXG * nsubSG)
    let (cx0, cx1) ← childClaimListDigest.call lxTable cover base lxSlotsG nsubXG
    let (cs0, cs1) ← childClaimListDigest.call leanSphincsTable spCover (base * nsubXG) leanSphincsSlotsG nsubSG
    let carried ← val (childCarried * xc ^ DEFER_STMT_CELLS)
    hint_witness carried[0:DEFER_STMT_CELLS] "child_defer"
    let childDa ← val (daDigests * xc ^ 2)
    hint_witness childDa[0:2] "child_da"
    let (pi0, pi1) ← statementDigest.call seed0 seed1 cx0 cx1 cs0 cs1 childDa[GEN ^ 0] childDa[GEN ^ 1] carried
    let pi ← val (xc * xc)
    childPi[pi] := pi0
    childPi[GEN * pi] := pi1
    call verifySub [pi0, pi1, seed0, seed1, gSquares, childFresh * xc ^ DEFER_SIZE]
    let count ← val (base * nsubG)
    written[GEN * xc] := count
  assert written[nChildrenG] == nTotalG
  -- The published DA digest: a child's or the node's own, its own if it has blobs.
  let daPick ← hint_witness "da_pick"
  assert log daPick ≤ log (Shifted.of nChildrenG)
  assert (daPick + nChildrenG) * (nDirectDaG + 1) == 0
  let da ← val (daDigests * daPick ^ 2)
  -- ---- this node's own deferred claim ----
  let deferStmt ← B.heapBuf DEFER_STMT_CELLS
  vm_if nChildrenG == 1 then
    -- A leaf has nothing to batch, so it defers the bytecode at the all-zeros point. The value rides a hint and is checked nowhere here: the outer verifier recomputes it and rebuilds the statement, so a lie changes the public input rather than the claim.
    let leafValue ← hint_witness "leaf_defer"
    for k in [0:BYTECODE_VARS] do
      deferStmt[GEN ^ k] := 0
    deferStmt[GEN ^ DEFER_STMT_BC_VALUE] := leafValue
  else
    aggregateClaims.call nChildrenG childPi childFresh childCarried deferStmt (gSquares * GEN ^ WIN_TAB_AT)
  let (own0, own1) ← statementDigest.call seed0 seed1 xd0 xd1 sd0 sd1 da[GEN ^ 0] da[GEN ^ 1] deferStmt
  -- The statement is the public input, m[0] and m[1], each read through its own pointer, g^0 and g^1.
  let m0 ← val (GEN ^ 0)
  assert m0[GEN ^ 0] == own0
  let m1 ← val GEN
  assert m1[GEN ^ 0] == own1

end
end LeanVM.Guest.Program
