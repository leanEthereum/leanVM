/-
  LeanVM.Guest.Program.LeanXmss

  The guest's section "leanXMSS signature verification".
-/

module

public import LeanVM.Guest.Program.WotsC

/-!
# leanXMSS signature verification

The claim's hint, R, the leaf index's windows, the digest's bytes in the exponent and the one-time key's stream are hinted; the cells of every hash are built as `claim_cells` and the section above say. The leaf index e rides the signature's witness, not the claim: his[w] is e >> (LX_WINDOW w), a field's value, each window hinted again in the exponent, range checked and dispatched on by the path (`lx_window`), so the index the keys and the digest hash is the one the path takes. Its bytes, most significant first, are BE32(e): the key pair's at the hashes' byte 30 (cell 1's bits 112 to 128, cell 2's bits 0 to 16) and the digest's tail.
-/

namespace LeanVM.Guest.Program

open LeanVM.Parameters LeanVM.Core LeanVM.Dsl

@[expose] public section

/-- The DIGIT_GROUP chains of byte g of the digest at the digits of its value v, most significant first. Writes into `dsts` the digits' sum folded into `product`, in the exponent, and v folded into `encoded` where the digest's cell g // 16 holds byte g. -/
inline_fn lxGroup (c0 tc : Word) (ja grid vals starts powers : List V) (product encoded : FW) (g v : Nat) (dsts : List V) : Unit := do
  for r in [0:DIGIT_GROUP] do
    wotsChain c0 tc ja grid vals starts (DIGIT_GROUP * g + r) (v / CHAIN_LENGTH ^ (DIGIT_GROUP - 1 - r) % CHAIN_LENGTH) CHAIN_STEPS
  dsts[0] := product * powers[arrInt DIGIT_SUMS v]
  dsts[1] := encoded + (v * 2 ^ (8 * (g % 16)) : Nat)

/-- Window w of the path, whose index bits are b's: node z = LX_WINDOW w + s for s = 1 to LX_WINDOW, its children ordered by bit s - 1 of b. Node z's address words are (z, e >> z): the arm's constant for z and b's bits from s, plus q's cells of the windows above, each pinned by its window's arm. The top node writes the root into the digest input's cells 2 and 3. Pins q's cells of window w, its part of the address words of the nodes below it. -/
inline_fn lxLevels (c0 tt : Word) (nodeTail dg cur sib q : List V) (w b : Nat) : Unit := do
  for s in [1:LX_WINDOW + 1] do
    let z := LX_WINDOW * w + s
    let mut a : FW := adrsWords z (b / 2 ^ s)
    for u in [w + 1:LX_WINDOWS] do
      a ← fold (a + q[4 * u * (u - 1) + z - 1])
    if z = LX_HEIGHT then
      thNode c0 tt a nodeTail cur sib dg z (b / 2 ^ (s - 1) % 2) 2 8
    else
      thNode c0 tt a nodeTail cur sib cur z (b / 2 ^ (s - 1) % 2) (2 * z) 0
  if w ≠ 0 then
    for z in [1:LX_WINDOW * w + 1] do
      q[4 * w * (w - 1) + z - 1] := adrsWords 0 (b * 2 ^ (LX_WINDOW * w - z))

/-- `lx_levels`, writing his[w] as his[w + 1] and b spell it into `dsts`, which the dispatch writes where the hinted his[w] already is. -/
inline_fn lxWindow (c0 tt : Word) (nodeTail dg cur sib q his : List V) (w b : Nat) (dsts : List V) : Unit := do
  lxLevels c0 tt nodeTail dg cur sib q w b
  dsts[0] := his[w + 1] * GEN ^ LX_WINDOW + b

/-- The top window, nothing above it: his[w] is b alone. -/
inline_fn lxTopWindow (c0 tt : Word) (nodeTail dg cur sib q : List V) (w b : Nat) (dsts : List V) : Unit := do
  lxLevels c0 tt nodeTail dg cur sib q w b
  dsts[0] := b

set_option maxHeartbeats 4000000 in
/-- `signer` is the claim cells of one slot of the leanXMSS claim table, written from the claim's hint (`claim_cells`). The run fails unless the signature verifies. -/
inline_fn verifyLeanXmss (signer : Word) : Unit := do
  let h ← B.stackBuf CLAIM_HINT
  hint_witness h "lx_claim"
  -- R's first 16 bytes as a cell, its last four in K.
  let rnd ← B.stackBuf 2
  hint_witness rnd "lx_rand"
  -- The one-time key's stream's last cell: its low limb and the last value's last two bytes, before the padding.
  let edge ← B.stackBuf 2
  hint_witness edge "lx_stream_edge"
  -- The hint's 32-bit words h[0..6] and rnd[1], each the second cell of a slot (`range_row`); the rest in K.
  for k in [3:CLAIM_HINT / 2] do
    assert_in_k h[2 * k] h[2 * k + 1]
  assert_in_k h[CLAIM_HINT - 1] edge[0]
  assert_in_k edge[1] edge[1]
  let first ← B.stackBuf 2
  first[0] := 0
  first[1] := h[0]
  rangeRow h 0 h 1 (← val (Y_TOWER * edge[1]))
  rangeRow h 2 h 3 (← val (0 : Ex))
  rangeRow h 4 first 0 (← val (0 : Ex))
  rangeRow rnd 0 rnd 0 (← val (0 : Ex))
  let his ← B.stackBuf LX_WINDOWS
  hint_witness his "lx_index"
  let windows ← B.stackBuf LX_WINDOWS
  hint_witness windows "lx_windows"
  -- The index's bytes, most significant first, each a window (b3 = e >> 24).
  let b3 := his[3]
  let b2 ← val (his[2] + GEN ^ 8 * Ex.v his[3])
  let b1 ← val (his[1] + GEN ^ 8 * Ex.v his[2])
  let b0 ← val (his[0] + GEN ^ 8 * Ex.v his[1])
  let kp ← val (b1 + GEN ^ 8 * b0)
  let tail ← val (b3 + GEN ^ 8 * b2 + GEN ^ 16 * b1 + GEN ^ 24 * b0 + X32)
  let dg ← B.stackBuf KECCAK_STATE
  dg[4] := LX_FRAME
  dg[8] := CLOSE
  let c0 ← claimCells signer h rnd[1] dg LX_FRAME0 tail
  let nodeTail ← nodeTailRun
  -- The hashes' cells 1: a chain step's (type CHAIN, the key pair's first bytes), the one-time key's, a node's (key pair 0).
  let tc ← val (h[4] + Y_TOWER * (GEN ^ 48 * b3 + GEN ^ 56 * b2))
  let tpk ← val (tc + LX_LEAF_TYPE)
  let tt ← val (h[4] + LX_NODE_TYPE)
  -- The digest Keccak-256(R | P | root | FRAME | M | BE32(e)), one even row, its first 20 bytes the codeword's digits placed in a slot.
  let digest ← B.stackBuf 2
  keccak_row [rnd[0], dg[1], dg[2], dg[3], dg[4], dg[5], dg[6], dg[7], dg[8]] digest (place := 0)
  -- The codeword: its digits a byte at a time, each byte hinted in the exponent, range checked and dispatched on, the arm walking its chains' remaining steps; the digits' sum must be the target, and the bytes the digest's.
  let groups ← B.stackBuf (V_CHAINS / DIGIT_GROUP)
  hint_witness groups "lx_digits"
  -- Every chain's start, a slot each, in one entry, so that every signature pops as much. The start of a chain at the top digit is its end.
  let starts ← B.stackBuf (2 * V_CHAINS)
  hint_witness starts "wots_chain"
  -- The one-time key's stream from cell GRID_AT: zero, hinted from GRID0, the last one from its edge and the padding's first byte.
  let grid ← B.stackBuf (LX_LAST - GRID_AT + 1)
  grid[0] := 0
  hint_witness grid[1:LX_LAST - GRID_AT] "lx_stream"
  grid[LX_LAST - GRID_AT] := edge[0] + Y_TOWER * (edge[1] + GEN ^ 16)
  let vals ← B.stackBuf 4
  for g in [0:V_CHAINS / DIGIT_GROUP] do
    assert log groups[g] < DIGIT_GROUPS
  let powers ← B.stackBuf (DIGIT_GROUP * CHAIN_STEPS + 1)
  for s in [0:DIGIT_GROUP * CHAIN_STEPS + 1] do
    powers[s] := GEN ^ s
  let ja ← B.stackBuf CHAIN_STEPS
  stepWords ja kp CHAIN_STEPS
  let mut digitProduct : FW := 1
  let mut encodedLo : FW := 0
  let mut encodedHi : FW := 0
  for g in [0:16] do
    vm_match log groups[g] into sums = [_, _]
      for v < DIGIT_GROUPS =>
        lxGroup c0 tc ja grid vals starts powers digitProduct encodedLo g v sums
    digitProduct := sums[0]
    encodedLo := sums[1]
  noChain
  for g in [16:V_CHAINS / DIGIT_GROUP] do
    vm_match log groups[g] into sums = [_, _]
      for v < DIGIT_GROUPS =>
        lxGroup c0 tc ja grid vals starts powers digitProduct encodedHi g v sums
    digitProduct := sums[0]
    encodedHi := sums[1]
  digest[0] := encodedLo
  digest[1] := encodedHi
  assert digitProduct == GEN ^ LX_TARGET_SUM
  -- The one-time public key, Th(P, (WOTS_PK, e, 0, 0), ends), WOTS_BLOCKS rows (`stream_hash`): node 0.
  let cur ← B.stackBuf (2 * LX_HEIGHT)
  let states ← B.stackBuf (KECCAK_STATE * (WOTS_BLOCKS - 1))
  streamHash c0 tpk kp vals grid states cur LX_LAST WOTS_BLOCKS
  -- The path, a window at a time, over the hinted siblings. q holds each window's part of the address words of the nodes below it, window u's for nodes 1 to LX_WINDOW u from 4 u (u - 1), hinted and pinned by its arm.
  let sib ← B.stackBuf (2 * LX_HEIGHT)
  hint_witness sib "lx_sibs"
  let q ← B.stackBuf (4 * LX_WINDOWS * (LX_WINDOWS - 1))
  hint_witness q "lx_q"
  for w in [0:LX_WINDOWS] do
    assert log windows[w] < LX_WINDOW_ARMS
    vm_match log windows[w] into hisW = [his[w]]
      for b < LX_WINDOW_ARMS =>
        if w + 1 = LX_WINDOWS then lxTopWindow c0 tt nodeTail dg cur sib q w b hisW
        else lxWindow c0 tt nodeTail dg cur sib q his w b hisW

end
end LeanVM.Guest.Program
