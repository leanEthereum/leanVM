/-
  LeanVM.Guest.Program.LeanPcsClaim

  The guest's section "leanPCS: the claim's bytes".
-/

module

public import LeanVM.Guest.Program.WotsC
public import LeanVM.Guest.Program.StatementsAndClaimLists

/-!
# leanPCS: the claim's bytes

A claim's bytes c are VERSION, n, the root (40 bytes), then n + 2 elements of E (ood, the point, the value), an element 24 bytes big-endian: c2, c1, c0. c is L = 90 + 24 n bytes, 16 a cell, its lane i the bytes 8 i to 8 i + 8. Element j starts at byte 42 + 24 j, byte 2 of lane 5 + 3 j, so it is four pieces: P, its bytes 0..6, at bytes 2..8 of that lane; Q and R, its bytes 6..14 and 14..22, the next two lanes; S, its bytes 22..24, at bytes 0..2 of the fourth. The last lane, 11 + 3 n, holds the value's S: what a hash appends goes at its byte 2. Every byte is a hinted window in the exponent, range checked and read through the window table (`byte_value`), and each hinted word is asserted equal to what its bytes rebuild. GEN ^ 8 is x^8: it moves a K value one byte up inside its limb.

A claim's hash and a statement's hash absorb their whole blocks in a run-time chain, a pair of blocks a loop frame (`pcs_absorb`), and then what is left in a tail: one whole block if their count is odd, then the last block. The tail is specialized on `sel` = j + 9 odd, `odd` the parity of the count of whole blocks and j the last cell of the message within the last block. Cells are read up to cell j only, and the padding is data the guest writes.
-/

namespace LeanVM.Guest.Program

open LeanVM.Parameters LeanVM.Core LeanVM.Dsl

@[expose] public section

/-- Keccak-f over the first `blocks` whole blocks, one at least, of the message cells `msg`, cell i its bytes 16 i to 16 i + 16, with no padding added: block k reads the nine cells from 17 k / 2 in the layout of its parity, XORed into the state the block before it wrote. Returns the last state, written in the odd layout if `last` is 1, where its first three cells are lanes 0 to 4, else in the even one. -/
inline_fn spongeBlocks (msg : List V) (blocks last : Nat) : List V := do
  let mut st : List V := []
  for k in [0:blocks] do
    let at_ := 17 * k / 2
    let nxt ← B.stackBuf KECCAK_STATE
    let out := if k + 1 = blocks then last else (k + 1) % 2
    if k = 0 then
      keccak_row msg[0:9] nxt (out_odd := out) (state := 1)
    else
      let tail ← B.stackBuf 4
      for j in [0:4] do
        tail[j] := st[4 + j] + msg[at_ + 4 + j]
      keccak_row [st[0] + msg[at_], st[1] + msg[at_ + 1], st[2] + msg[at_ + 2], st[3] + msg[at_ + 3], tail[0], tail[1], tail[2], tail[3], st[8] + msg[at_ + 8]] nxt (cap := st[9:13]) (odd := k % 2) (out_odd := out) (state := 1)
    st := nxt
  return st

/-- Two blocks, the 17 cells at `blk`, absorbed from the state at `st` into the next record. Returns nothing. -/
guest_fn pcsAbsorbPair (blk st : Word) : Unit := do
  let nxt : Shifted := ⟨st, KECCAK_STATE⟩
  keccak_cells blk[0:17] nxt[0:KECCAK_STATE] (state := st[0:KECCAK_STATE]) (final := false)

/-- The state after log(pairs_g) pairs of blocks of the message cells at `msg`, from the zero state. Returns a pointer to that state and one to the cells after those blocks. -/
guest_fn pcsAbsorb (msg pairsG : Word) : Ex × Ex := do
  assert log pairsG < PCS_MAX_BLOCK_PAIRS + 1
  let chain ← B.heapBuf PCS_CHAIN_CELLS
  zeroState chain
  for xq in mul_range 1 pairsG carrying msg, chain do
    pcsAbsorbPair.call (msg * xq ^ 17) (chain * xq ^ KECCAK_STATE)
  return (chain * pairsG ^ KECCAK_STATE, msg * pairsG ^ 17)

/-- The last block: the state's rate cells `st`, a pointer to them after an even count of whole blocks and the frame run the block before wrote after an odd one, plus the message cells 0 to j at `blk`, with `pad` added to cell j and the padding's last byte, 0x80 at byte 135 of the block, to cell 8. Returns the block's nine cells. -/
inline_fn pcsLastBlock (st : Sponge) (blk : Shifted) (j : Nat) (pad : Word) : List V := do
  let out ← B.stackBuf 9
  for i in [0:9] do
    let (cell, odd) ← match st with
      | .ptr p => do pure (← val p[GEN ^ i], 0)
      | .state s => pure (s[i], 1)
    let mut v : Word := cell
    if i / (j + 1) = 0 then
      v ← val (v + blk[GEN ^ i])
    if i = j then
      v ← val (v + pad)
    if i = 8 then
      v ← val (v + (2 ^ (63 + 64 * odd) : Nat))
    out[i] := v
  return out

/-- The digests of the two Keccak-256 hashes whose whole block pairs are absorbed in the state at `st`, with `blk` the message cells after them: `pad0` and `pad1` are what each adds to the message's last cell, the counter byte and 0x01. Returns the first's two cells and the second's first. -/
guest_fn pcsKeccakTail (sel : Nat) (st blk pad0 pad1 : Word) : Word × Word × Word := do
  let j := sel % 9
  let odd := sel / 9
  let d0 ← B.stackBuf 2
  let d1 ← B.stackBuf 2
  if odd = 0 then
    let x0 ← pcsLastBlock (.ptr st) (Shifted.of blk) j pad0
    let x1 ← pcsLastBlock (.ptr st) (Shifted.of blk) j pad1
    keccak_row x0 d0 (cap := st[9:13]) (two := 1)
    keccak_row x1 d1 (cap := st[9:13]) (two := 1)
  else
    let prev ← B.stackBuf KECCAK_STATE
    keccak_row [st[GEN ^ 0] + blk[GEN ^ 0], st[GEN] + blk[GEN], st[GEN ^ 2] + blk[GEN ^ 2], st[GEN ^ 3] + blk[GEN ^ 3], st[GEN ^ 4] + blk[GEN ^ 4], st[GEN ^ 5] + blk[GEN ^ 5], st[GEN ^ 6] + blk[GEN ^ 6], st[GEN ^ 7] + blk[GEN ^ 7], st[GEN ^ 8] + blk[GEN ^ 8]] prev (cap := st[9:13]) (out_odd := 1) (state := 1)
    let x0 ← pcsLastBlock (.state prev) ⟨blk, 8⟩ j pad0
    let x1 ← pcsLastBlock (.state prev) ⟨blk, 8⟩ j pad1
    keccak_row x0 d0 (cap := prev[9:13]) (odd := 1) (two := 1)
    keccak_row x1 d1 (cap := prev[9:13]) (odd := 1) (two := 1)
  return (d0[0], d0[1], d1[0])

/-- SHAKE256 of the message whose whole block pairs are absorbed in the state at `st`, with `blk` the message cells after them and `pad` the padding's first byte, added to the message's last cell. Returns the first three cells of its state. -/
guest_fn pcsShakeTail (sel : Nat) (st blk pad : Word) : Word × Word × Word := do
  let j := sel % 9
  let odd := sel / 9
  let out ← B.stackBuf KECCAK_STATE
  if odd = 0 then
    let x ← pcsLastBlock (.ptr st) (Shifted.of blk) j pad
    keccak_row x out (cap := st[9:13]) (state := 1)
  else
    let prev ← B.stackBuf KECCAK_STATE
    keccak_row [st[GEN ^ 0] + blk[GEN ^ 0], st[GEN] + blk[GEN], st[GEN ^ 2] + blk[GEN ^ 2], st[GEN ^ 3] + blk[GEN ^ 3], st[GEN ^ 4] + blk[GEN ^ 4], st[GEN ^ 5] + blk[GEN ^ 5], st[GEN ^ 6] + blk[GEN ^ 6], st[GEN ^ 7] + blk[GEN ^ 7], st[GEN ^ 8] + blk[GEN ^ 8]] prev (cap := st[9:13]) (out_odd := 1) (state := 1)
    let x ← pcsLastBlock (.state prev) ⟨blk, 8⟩ j pad
    keccak_row x out (cap := prev[9:13]) (odd := 1) (state := 1)
  return (out[0], out[1], out[2])

/-- The two Keccak-256 hashes (`pcs_keccak_tail`) of the message cells at `msg`, whose whole blocks are 2 log(pairs_g) and the parity in `sel`. Returns the first's two cells and the second's first. -/
guest_fn pcsKeccak (msg pairsG sel pad0 pad1 : Word) : Word × Word × Word := do
  let (st, blk) ← pcsAbsorb.call msg pairsG
  assert log sel < PCS_TAILS
  let (d0, d1, d2) ← vm_dispatch log sel with s < PCS_TAILS => pcsKeccakTail s (st, blk, pad0, pad1)
  return (d0, d1, d2)

/-- SHAKE256 (`pcs_shake_tail`) of the message cells at `msg`, as `pcs_keccak`. Returns the first three cells of its state. -/
guest_fn pcsShake (msg pairsG sel pad : Word) : Word × Word × Word := do
  let (st, blk) ← pcsAbsorb.call msg pairsG
  assert log sel < PCS_TAILS
  let (s0, s1, s2) ← vm_dispatch log sel with s < PCS_TAILS => pcsShakeTail s (st, blk, pad)
  return (s0, s1, s2)

/-- `byte_value` as an expression: the byte hinted in the exponent is range checked here, and the window table's entry is read where the expression is lowered, so a store of it reads the entry into its cell. -/
inline_fn byteRead named "byte_value" (tabs e : Word) : Ex := do
  assert log e < BYTE_VALUES
  return tabs[e]

/-- A lane `x`, asserted in K, and its pieces by bytes. Returns (x, bytes 0..3, 3..8, 0..6, 6..8). -/
guest_fn pcsLane (tabs x : Word) : Word × Word × Ex × Word × Word := do
  let w ← B.stackBuf 8
  B.hintWindowsExp w x 0 8 8 0  -- advice, pinned by the range checks and the rebuilt lane
  let lo3 ← val (Ex.act (byteValue tabs w[0]) + Ex.act (byteValue tabs w[1]) * GEN ^ 8 + Ex.act (byteValue tabs w[2]) * GEN ^ 16)
  let mid ← val (Ex.act (byteValue tabs w[3]) + Ex.act (byteValue tabs w[4]) * GEN ^ 8 + Ex.act (byteValue tabs w[5]) * GEN ^ 16)
  let top ← val (Ex.act (byteValue tabs w[6]) + Ex.act (byteValue tabs w[7]) * GEN ^ 8)
  let lo6 ← val (lo3 + mid * GEN ^ 24)
  let lane ← val (lo6 + top * GEN ^ 48)
  assert lane == x
  return (lane, lo3, mid + top * GEN ^ 24, lo6, top)

/-- The K value `x`, asserted in K, with its 8 bytes reversed. Returns the reversed value. -/
guest_fn pcsReverse (tabs x : Word) : Word := do
  let w ← B.stackBuf 8
  B.hintWindowsExp w x 0 8 8 0  -- advice, pinned by the range checks and the rebuilt value
  let b ← B.stackBuf 8
  for i in [0:8] do
    b[i] := (← byteRead tabs w[i])
  let mut forward : Word := b[7]
  let mut back : Word := b[0]
  for i in [1:8] do
    forward ← val (forward * GEN ^ 8 + b[7 - i])
    back ← val (back * GEN ^ 8 + b[i])
  assert forward == x
  return back

/-- The limb of `x` from bit `start`, by its bytes b0..b7, least significant first. Returns the limb, its top six bytes reversed (b7 first) and its low two reversed (b1 first). -/
inline_fn pcsLimb (tabs x : Word) (start : Nat) : Word × Word × Word := do
  let w ← B.stackBuf 8
  B.hintWindowsExp w x start 8 8 0  -- advice, pinned by the range checks and, in `pcs_element`, the rebuilt word
  let b ← B.stackBuf 8
  for i in [0:8] do
    b[i] := (← byteRead tabs w[i])
  let mut limb : Word := b[7]
  for i in [1:8] do
    limb ← val (limb * GEN ^ 8 + b[7 - i])
  let mut head : Word := b[2]
  for i in [3:8] do
    head ← val (head * GEN ^ 8 + b[i])
  return (limb, head, ← val (b[0] * GEN ^ 8 + b[1]))

/-- The element `x` of E as the pieces (P, Q, R, S) of its 24 big-endian bytes, `x` asserted equal to what they rebuild. Returns the four pieces. -/
guest_fn pcsElement (tabs x : Word) : Ex × Ex × Ex × Word := do
  let (limb0, head0, tail0) ← pcsLimb tabs x 0
  let (limb1, head1, tail1) ← pcsLimb tabs x 64
  let (limb2, head2, tail2) ← pcsLimb tabs x 128
  assert limb0 + Y_TOWER * limb1 + Y_SQ * limb2 == x
  return (head2 * GEN ^ 16, tail2 + head1 * GEN ^ 16, tail1 + head0 * GEN ^ 16, tail0)

/-- Elements 2 m and 2 m + 1, hinted into el[0..2], and the claim's cells 2 + 3 m to 4 + 3 m, `cells` being the claim's buffer moved 3 m cells. carry[0] holds the low lane of cell 2 + 3 m and the S before it, and carry[1] receives the same for the next pair. Returns nothing. -/
guest_fn pcsPair (tabs el cells carry : Word) : Unit := do
  let x ← hint_witness "pcs_elem"  -- advice, pinned by the claim's hashes over the cells it fills
  el[GEN ^ 0] := x
  let (p, q, r, s) ← pcsElement.call tabs x
  let xNext ← hint_witness "pcs_elem"
  el[GEN] := xNext
  let (pNext, qNext, rNext, sNext) ← pcsElement.call tabs xNext
  cells[GEN ^ 2] := carry[GEN ^ 0] + Y_TOWER * p
  cells[GEN ^ 3] := q + Y_TOWER * r
  cells[GEN ^ 4] := s + pNext + Y_TOWER * qNext
  carry[GEN] := rNext + Y_TOWER * sNext

/-- What the hashes of a claim of n variables need: the elements' pairs, n's parity, g to the last claim cell, the block pairs and tail of the Keccak-256 hashes and of SHAKE256, and what each adds to the last claim cell. The claim is (11 + 3 n) / 2 + 1 cells, and the Keccak-256 input has the tag's two cells before them. Returns them in that order. -/
inline_fn pcsClaimShape (n : Nat) : Ex × Nat × Ex × Ex × Ex × Ex × Ex × Nat × Nat × Nat := do
  let last := (11 + 3 * n) / 2
  let whole := (122 + 24 * n) / 136  -- the whole blocks of the tag and the claim
  let shake := (90 + 24 * n) / 136  -- those of the claim
  -- The byte after the claim is byte `off` of its last cell.
  let off := 10 - 8 * (n % 2)
  let j := 2 + last - 17 * whole / 2
  let shakeJ := last - 17 * shake / 2
  return (GEN ^ (n / 2 + 1), n % 2, GEN ^ last, GEN ^ (whole / 2), GEN ^ (j + 9 * (whole % 2)), GEN ^ (shake / 2), GEN ^ (shakeJ + 9 * (shake % 2)), 2 ^ (8 * off + 8), 2 ^ (8 * off) + 2 ^ (8 * off + 8), 31 * 2 ^ (8 * off))

/-- For odd n, the value is the element after the pairs: hinted into el_value[0], the record's value cell, it completes the claim's last three cells, at at[0], at[1] and at[2], from the carry the pairs left. Returns nothing. -/
guest_fn pcsOddValue (tabs elValue carry at_ : Word) : Unit := do
  let x ← hint_witness "pcs_elem"  -- advice, pinned by the claim's hashes over the cells it fills
  elValue[GEN ^ 0] := x
  let (p, q, r, s) ← pcsElement.call tabs x
  at_[GEN ^ 0] := carry[GEN ^ 0] + Y_TOWER * p
  at_[GEN] := q + Y_TOWER * r
  at_[GEN ^ 2] := s

/-- Coordinate log(b) of the out-of-domain point: the last 24 bytes, big-endian, of the Keccak-256 of the OOD tag, the version, n, the root and the byte log(b). c0, c1 and c2 are the input's first cells, root_end the root's last five bytes. Returns the coordinate. -/
guest_fn pcsOodCoordinate (tabs c0 c1 c2 rootEnd b : Word) : Ex := do
  let d ← B.stackBuf 2
  keccak [c0, c1] [c2, rootEnd + tabs[b] * GEN ^ 40] d (len := PCS_OOD_LEN)
  let (_l0, l1) ← splitLimbs d[0]
  let (l2, l3) ← splitLimbs d[1]
  return Ex.act (pcsReverse.call tabs l3) + Y_TOWER * Ex.act (pcsReverse.call tabs l2) + Y_SQ * Ex.act (pcsReverse.call tabs l1)

set_option maxHeartbeats 4000000 in
/-- Reads a claim of n variables, nsel = g^(n - PCS_MIN_VARIABLES), which the caller has checked: log(nsel) < PCS_N_SIZES. `tabs` is the window table. Writes to `out`, PCS_CLAIM_REC cells: the root's five lanes, ood, the value, the transcript seed (the five lanes of the claim's SHAKE256-320, two a cell) and the claim hash's five lanes; the point's n coordinates to `point` and the out-of-domain point's to `oodp`. Returns nothing. -/
guest_fn pcsClaim (nsel tabs point oodp out : Word) : Unit := do
  let el ← B.heapBuf PCS_ELEMS_CAP
  -- The claim tag, then the claim's cells, cell i its bytes 16 i to 16 i + 16.
  let msg ← B.heapBuf PCS_MSG_CELLS
  msg[GEN ^ 0] := PCS_CLAIM_TAG_0
  msg[GEN] := PCS_CLAIM_TAG_1
  let cells : Shifted := ⟨msg, 2⟩
  let carry ← B.heapBuf (PCS_PAIRS_CAP + 1)
  assert log nsel < PCS_N_SIZES
  let root ← B.stackBuf 5
  hint_witness root "pcs_root"  -- advice, pinned by the claim's hashes
  -- The root's bytes at its three alignments: lanes, the claim's (from byte 2) and the OOD input's (from byte 13).
  let lo3 ← B.stackBuf 5
  let hi5 ← B.stackBuf 5
  let lo6 ← B.stackBuf 5
  let hi2 ← B.stackBuf 5
  for i in [0:5] do
    let (lane, a, b, c, d) ← pcsLane.call tabs root[i]
    out[GEN ^ i] := lane
    lo3[i] := a
    hi5[i] := b
    lo6[i] := c
    hi2[i] := d
  let size ← B.stackBuf 1
  size[0] := nsel * GEN ^ PCS_MIN_VARIABLES
  let ng := size[0]
  let nValue ← val tabs[ng]
  cells[GEN ^ 0] := PCS_VERSION + nValue * GEN ^ 8 + lo6[0] * GEN ^ 16 + Y_TOWER * (hi2[0] + lo6[1] * GEN ^ 16)
  cells[GEN] := hi2[1] + lo6[2] * GEN ^ 16 + Y_TOWER * (hi2[2] + lo6[3] * GEN ^ 16)
  carry[GEN ^ 0] := hi2[3] + lo6[4] * GEN ^ 16 + Y_TOWER * hi2[4]
  -- Arms that are all inlined calls: the Keccak constants are set above them. An arm writes the constants into their cells, then makes each g-power and copies it into its cell.
  B.keccakConsts true
  vm_match log nsel into sh = [_, _, _, _, _, _, _, _, _, _] for i < PCS_N_SIZES =>
    let (pairsG, odd, endG, kpairsG, ksel, spairsG, ssel, pad0, pad1, shakePad) ← pcsClaimShape (i + PCS_MIN_VARIABLES)
    sh[1] := odd
    sh[7] := pad0
    sh[8] := pad1
    sh[9] := shakePad
    sh[0] := Ex.act (val pairsG)
    sh[2] := Ex.act (val endG)
    sh[3] := Ex.act (val kpairsG)
    sh[4] := Ex.act (val ksel)
    sh[5] := Ex.act (val spairsG)
    sh[6] := Ex.act (val ssel)
  let pairsG := sh[0]
  let odd := sh[1]
  let endG := sh[2]
  let kpairsG := sh[3]
  let ksel := sh[4]
  let spairsG := sh[5]
  let ssel := sh[6]
  let pad0 := sh[7]
  let pad1 := sh[8]
  let shakePad := sh[9]
  assert log pairsG < PCS_PAIRS_CAP + 1
  for m in mul_range 1 pairsG carrying tabs, el, cells, carry do
    let m2 ← val (m * m)
    pcsPair.call tabs (el * m2) (cells * m2 * m) (carry * m)
  -- The claim's last three cells, at[2] the last one. Each branch stores the value to out[6]: for odd n it is hinted there, for even n it is el[n + 1].
  let lastCarry ← val (carry * pairsG)
  let at_ ← val (msg * endG)
  vm_if odd == 1 then
    pcsOddValue.call tabs (out * GEN ^ 6) lastCarry at_
  else
    at_[GEN ^ 2] := lastCarry[GEN ^ 0]
    out[GEN ^ 6] := el[ng * GEN]
  let (h01, h23, h45) ← pcsKeccak.call msg kpairsG ksel pad0 pad1
  let (s01, s23, s45) ← pcsShake.call cells spairsG ssel shakePad
  out[GEN ^ 5] := el[GEN ^ 0]
  let (s4, _s5) ← splitLimbs s45
  out[GEN ^ 7] := s01
  out[GEN ^ 8] := s23
  out[GEN ^ 9] := s4
  let (h0, h1) ← splitLimbs h01
  let (h2, h3) ← splitLimbs h23
  let (h4, _h5) ← splitLimbs h45
  out[GEN ^ 10] := h0
  out[GEN ^ 11] := h1
  out[GEN ^ 12] := h2
  out[GEN ^ 13] := h3
  out[GEN ^ 14] := h4
  let c0 ← val (PCS_OOD_HEAD + Y_TOWER * (nValue * GEN ^ 32 + lo3[0] * GEN ^ 40))
  let c1 ← val (hi5[0] + lo3[1] * GEN ^ 40 + Y_TOWER * (hi5[1] + lo3[2] * GEN ^ 40))
  let c2 ← val (hi5[2] + lo3[3] * GEN ^ 40 + Y_TOWER * (hi5[3] + lo3[4] * GEN ^ 40))
  let rootEnd := hi5[4]
  for b in mul_range 1 ng carrying point, el, oodp, tabs, c0, c1, c2, rootEnd do
    let coordinate ← val el[b * GEN]
    point[b] := coordinate
    let oodCoordinate ← pcsOodCoordinate.call tabs c0 c1 c2 rootEnd b
    oodp[b] := oodCoordinate

/-- cells[i] = the lanes 2 i and 2 i + 1 as one cell, for i < log(n_g). Returns nothing. -/
guest_fn pcsPack (lanes cells nG : Word) : Unit := do
  for i in mul_range 1 nG carrying cells, lanes do
    let packed ← val (lanes[(i * i : Ex)] + Y_TOWER * lanes[(i * i * GEN : Ex)])
    cells[i] := packed

/-- What the hashes of a statement of k claims need: g to its whole cells of hashes, k's parity, g to the last lane, the block pairs and tail of its two Keccak-256 hashes, and what each adds to the cell after the whole cells: the counter byte and 0x01, at byte 8 when the last lane is alone in that cell. Returns them in that order. -/
inline_fn pcsStatementShape (k : Nat) : Ex × Nat × Ex × Ex × Ex × Nat × Nat := do
  let half := 5 * k / 2
  let whole := (32 + 40 * k) / 136
  let off := 8 * (k % 2)
  let j := 2 + half - 17 * whole / 2
  return (GEN ^ half, k % 2, GEN ^ (5 * k - 1), GEN ^ (whole / 2), GEN ^ (j + 9 * (whole % 2)), 2 ^ (8 * off + 8), 2 ^ (8 * off) + 2 ^ (8 * off + 8))

/-- The statement of k claims, ksel = g^(k - 1), from `hl`, the five lanes of each claim hash in order (K values): the two Keccak-256 hashes of the statement tag, the 40 k bytes and a counter byte, its five lanes written to slot[0..3] two a cell. Returns nothing. -/
guest_fn pcsStatement (hl slot ksel : Word) : Unit := do
  assert log ksel < PCS_MAX_CLAIMS
  -- Arms that are all inlined calls, as in `pcs_claim`.
  B.keccakConsts true
  vm_match log ksel into sh = [_, _, _, _, _, _, _] for i < PCS_MAX_CLAIMS =>
    let (halfG, odd, laneG, pairsG, sel, pad0, pad1) ← pcsStatementShape (i + 1)
    sh[1] := odd
    sh[5] := pad0
    sh[6] := pad1
    sh[0] := Ex.act (val halfG)
    sh[2] := Ex.act (val laneG)
    sh[3] := Ex.act (val pairsG)
    sh[4] := Ex.act (val sel)
  let halfG := sh[0]
  let odd := sh[1]
  let laneG := sh[2]
  let pairsG := sh[3]
  let sel := sh[4]
  let pad0 := sh[5]
  let pad1 := sh[6]
  -- The tag, the whole cells of the hashes, then the last lane, alone in its cell when k is odd, else a zero cell.
  let msg ← B.heapBuf (PCS_STMT_CELLS + 3)
  msg[GEN ^ 0] := PCS_STATEMENT_TAG_0
  msg[GEN] := PCS_STATEMENT_TAG_1
  assert log halfG < PCS_STMT_CELLS + 1
  pcsPack.call hl (msg * GEN ^ 2) halfG
  let tail ← val (msg * halfG)
  vm_if odd == 1 then
    tail[GEN ^ 2] := hl[laneG]
  else
    tail[GEN ^ 2] := 0
  let (d01, d23, d45) ← pcsKeccak.call msg pairsG sel pad0 pad1
  let (l4, _l5) ← splitLimbs d45
  slot[GEN ^ 0] := d01
  slot[GEN] := d23
  slot[GEN ^ 2] := l4

end
end LeanVM.Guest.Program
