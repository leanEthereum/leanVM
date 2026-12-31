/-
  LeanVM.Guest.Program.LeanSphincs

  The guest's section "leanSPHINCS signature verification".
-/

module

public import LeanVM.Guest.Program.LeanXmss

/-!
# leanSPHINCS signature verification

One KECCAK row a hash, as leanXMSS's. The message digest H_msg is one even row over the claim's cells (`claim_cells`), its 32 bytes written as two cells. Its bits name each FORS leaf and the hypertree's index: each window of them is hinted in the exponent and dispatched on, the arm hashing its levels, and its bits folded into the digest's cells where H_msg's output holds them; the bits no window reads are hinted in K, below their width. A FORS tree is its leaf, over the hinted secret, then its nodes over the hinted siblings; its top node writes its root into the FORS key's stream. Each layer's key signs the word the hash below writes (the FORS key or the root below): the encoding reads it with the hinted counter's four bytes, its digits are dispatched one at a time (`sp_digit`), the key's rows follow, the last one its leaf, then its tree's path. The index's parts each address needs are hinted, each pinned by the arm of its window: the bottom and middle leaves, and per top window its part of the bottom tree, of the middle tree (the top leaf), and of the top key pair, big endian where the addresses hold them.
-/

namespace LeanVM.Guest.Program

open LeanVM.Parameters LeanVM.Core LeanVM.Dsl

@[expose] public section

/-- The bits digest cell q holds of FORS leaf ch's half w (0 the low one) at value k, a constant. A leaf's bits run most significant first from digest bit SP_FORS_HEIGHT ch (base_2b), so the half's lowest is digest bit p and the others below it: in p's byte from bit 7 - p % 8 up, then in the byte before from bit 0 up. -/
def spMdBits (ch w k q : Nat) : Nat :=
  let p := SP_FORS_HEIGHT * ch + SP_FORS_HEIGHT - 1 - SP_FORS_HALF * w
  let n := p % 8 + 1
  if n / SP_FORS_HALF ≠ 0 then
    if p / SP_CELL_BITS = q then k * 2 ^ (8 * (p / 8 % 16) + 7 - p % 8) else 0
  else
    let v := if p / SP_CELL_BITS = q then k % 2 ^ n * 2 ^ (8 * (p / 8 % 16) + 7 - p % 8) else 0
    if (p / 8 - 1) / 16 = q then v + k / 2 ^ n * 2 ^ (8 * ((p / 8 - 1) % 16)) else v

/-- FORS tree ch's leaf and its nodes 1 to SP_FORS_HALF (`sp_fors_low`), node z's children ordered by bit z - 1 of b, the leaf index's low half. Node z's address words are (z, (ch, index) >> z): the arm's constant for z, ch and b, plus kp and fq[z], the high half's, which its arm pins. -/
inline_fn spForsLowNodes (c0 tf kp one close : Word) (sec cur sib fq : List V) (ch b : Nat) : Unit := do
  for z in [0:SP_FORS_HALF + 1] do
    let a ← val (kp + fq[z] + adrsCell z (ch * 2 ^ (SP_FORS_HEIGHT - z) + b / 2 ^ z))
    if z = 0 then
      thValue c0 tf a sec[0] one close cur[0:1] 0
    else
      thNode c0 tf a one close cur sib cur[z:z + 1] z (b / 2 ^ (z - 1) % 2) 0

/-- FORS tree ch's leaf, over its hinted secret, and its low nodes (`spForsLowNodes`). Writes into `dsts` acc with b's bits, digest cell q's. -/
inline_fn spForsLow (c0 tf kp one close : Word) (sec cur sib fq : List V) (acc : FW) (ch b q : Nat) (dsts : List V) : Unit := do
  spForsLowNodes c0 tf kp one close sec cur sib fq ch b
  dsts[0] := acc + spMdBits ch 0 b q

/-- `sp_fors_low` for a half across digest cells q and q + 1: writes both accumulators into `dsts`. -/
inline_fn spForsLow2 (c0 tf kp one close : Word) (sec cur sib fq : List V) (acc accNext : FW) (ch b q : Nat) (dsts : List V) : Unit := do
  spForsLowNodes c0 tf kp one close sec cur sib fq ch b
  dsts[0] := acc + spMdBits ch 0 b q
  dsts[1] := accNext + spMdBits ch 0 b (q + 1)

/-- FORS tree ch's nodes from SP_FORS_HALF + 1 up, ordered by the bits of hb, the leaf index's high half, their address words kp and the arm's constants. The top node writes the root, the FORS key's input value ch: the word `stream_at ch` of the key's stream `roots`, two words when a block boundary cuts it. Pins fq, the high half's part of the low nodes' address words, and writes into `dsts` acc with its bits. -/
inline_fn spForsHigh (c0 tf kp one close : Word) (cur sib fq roots : List V) (acc : FW) (ch hb q : Nat) (dsts : List V) : Unit := do
  for z in [0:SP_FORS_HALF + 1] do
    fq[z] := adrsWords 0 (hb * 2 ^ (SP_FORS_HALF - z))
  for z in [SP_FORS_HALF + 1:SP_FORS_HEIGHT + 1] do
    let a ← val (kp + adrsWords z (ch * 2 ^ (SP_FORS_HEIGHT - z) + hb / 2 ^ (z - SP_FORS_HALF)))
    let bit := hb / 2 ^ (z - 1 - SP_FORS_HALF) % 2
    if z = SP_FORS_HEIGHT then
      let cut := streamCut ch
      let here := streamAt ch
      let words := if cut = 0 then 1 else 2
      thNode c0 tf a one close cur sib roots[here:here + words] z bit cut
    else
      thNode c0 tf a one close cur sib cur[z:z + 1] z bit 0
  dsts[0] := acc + spMdBits ch 1 hb q

/-- FORS tree ch, its leaf index's two halves dispatched in turn, over its hinted secret and siblings, a word each. The leaf's bits are digest cell acc's, the low half's reaching into acc_next's for one tree a cell. Returns both accumulators. -/
inline_fn spForsTree (c0 tf kp one close : Word) (fw roots : List V) (acc accNext : FW) (ch : Nat) : FW × FW := do
  let sec ← B.stackBuf 1
  hint_witness sec "sp_fors"
  let sib ← B.stackBuf SP_FORS_HEIGHT
  hint_witness sib "sp_fors_sibs"
  let fq ← B.stackBuf (SP_FORS_HALF + 1)
  hint_witness fq "sp_fors_q"
  let cur ← B.stackBuf SP_FORS_HEIGHT
  let q := SP_FORS_HEIGHT * ch / SP_CELL_BITS
  let mut acc := acc
  let mut accNext := accNext
  if (SP_FORS_HEIGHT * ch + SP_FORS_HEIGHT - 1) / SP_CELL_BITS = q then
    vm_match log fw[2 * ch] into low = [_]
      for b < SP_FORS_ARMS =>
        spForsLow c0 tf kp one close sec cur sib fq acc ch b q low
    acc := low[0]
  else
    vm_match log fw[2 * ch] into low = [_, _]
      for b < SP_FORS_ARMS =>
        spForsLow2 c0 tf kp one close sec cur sib fq acc accNext ch b q low
    acc := low[0]
    accNext := low[1]
  noChain
  vm_match log fw[2 * ch + 1] into high = [_]
    for hb < SP_FORS_ARMS =>
      spForsHigh c0 tf kp one close cur sib fq roots acc ch hb q high
  return (high[0], accNext)

/-- Chain i of the encoding at its digit v. Writes into `dsts` v folded into `encoded` where the encoding's word holds digit i: byte i // 2, its high nibble for an even i. -/
inline_fn spDigit (c0 tc one close : Word) (ja stream starts : List V) (encoded : FW) (i v : Nat) (dsts : List V) : Unit := do
  wotsChain c0 tc one close ja stream starts i v SP_CHAIN_STEPS
  dsts[0] := encoded + (v * 2 ^ (8 * (i / 2) + 4 * (1 - i % 2)) : Nat)

set_option maxHeartbeats 4000000 in
/-- One layer's key, its hashes' word 1 t (P's last bytes, the layer, the tree and the key pair's first bytes) and kp (the key pair's last bytes), on the word `signed` the hash below wrote. The encoding reads it, then the word of the counter's four bytes `ctr`, below 2^32, and the padding; its digits are dispatched one at a time (`sp_digit`), their sum the target and their nibbles its output's; the key hashes its stream of chain ends, hinted, each walked chain's last step writing its end again. Returns the key, the tree's leaf, a word. -/
guest_fn spLayer (c0 t kp signed ctr : Word) : Word := do
  -- The padding's two bytes in a hash of values: the word 1 after them, and the block's last byte.
  let one ← val (1 : Ex)
  let close ← val (CLOSE_HEAD : Ex)
  let enc ← B.stackBuf 1
  keccak_row [c0, t + SP_ENC_TYPE, kp, signed, ctr + X32, 0, 0, close] enc (head := 1) (value := 1)
  let stream ← B.stackBuf (streamWords SP_V)
  hint_witness stream "sp_stream"
  let digits ← B.stackBuf SP_V
  hint_witness digits "sp_digits"
  let starts ← B.stackBuf SP_V
  hint_witness starts "wots_chain"
  -- Each digit is g^v, its arm's v, so their product is g to their sum.
  let mut digitProduct : Word := digits[0]
  for i in [0:SP_V] do
    assert log digits[i] < SP_CHAIN_LENGTH
    if i ≠ 0 then
      digitProduct ← val (digitProduct * digits[i])
  assert digitProduct == GEN ^ SP_TARGET_SUM
  let ja ← B.stackBuf SP_CHAIN_STEPS
  stepWords ja kp SP_CHAIN_STEPS
  let mut encoded : FW := 0
  for i in [0:32] do
    vm_match log digits[i] into e = [_]
      for v < SP_CHAIN_LENGTH =>
        spDigit c0 t one close ja stream starts encoded i v e
    encoded := e[0]
  noChain
  for i in [32:SP_V] do
    vm_match log digits[i] into e = [_]
      for v < SP_CHAIN_LENGTH =>
        spDigit c0 t one close ja stream starts encoded i v e
    encoded := e[0]
  enc[0] := encoded
  let leaf ← B.stackBuf 1
  let states ← B.stackBuf (KECCAK_STATE * (streamBlocks SP_V - 1))
  streamHash c0 (← val (t + SP_PK_TYPE)) kp stream states leaf SP_V
  return leaf[0]

/-- A lower layer's path, its 5 levels one window: node z's children ordered by bit z - 1 of b, its leaf, digest bit `at_` of acc's on; node z's address words (z, leaf >> z) the arm's constants. The root writes the word out[0], the next layer's signed value. Writes into `dsts` the leaf and acc with b. -/
inline_fn spLowPath (c0 t one close : Word) (cur sib out : List V) (acc : FW) (at_ b : Nat) (dsts : List V) : Unit := do
  for z in [1:6] do
    let a : FW := adrsWords z (b / 2 ^ z)
    if z = 5 then
      thNode c0 t a one close cur sib out z (b / 2 ^ (z - 1) % 2) 0
    else
      thNode c0 t a one close cur sib cur[z:z + 1] z (b / 2 ^ (z - 1) % 2) 0
  dsts[0] := b
  dsts[1] := acc + (b * 2 ^ at_ : Nat)

/-- BE32(v) where word 1's high limb holds a tree's last four bytes: its bits 8 to 40. -/
def beTree (v : Nat) : Nat :=
  v / 2 ^ 24 % 256 * 2 ^ 8 + v / 2 ^ 16 % 256 * 2 ^ 16 + v / 2 ^ 8 % 256 * 2 ^ 24 + v % 256 * 2 ^ 32

/-- The digest bits of the top leaf's bits lo to lo + n - 1, b's: top leaf bit k is the bottom tree's bit k + 5, in digest byte 25 - (k + 5) // 8 at its bit (k + 5) % 8, the second digest cell's bit 8 (9 - (k + 5) // 8) + (k + 5) % 8. -/
def topFold (b lo n : Nat) : Nat :=
  (List.range n).foldl (fun f r => f + b / 2 ^ r % 2 * 2 ^ (8 * (9 - (lo + r + 5) / 8) + (lo + r + 5) % 8)) 0

/-- Window w of the top layer's path, its leaf's bits lo to lo + n - 1 b's: node z = lo + r + 1, its children ordered by bit r of b. Its address words are (z, leaf >> z): the arm's constant plus, below the top window, q's cells of the windows above. The top node writes the root, the claim's (`claim_cells`). Pins the window's parts of the addresses (hx) and its q cells, its part of the address words of the nodes below it. Writes into `dsts` acc with b. -/
inline_fn spTopWindow (c0 t one close : Word) (cur sib q hx root : List V) (acc : FW) (w b : Nat) (dsts : List V) : Unit := do
  let lo := 7 * w
  let n := 7 - w / 2
  for r in [0:n] do
    let z := lo + r + 1
    let mut a : FW := adrsWords z (b / 2 ^ (r + 1))
    for u in [w + 1:SP_TOP_WINDOWS] do
      a ← fold (a + q[(u - 1) * 7 + z - 1])
    if z = SP_TOP_HEIGHT then
      thNode c0 t a one close cur sib root z (b / 2 ^ r % 2) 0
    else
      thNode c0 t a one close cur sib cur[z:z + 1] z (b / 2 ^ r % 2) 0
  let v := b * 2 ^ lo
  hx[2 + 4 * w] := beTree (b * 2 ^ (lo + 5))
  hx[3 + 4 * w] := beTree (b * 2 ^ lo)
  hx[4 + 4 * w] := (v / 2 ^ 16 % 256 * 2 ^ 56 : Nat)
  hx[5 + 4 * w] := (v / 2 ^ 8 % 256 + v % 256 * 2 ^ 8 : Nat)
  if w ≠ 0 then
    for z in [1:lo + 1] do
      q[(w - 1) * 7 + z - 1] := adrsWords 0 (b * 2 ^ (lo - z))
  -- `top_fold`'s constant, an inlined function's return, is a cell set here even when zero.
  dsts[0] := acc + Ex.act (B.const (natWord (topFold b lo n)))

set_option maxHeartbeats 4000000 in
/-- `signer` is the claim cells of one slot of the leanSPHINCS claim table, written from the claim's hint (`claim_cells`); `tabs` is the window table. The run fails unless the signature verifies. -/
inline_fn verifyLeanSphincs (signer tabs : Word) : Unit := do
  let h ← B.stackBuf CLAIM_HINT
  hint_witness h "sp_claim"
  -- R's first 16 bytes as a cell, which H_msg's row reads, its last four in K.
  let rnd ← B.stackBuf 2
  hint_witness rnd "sp_rand"
  -- The digest's bits no window reads: bytes 27 to 30 in K, then in the exponent byte 31, byte 21's low 6 bits, byte 22's high 7 and byte 26's high 3.
  let junk ← B.stackBuf 5
  hint_witness junk "sp_junk"
  -- Each layer's counter, bottom first: its four bytes as the encoding's input holds them, in K.
  let ctrs ← B.stackBuf 3
  hint_witness ctrs "sp_ctr"
  -- Every piece of the hint, R's last bytes, the digest's bytes 27 to 30 and the counters in K; P's 32-bit words h[0..5], R's last bytes, those digest bytes and the counters below 2^32 (`range_row`).
  for k in [0:CLAIM_HINT / 2] do
    assert_in_k h[2 * k] h[2 * k + 1]
  assert_in_k h[CLAIM_HINT - 1] rnd[1]
  assert_in_k junk[0] ctrs[0]
  assert_in_k ctrs[1] ctrs[2]
  rangeRow h[0] h[1] h[2] h[3] h[4] rnd[1]
  rangeRow junk[0] ctrs[0] ctrs[1] ctrs[2] 0 0
  assert log junk[1] < 256
  assert log junk[2] < 64
  assert log junk[3] < 128
  assert log junk[4] < 8
  let dg ← B.stackBuf 9
  dg[4] := SP_FRAME
  dg[8] := CLOSE
  let root ← B.stackBuf 1
  let c0 ← claimCells signer h rnd[1] dg root SP_FRAME0 1
  -- H_msg's 32 bytes, the output's first two cells.
  let d ← B.stackBuf 2
  keccak_row [rnd[0], dg[1], dg[2], dg[3], dg[4], dg[5], dg[6], dg[7], dg[8]] d (two := 1)
  -- The padding's two bytes in a hash of values: the word 1 after them, and the block's last byte.
  let one ← val (1 : Ex)
  let close ← val (CLOSE_HEAD : Ex)
  -- The index's parts (`sp_top_window`): the bottom and middle leaves, then per top window its part of the bottom tree's and the middle tree's big-endian bytes and of the top key pair's, pinned by its arm. Its windows in the exponent: the bottom leaf, the middle leaf, then the top leaf's.
  let hx ← B.stackBuf SP_INDEX_PARTS
  hint_witness hx "sp_index"
  let wins ← B.stackBuf 5
  hint_witness wins "sp_index_windows"
  assert log wins[0] < 32
  assert log wins[1] < 32
  assert log wins[2] < 128
  assert log wins[3] < 128
  assert log wins[4] < 64
  -- Each layer's hashes' word 1: P's last bytes, the layer, the tree, a type added per hash, and the key pair's first bytes; and its key pair's last bytes. The bottom tree is the index from bit 5, the middle one the top leaf.
  let tree0 ← val (hx[2] + hx[6] + hx[10] + X32 * Ex.v hx[1])
  let t0 ← val (h[4] + Y_TOWER * tree0)
  let kp0 ← val (GEN ^ 8 * Ex.v hx[0])
  let t1 ← val (h[4] + (2 ^ 32 : Nat) + Y_TOWER * (hx[3] + hx[7] + hx[11]))
  let kp1 ← val (GEN ^ 8 * Ex.v hx[1])
  let t2 ← val (h[4] + (2 ^ 33 : Nat) + Y_TOWER * (hx[4] + hx[8] + hx[12]))
  let kp2 ← val (hx[5] + hx[9] + hx[13])
  -- FORS: each tree from its leaf to its root, the roots the FORS key's stream, every word of it written by a tree's top node, then its three rows.
  let fw ← B.stackBuf (2 * SP_FORS_TREES)
  hint_witness fw "sp_fors_windows"
  for i in [0:2 * SP_FORS_TREES] do
    assert log fw[i] < SP_FORS_ARMS
  let roots ← B.stackBuf (streamWords SP_FORS_TREES)
  let tf ← val (t0 + SP_FORS_TYPE)
  let mut acc0 : FW := 0
  let mut acc1 : FW := 0
  for ch in [0:SP_FORS_TREES] do
    if SP_FORS_HEIGHT * ch / SP_CELL_BITS = 0 then
      (acc0, acc1) ← spForsTree c0 tf kp0 one close fw roots acc0 acc1 ch
    if SP_FORS_HEIGHT * ch / SP_CELL_BITS = 1 then
      (acc1, _) ← spForsTree c0 tf kp0 one close fw roots acc1 0 ch
  let signed0 ← B.stackBuf 1
  let rstates ← B.stackBuf (KECCAK_STATE * (streamBlocks SP_FORS_TREES - 1))
  streamHash c0 (← val (t0 + SP_ROOTS_TYPE)) kp0 roots rstates signed0 SP_FORS_TREES
  -- The hypertree, bottom up: each layer's key signs what the layer below wrote (`sp_layer`), then its path over the hinted siblings, a word each, from the key's leaf. The bottom leaf is digest byte 26's low 5 bits, the middle one byte 25's.
  let sib0 ← B.stackBuf 5
  hint_witness sib0 "sp_sibs"
  let cur0 ← B.stackBuf 5
  let leaf0 ← spLayer.call c0 t0 kp0 signed0[0] ctrs[0]
  cur0[0] := leaf0
  let signed1 ← B.stackBuf 1
  vm_match log wins[0] into p0 = [hx[0], _]
    for b < 32 =>
      spLowPath c0 (← val (t0 + SP_TREE_TYPE)) one close cur0 sib0 signed1 acc1 80 b p0
  acc1 := p0[1]
  let sib1 ← B.stackBuf 5
  hint_witness sib1 "sp_sibs"
  let cur1 ← B.stackBuf 5
  let leaf1 ← spLayer.call c0 t1 kp1 signed1[0] ctrs[1]
  cur1[0] := leaf1
  let signed2 ← B.stackBuf 1
  vm_match log wins[1] into p1 = [hx[1], _]
    for b < 32 =>
      spLowPath c0 (← val (t1 + SP_TREE_TYPE)) one close cur1 sib1 signed2 acc1 72 b p1
  acc1 := p1[1]
  let sib2 ← B.stackBuf SP_TOP_HEIGHT
  hint_witness sib2 "sp_sibs"
  let cur2 ← B.stackBuf SP_TOP_HEIGHT
  let leaf2 ← spLayer.call c0 t2 kp2 signed2[0] ctrs[2]
  cur2[0] := leaf2
  -- The top windows' parts of the address words below them: window u's for nodes 1 to 7 u, from 7 (u - 1). The top tree is 0 and its nodes' key pair 0.
  let q ← B.stackBuf SP_TOP_Q
  hint_witness q "sp_top_q"
  let tt2 ← val (h[4] + (2 ^ 33 : Nat) + SP_TREE_TYPE)
  for w in [0:SP_TOP_WINDOWS] do
    noChain
    vm_match log wins[2 + w] into top = [_]
      for b < 2 ^ (7 - w / 2) =>
        spTopWindow c0 tt2 one close cur2 sib2 q hx root acc1 w b top
    acc1 := top[0]
  -- The digest: what the windows spell, and the bits no window reads.
  d[0] := acc0
  d[1] := acc1 + tabs[junk[2]] * (2 ^ 40 : Nat) + tabs[junk[3]] * (2 ^ 49 : Nat) + Y_TOWER * (tabs[junk[4]] * (2 ^ 21 : Nat) + junk[0] * (2 ^ 24 : Nat) + tabs[junk[1]] * (2 ^ 56 : Nat))

end
end LeanVM.Guest.Program
