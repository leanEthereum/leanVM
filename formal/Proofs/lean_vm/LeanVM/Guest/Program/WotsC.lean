/-
  LeanVM.Guest.Program.WotsC

  The guest's section "a raw signature's claims".
-/

module

public import LeanVM.Guest.Program.FiatShamir

/-!
# A raw signature's claims

A raw signature's check builds its claim's cells, its message digest's input cells and its hashes' first cell from one hint h (`claim_cells`): P's five 32-bit words P[0..4] to P[16..20], the root's last four bytes, its limbs root[0..8] and root[8..16], and the message's five limbs. The digest's input is R | P | root | FRAME | M | tail, 16 bytes a cell: P and the root sit 20 bytes past the claim's, so P's words are a limb's halves and the root's limbs whole, and the message fills cells 5 to 7 from their start. Every hinted piece is in K, and the 32-bit ones are below 2^32 (`range_row`), so every cell holds the bytes it names. The top node of the signature's path writes the root into the digest input's cells 2 and 3, so the signature is the key's.

Every hash of either scheme is Th(P, A, x) = Keccak-256(P | A | x), one `keccak_row` each in the even layout: cell 0 is P[0..16]; cell 1 P[16..20], the layer, the tree, the type and the key pair's first two bytes; cell 2's low limb the key pair's last two bytes and the address words, its high limb w3's last two; cell 8 the closing byte, CLOSE. A row of one or two values reads them from slots (`val`), two cells holding a value at their first 20 bytes.
-/

namespace LeanVM.Guest.Program

open LeanVM.Parameters LeanVM.Core LeanVM.Dsl

@[expose] public section

/-- Ends a run of chained `match`es: the next `match` does not chain from the one before. -/
def noChain : B Unit := modify fun st => { st with lastMatch := none }

/-- One KECCAK row whose reads bound values, its output unused. A value slot's bytes 20 to 32 are zero, so the second cell of each slot, a[ka + 1] and b[kb + 1], read in place, is (v, 0, 0) for a v below 2^32: in K, with no assert_in_k. Message cell 2 is zero from byte 42, so c2 = Y_TOWER u for u in K is u below 2^16. -/
inline_fn rangeRow (a : List V) (ka : Nat) (b : List V) (kb : Nat) (c2 : Word) : Unit := do
  let spare ← B.stackBuf 2
  keccak_row [0, 0, c2, 0, 0, 0, 0, 0, 0] spare (x0 := a[ka:ka + 2]) (x1 := b[kb:kb + 2]) (val := 1) (place := 0)

/-- Writes the claim's cells into `signer` and the digest input's cells 1, 2, 3, 5, 6 and 7 into dg, from the claim's hint h, R's last four bytes r, FRAME's first four bytes frame0 (at bit 32) and the input's bytes after the message, `tail`. Returns the hashes' first cell, P[0..16]. -/
inline_fn claimCells (signer : Word) (h : List V) (r : Word) (dg : List V) (frame0 : Nat) (tail : FW) : Word := do
  let q ← val (h[3] + X32 * Ex.v h[4])
  dg[1] := r + X32 * Ex.v h[0] + Y_TOWER * (h[1] + X32 * Ex.v h[2])
  dg[2] := q + Y_TOWER * h[6]
  dg[3] := h[7] + Y_TOWER * (h[5] + frame0)
  dg[5] := h[8] + Y_TOWER * h[9]
  dg[6] := h[10] + Y_TOWER * h[11]
  dg[7] := h[12] + Y_TOWER * tail
  signer[GEN ^ 0] := h[6] + Y_TOWER * h[7]
  signer[GEN] := dg[1] + r + h[5]
  signer[GEN ^ 2] := q + Y_TOWER * h[8]
  signer[GEN ^ 3] := h[9] + Y_TOWER * h[10]
  signer[GEN ^ 4] := h[11] + Y_TOWER * h[12]
  val (h[0] + X32 * Ex.v h[1] + Y_TOWER * (h[2] + X32 * Ex.v h[3]))

/-- The address words w2 and w3 where cell 2 holds them, one constant: w2's last byte at bit 40, BE32(w3)'s first two bytes at bits 48 to 64 and its last two at 64 to 80. -/
def adrsWords (w2 w3 : Nat) : Nat :=
  w2 * W2_AT + w3 / 2 ^ 24 % 256 * 2 ^ 48 + w3 / 2 ^ 16 % 256 * 2 ^ 56 + w3 / 2 ^ 8 % 256 * 2 ^ 64 + w3 % 256 * W3_AT

/-- `adrsWords w2 w3` as an inlined function's returned constant: a cell set where it is used, even when it is zero, which a sum then adds. -/
def adrsCell (w2 w3 : Nat) : Ex := .act (B.const (natWord (adrsWords w2 w3)))

/-- A byte hinted in the exponent, range checked here, as the K value of its bits: the window table's entry, read where the expression is lowered, so a store of it reads the entry into its cell. -/
inline_fn byteRead (tabs e : Word) : Ex := do
  assert log e < BYTE_VALUES
  return tabs[e]

/-- `byte_read` in a cell of its own. -/
inline_fn byteValue (tabs e : Word) : Word := do
  val (← byteRead tabs e)

/-- The hash of one value, the slot src[2 k..2 k + 2], under the address cells t and a: its value written at byte `place` of out's cells from `at_`, two, three when `place` is 14. -/
inline_fn thValue (c0 t a : Word) (src out : List V) (k at_ place : Nat) : Unit := do
  keccak_row [c0, t, a, 0, 0, 0, 0, 0, CLOSE] out[at_:at_ + 2 + place / 14] (x0 := src[2 * k:2 * k + 2]) (x1 := [1, 0]) (val := 1) (place := place)

/-- A chain's last step, from the slot src[2 k..2 k + 2], its end the key's input value i: the slot vals[2 i..2 i + 2] for the first two, else the bytes 42 + 20 i on of the key's stream, where grid cell 0 is stream cell GRID_AT. -/
inline_fn chainEnd (c0 tc a : Word) (src vals grid : List V) (k i : Nat) : Unit := do
  if i / 2 = 0 then
    thValue c0 tc a src vals k (2 * i) 0
  else
    thValue c0 tc a src grid k ((42 + 20 * i) / 16 - GRID_AT) ((42 + 20 * i) % 16)

/-- Writes ja[j], a chain step's address cell 2 but for the chain's word w2: the key pair's last bytes kp plus the step's word w3 = j, for each of the `steps` steps. -/
inline_fn stepWords (ja : List V) (kp : Word) (steps : Nat) : Unit := do
  ja[0] := kp
  for j in [1:steps] do
    ja[j] := kp + adrsWords 0 j

/-- Chain i, either scheme's, from digit d to its end: step j hashes the slot the step before wrote, the first the hinted start starts[2 i..2 i + 2], under the address cells tc and ja[j] (`step_words`) plus the word w2 = i, the last writing the end (`chain_end`). A chain at the top digit is its own end, the hinted start. -/
inline_fn wotsChain (c0 tc : Word) (ja grid vals starts : List V) (i d steps : Nat) : Unit := do
  if d = steps then
    if i / 2 = 0 then
      vals[2 * i] := starts[2 * i]
      vals[2 * i + 1] := starts[2 * i + 1]
  else
    let mut src := starts
    let mut k := i
    for j in [d:steps] do
      let a : Word ← if i ≠ 0 then val (ja[j] + adrsWords i 0) else pure ja[j]
      if j + 1 = steps then
        chainEnd c0 tc a src vals grid k i
      else
        let nxt ← B.stackBuf 2
        thValue c0 tc a src nxt k 0 0
        src := nxt
        k := 0

/-- Th(P, A, stream) over `blocks` blocks, the address A's cells t and kp, the stream's values 0 and 1 the slots vals and its cells from GRID_AT to `last` the grid's, zero past it. Block 0 reads the values by `val`; block b > 0 reads its nine cells from stream cell 17 b // 2 in the layout of its parity, each XORed into the cell of the state the block before wrote in that layout, then that state's capacity. The last block, an even one, adds the closing byte and writes the hash into the slot `out`, the blocks before it their states into `states`. -/
inline_fn streamHash (c0 t kp : Word) (vals grid states out : List V) (last blocks : Nat) : Unit := do
  keccak_row [c0, t, kp, 0, grid[0], grid[1], grid[2], grid[3], grid[4]] states[0:KECCAK_STATE] (x0 := vals[0:2]) (x1 := vals[2:4]) (val := 1) (state := 1) (out_odd := 1)
  for b in [1:blocks] do
    let m := 17 * b / 2
    let at_ := KECCAK_STATE * (b - 1)
    let x ← B.stackBuf 9
    for j in [0:9] do
      if (m + j) / (last + 1) = 0 then
        x[j] := grid[m + j - GRID_AT] + states[at_ + j]
      else if j = 8 ∧ b + 1 = blocks then
        x[j] := states[at_ + j] + CLOSE
      else
        x[j] := states[at_ + j]
    -- Cells 4 to 7 wholly past the stream's end are the state's own run, read in place.
    let (tl, k) := if (m + 4) / (last + 1) ≠ 0 then (states, at_ + 4) else (x, 4)
    if b + 1 = blocks then
      keccak_row [x[0], x[1], x[2], x[3], tl[k], tl[k + 1], tl[k + 2], tl[k + 3], x[8]] out[0:2] (cap := states[at_ + 9:at_ + KECCAK_STATE]) (odd := b % 2) (place := 0)
    else
      keccak_row [x[0], x[1], x[2], x[3], tl[k], tl[k + 1], tl[k + 2], tl[k + 3], x[8]] states[at_ + KECCAK_STATE:at_ + 2 * KECCAK_STATE] (cap := states[at_ + 9:at_ + KECCAK_STATE]) (odd := b % 2) (state := 1) (out_odd := (b + 1) % 2)

/-- Node z of a tree, over node z - 1 (the slot cur[2 z - 2..2 z]) and its sibling's slot in sib, the left one by `bit`, under the address cells t and a, its message cells 4 to 7 node_tail: its value written at byte `place` of out's cells from `at_`, two, three when `place` is 14. -/
inline_fn thNode (c0 t : Word) (a : FW) (nodeTail cur sib out : List V) (z bit at_ place : Nat) : Unit := do
  if bit = 0 then
    keccak_row [c0, t, a, 0, nodeTail[0], nodeTail[1], nodeTail[2], nodeTail[3], CLOSE] out[at_:at_ + 2 + place / 14] (x0 := cur[2 * z - 2:2 * z]) (x1 := sib[2 * z - 2:2 * z]) (val := 1) (place := place)
  else
    keccak_row [c0, t, a, 0, nodeTail[0], nodeTail[1], nodeTail[2], nodeTail[3], CLOSE] out[at_:at_ + 2 + place / 14] (x0 := sib[2 * z - 2:2 * z]) (x1 := cur[2 * z - 2:2 * z]) (val := 1) (place := place)

/-- A node's message cells 4 to 7, `th_node`'s node_tail: zero but for the padding's first byte after its two values. -/
inline_fn nodeTailRun : List V := do
  let run ← B.stackBuf 4
  run[0] := 0
  run[1] := PAD_NODE
  run[2] := 0
  run[3] := 0
  return run

end
end LeanVM.Guest.Program
