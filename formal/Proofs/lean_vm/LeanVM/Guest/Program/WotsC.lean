/-
  LeanVM.Guest.Program.WotsC

  The guest's section "a raw signature's claims".
-/

module

public import LeanVM.Guest.Program.FiatShamir

/-!
# A raw signature's claims

A raw signature's check builds its claim's cells, its message digest's input cells, its hashes' first cell and its key's root from one hint h (`claim_cells`): P's five 32-bit words P[0..4] to P[16..20], the root's last four bytes, its limbs root[0..8] and root[8..16], and the message's five limbs. The digest's input is R | P | root | FRAME | M | tail, 16 bytes a cell: P and the root sit 20 bytes past the claim's, so P's words are a limb's halves and the root's limbs whole, and the message fills cells 5 to 7 from their start. Every hinted piece is in K (`assert_in_k`), and P's words and R's last four bytes are below 2^32 (`range_row`), so every cell holds the bytes it names. The root is also one word, its limbs root[0..8], root[8..16] and root[16..20]: the top node of the signature's path writes it, so the signature is the key's, and the root's last four bytes are below 2^32.

Every hash of either scheme is Th(P, A, x) = Keccak-256(P | A | x), one `keccak_row` each in the `head` layout: word 0 is P[0..16]; word 1 P[16..20], the layer, the tree, the type and the key pair's first two bytes; word 2 the address's last ten bytes, its low limb the key pair's last two bytes and the address words, its high limb w3's last two; words 3 to 6 the values, twenty bytes a word, or the padding after them; word 7 the block's last fourteen bytes, the closing byte CLOSE_HEAD. A value is one word, which a hash writes whole (`value`).

A key's input of n values is a stream of words (`stream_hash`): a value a word, but a value across two blocks two words, its bytes in the first block then the rest (`stream_cut`), which the hash making it writes side by side (`cut`). Block 0 reads the stream's words 0 to 4 in the `head` layout, block b > 0 the words from `stream_first` in the `packed` layout of its first word's bytes.
-/

namespace LeanVM.Guest.Program

open LeanVM.Parameters LeanVM.Core LeanVM.Dsl

@[expose] public section

/-- Ends a run of chained `match`es: the next `match` does not chain from the one before. -/
def noChain : B Unit := modify fun st => { st with lastMatch := none }

/-- One KECCAK row whose reads bound values, its output unused. A `packed` row's words 1 to 6 hold twenty bytes each, a top limb below 2^32: so each of the six values, in K, is below 2^32, the word Y^2 v holding v in its top limb. A zero fills a row of fewer. -/
inline_fn rangeRow (v0 v1 v2 v3 v4 v5 : Ex) : Unit := do
  let spare ← B.stackBuf 1
  keccak_row [0, Y_SQ * v0, Y_SQ * v1, Y_SQ * v2, Y_SQ * v3, Y_SQ * v4, Y_SQ * v5, 0] spare (packed := 2) (value := 1)

/-- Writes the claim's cells into `signer`, the digest input's cells 1, 2, 3, 5, 6 and 7 into dg and the key's root, one word, into root[0], from the claim's hint h, R's last four bytes r, FRAME's first four bytes frame0 (at bit 32) and the input's bytes after the message, `tail`. Returns the hashes' first cell, P[0..16]. -/
inline_fn claimCells (signer : Word) (h : List V) (r : Word) (dg root : List V) (frame0 : Nat) (tail : FW) : Word := do
  let q ← val (h[3] + X32 * Ex.v h[4])
  let rootLow ← val (h[6] + Y_TOWER * h[7])
  dg[1] := r + X32 * Ex.v h[0] + Y_TOWER * (h[1] + X32 * Ex.v h[2])
  dg[2] := q + Y_TOWER * h[6]
  dg[3] := h[7] + Y_TOWER * (h[5] + frame0)
  dg[5] := h[8] + Y_TOWER * h[9]
  dg[6] := h[10] + Y_TOWER * h[11]
  dg[7] := h[12] + Y_TOWER * tail
  root[0] := rootLow + Y_SQ * h[5]
  signer[GEN ^ 0] := rootLow
  signer[GEN] := dg[1] + r + h[5]
  signer[GEN ^ 2] := q + Y_TOWER * h[8]
  signer[GEN ^ 3] := h[9] + Y_TOWER * h[10]
  signer[GEN ^ 4] := h[11] + Y_TOWER * h[12]
  val (h[0] + X32 * Ex.v h[1] + Y_TOWER * (h[2] + X32 * Ex.v h[3]))

/-- The address words w2 and w3 where word 2 holds them, one constant: w2's last byte at bit 40, BE32(w3)'s first two bytes at bits 48 to 64 and its last two at 64 to 80. -/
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

/-- The stream word holding value i's first byte: a value a word, and one more for each block boundary before it, which cuts a value in two. -/
def streamAt (i : Nat) : Nat := i + (STREAM_HEAD + VALUE_BYTES * i) / KECCAK_RATE

/-- The bytes of value i in the block of its first byte when its last byte is in the next one, its two words' cut; else 0. -/
def streamCut (i : Nat) : Nat :=
  if (STREAM_HEAD + VALUE_BYTES * i) / KECCAK_RATE = (STREAM_HEAD + VALUE_BYTES * i + VALUE_BYTES - 1) / KECCAK_RATE then 0
  else KECCAK_RATE - (STREAM_HEAD + VALUE_BYTES * i) % KECCAK_RATE

/-- The words of a stream of n values. -/
def streamWords (n : Nat) : Nat := n + (STREAM_HEAD + VALUE_BYTES * n - 1) / KECCAK_RATE

/-- The blocks of a stream of n values, padded. -/
def streamBlocks (n : Nat) : Nat := (STREAM_HEAD + VALUE_BYTES * n) / KECCAK_RATE + 1

/-- The bytes of block b's first word, the rest of the value the block before cut: the `packed` layout block b > 0 reads. -/
def streamLayout (b : Nat) : Nat := (2 + 4 * b) % VALUE_BYTES

/-- The stream word block b > 0 reads as its word 0. -/
def streamFirst (b : Nat) : Nat := (KECCAK_RATE * b - STREAM_HEAD) / VALUE_BYTES + b

/-- The words of a block in the `packed` layout s: its first, then twenty bytes a word to the block's end. -/
def packedWords (s : Nat) : Nat := (KECCAK_RATE - s + VALUE_BYTES - 1) / VALUE_BYTES + 1

/-- Whether word j of block b > 0 of a stream of n values is a word of the stream. -/
def streamHolds (n b j : Nat) : Bool :=
  j < packedWords (streamLayout b) && streamFirst b + j < streamWords n

/-- What the padding adds to word j of block b > 0 of a stream of n values, zero before the last block: its first byte after the last value, a word's first byte, and the closing byte at the block's last. -/
def streamPadding (n b j : Nat) : Nat :=
  let s := streamLayout b
  let last := packedWords s - 1
  if b + 1 = streamBlocks n then
    (if j = ((STREAM_HEAD + VALUE_BYTES * n) % KECCAK_RATE - s) / VALUE_BYTES + 1 then 1 else 0)
      + (if j = last then 2 ^ (8 * (KECCAK_RATE - 1 - s - VALUE_BYTES * (last - 1)) + 7) else 0)
  else 0

/-- The hash of the value `src` under the address cells t and a, `one` and `close` the cells of the padding's two bytes: its value the word out[0], or, cut at `cut` > 0, its first `cut` bytes out[0] and the rest out[1]. -/
inline_fn thValue (c0 t a src one close : Word) (out : List V) (cut : Nat) : Unit := do
  if cut = 0 then
    keccak_row [c0, t, a, src, one, 0, 0, close] out (head := 1) (value := 1)
  else
    keccak_row [c0, t, a, src, one, 0, 0, close] out (head := 1) (cut := cut)

/-- A chain's last step, from the value `src`, its end the key's input value i: the stream's word `stream_at i`, two words when a block boundary cuts it. -/
inline_fn chainEnd (c0 tc a src one close : Word) (stream : List V) (i : Nat) : Unit := do
  let cut := streamCut i
  let here := streamAt i
  let words := if cut = 0 then 1 else 2
  thValue c0 tc a src one close stream[here:here + words] cut

/-- Writes ja[j], a chain step's address word 2 but for the chain's word w2: the key pair's last bytes kp plus the step's word w3 = j, for each of the `steps` steps. -/
inline_fn stepWords (ja : List V) (kp : Word) (steps : Nat) : Unit := do
  ja[0] := kp
  for j in [1:steps] do
    ja[j] := kp + adrsWords 0 j

/-- Chain i, either scheme's, from digit d to its end: step j hashes the value the step before wrote, the first the hinted start starts[i], under the address cells tc and ja[j] (`step_words`) plus the word w2 = i, the last writing the end into the key's stream (`chain_end`). A chain at the top digit is its own end, which the stream hints: the block reading it pins it to its bytes. -/
inline_fn wotsChain (c0 tc one close : Word) (ja stream starts : List V) (i d steps : Nat) : Unit := do
  let mut src : Word := starts[i]
  for j in [d:steps] do
    let a : Word ← if i ≠ 0 then val (ja[j] + adrsWords i 0) else pure ja[j]
    if j + 1 = steps then
      chainEnd c0 tc a src one close stream i
    else
      let nxt ← B.stackBuf 1
      thValue c0 tc a src one close nxt 0
      src := nxt[0]

/-- Th(P, A, stream) over the n values of `stream`, n at least 5, the address A's cells t and kp. Block 0 reads the stream's words 0 to 4 after the address; block b > 0 reads its words from `stream_first b` in the `packed` layout of its first word, each XORed into the word of the state the block before wrote in that layout, then that state's capacity. A word past the stream is the state's own, zero where the layout has no word, plus the padding in the last block (`stream_padding`), which writes the hash, the word out[0]; the blocks before it write their states into `states`. -/
inline_fn streamHash (c0 t kp : Word) (stream states out : List V) (n : Nat) : Unit := do
  let blocks := streamBlocks n
  keccak_row [c0, t, kp, stream[0], stream[1], stream[2], stream[3], stream[4]] states[0:KECCAK_STATE] (head := 1) (state := 1) (out_packed := streamLayout 1)
  for b in [1:blocks] do
    let s := streamLayout b
    let first := streamFirst b
    let st := KECCAK_STATE * (b - 1)
    let x ← B.stackBuf 9
    for j in [0:9] do
      let pad := streamPadding n b j
      if streamHolds n b j then
        x[j] := stream[first + j] + states[st + j]
      else if pad ≠ 0 then
        x[j] := states[st + j] + pad
    let w (j : Nat) : Word := if streamHolds n b j || streamPadding n b j != 0 then x[j] else states[st + j]
    if b + 1 = blocks then
      keccak_row [w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7, w 8] out (cap := states[st + 9:st + KECCAK_STATE]) (packed := s) (value := 1)
    else
      keccak_row [w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7, w 8] states[st + KECCAK_STATE:st + 2 * KECCAK_STATE] (cap := states[st + 9:st + KECCAK_STATE]) (packed := s) (state := 1) (out_packed := streamLayout (b + 1))

/-- Node z of a tree, over node z - 1 (the word cur[z - 1]) and its sibling sib[z - 1], the left one by `bit`, under the address cells t and a, `one` and `close` the cells of the padding's two bytes: its value the word out[0], or, cut at `cut` > 0, its first `cut` bytes out[0] and the rest out[1]. -/
inline_fn thNode (c0 t : Word) (a : FW) (one close : Word) (cur sib out : List V) (z bit cut : Nat) : Unit := do
  let left := if bit = 0 then cur[z - 1] else sib[z - 1]
  let right := if bit = 0 then sib[z - 1] else cur[z - 1]
  if cut = 0 then
    keccak_row [c0, t, a, left, right, one, 0, close] out (head := 1) (value := 1)
  else
    keccak_row [c0, t, a, left, right, one, 0, close] out (head := 1) (cut := cut)

end
end LeanVM.Guest.Program
