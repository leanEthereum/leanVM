/-
  LeanVM.Guest.Program.LeanSphincs

  The guest's section "leanSPHINCS signature verification".
-/

module

public import LeanVM.Guest.Program.LeanXmss

/-!
# LeanSPHINCS signature verification

Two forms recur here. A constant multiplying a runtime word is written `lit n`, the word of the integer `n`: a bare number there is read as the source's integer, a power of two below `2^64` being the `g`-power that shifts a pointer. A frame cell multiplied by a `g`-power as a value, not shifted as a pointer, is written `Ex.v r[i]`.
-/

namespace LeanVM.Guest.Program

open LeanVM.Parameters LeanVM.Core LeanVM.Dsl

@[expose] public section

/-- The integer whose n bytes, low first, are hinted in the exponent at marks[k]: each range checked and read off `byte_bits` as the bits it spells. -/
inline_fn spFromBytes (byteBits : Word) (marks : List V) (n : Nat) : Word := do
  assert log marks[n - 1] < SP_BYTE_VALUES
  let mut value ← val byteBits[marks[n - 1]]
  for t in [1:n] do
    let k := n - 1 - t
    assert log marks[k] < SP_BYTE_VALUES
    value ← val (byteBits[marks[k]] + value * GEN ^ 8)
  return value

/-- Bit p of the digest read most significant first, as base_2b reads it: bit 7 - p % 8 of byte p // 8, from the bit runs of the first call's two cells. -/
inline_fn spMdBit (bits0 bits1 : List V) (p : Nat) : Word := do
  let bit := 8 * (p / 8) + 7 - p % 8
  return if p / SP_CELL_BITS = 1 then bits1[bit - SP_CELL_BITS] else bits0[bit % SP_CELL_BITS]

/-- FORS tree c's leaf, the digest's SP_FORS_HEIGHT bits from bit SP_FORS_HEIGHT c, and its right shifts, each with tree c's place across the trees: vals[SP_FORS_HEIGHT c + z] is the FIPS 205 tree index of the leaf's ancestor at height z, c 2^(height - z) plus its index in tree c. -/
inline_fn spForsField (bits0 bits1 vals : List V) (c : Nat) : Unit := do
  let place := 2 * c
  let top ← spMdBit bits0 bits1 (SP_FORS_HEIGHT * c)
  vals[SP_FORS_HEIGHT * c + SP_FORS_HEIGHT - 1] := top + place
  for r in [1:SP_FORS_HEIGHT] do
    let bit ← spMdBit bits0 bits1 (SP_FORS_HEIGHT * c + r)
    vals[SP_FORS_HEIGHT * c + SP_FORS_HEIGHT - 1 - r] := bit + GEN * Ex.v vals[SP_FORS_HEIGHT * c + SP_FORS_HEIGHT - r]

/-- Digest byte i < SP_MD_BYTES where its cell holds it, from the shifts of field c, the one its first bit is in, and of c + 1 if it reaches it. A byte inside c is c shifted past the bits after the byte, masked to eight bits; a byte across both is c's low bits raised past c + 1's high ones. It keeps the trees' places vals carries, which the caller takes out. -/
inline_fn spMdByte (vals : List V) (i : Nat) : Word := do
  let c := 8 * i / SP_FORS_HEIGHT
  let place := lit (2 ^ (8 * (i % 16)))  -- the byte's place in its cell
  if c = (8 * i + 7) / SP_FORS_HEIGHT then
    let shifted := vals[SP_FORS_HEIGHT * (2 * c + 1) - 8 * i - 8]
    let masked ←
      if 8 * i ≠ SP_FORS_HEIGHT * c then val (shifted + Ex.v vals[SP_FORS_HEIGHT * (2 * c + 1) - 8 * i] * GEN ^ 8)
      else pure shifted
    val (masked * place)
  else
    let high ← val ((vals[SP_FORS_HEIGHT * c] + Ex.v vals[SP_FORS_HEIGHT * (2 * c + 1) - 8 * i] * GEN ^ (SP_FORS_HEIGHT * (c + 1) - 8 * i)) * lit (2 ^ (8 * (i % 16) + 8 * i + 8 - SP_FORS_HEIGHT * (c + 1))))
    val (high + vals[SP_FORS_HEIGHT * (2 * c + 3) - 8 * i - 8] * place)

/-- Bit b of the three layers' leaves one after the other, bottom first, which the digest's last four bytes hold: the bottom leaf the last byte (the second call's byte 1), the middle one the byte before (its byte 0), and the top one the tree index's high bits (the first call's byte 31, then the low two bits of 30). -/
inline_fn spLeafBit (bits1 bits2 : List V) (b : Nat) : Word := do
  return if b / 8 = SP_TOP / 8 then bits1[b - SP_TOP + SP_TREE_MID_BIT]
    else if b / 8 = SP_TOP / 8 + 1 then bits1[b - SP_TOP - 8 + SP_TREE_HI_BIT]
    else bits2[(b + 8) % (8 * SP_TAIL_BYTES)]

/-- The leaf of n bits from leaf bit `off` and its right shifts: lvals[off + z] is the index of its ancestor at height z. -/
inline_fn spLeafShifts (bits1 bits2 lvals : List V) (off n : Nat) : Unit := do
  let top ← spLeafBit bits1 bits2 (off + n - 1)
  lvals[off + n - 1] := top
  for r in [1:n] do
    let bit ← spLeafBit bits1 bits2 (off + n - 1 - r)
    lvals[off + n - 1 - r] := bit + GEN * Ex.v lvals[off + n - r]

/-- The n-bit value vals[pos] as the last two bytes of an A1 word, big endian: its low byte masked and placed last, its high bits before it. -/
inline_fn spBe16 (vals : List V) (pos n : Nat) : Word := do
  if (n + 7) / 8 = 2 then
    val (vals[pos] * lit SP_WORD3_MUL_0 + vals[pos + 8] * (GEN ^ 8 * lit SP_WORD3_MUL_0 + lit SP_WORD3_MUL_1))
  else
    val (vals[pos] * lit SP_WORD3_MUL_0)

/-- The A1 of tree c's node at height z on the opened leaf's path, `a1` being the trees' with neither: z, then the node's tree index across the trees in the word's last two bytes, big endian. vals holds the index below the root, whose high byte is c's part alone from height SP_FORS_HEIGHT - 8 on, a constant added first so that trees sharing it share the sum; at the root the index is c. -/
inline_fn spForsAt (a1 : Word) (vals : List V) (c z : Nat) : Word := do
  let height := z * SP_WORD2_MUL
  let addr ← val (a1 + height)
  if z = SP_FORS_HEIGHT then
    let index := c * SP_WORD3_MUL_0
    val (addr + index)
  else if z / (SP_FORS_HEIGHT - 8) = 0 then
    let index ← spBe16 vals (SP_FORS_HEIGHT * c + z) 16
    val (addr + index)
  else
    let highByte := c / 2 ^ (z - (SP_FORS_HEIGHT - 8))
    let high ← val (addr + highByte * (GEN ^ 8 * lit SP_WORD3_MUL_0 + lit SP_WORD3_MUL_1))
    let low ← spBe16 vals (SP_FORS_HEIGHT * c + z) 8
    val (high + low)

/-- FORS tree c: its leaf, hashed from the hinted secret, then climbed up the hinted ordered pairs to its root, into roots[c]. The secret and the pairs are advice: `is_child` pins each pair against the node below and the digest's bit, and the root is pinned by T_k over the roots and the hypertree above it. -/
inline_fn spForsTree (pp a0 a1 : Word) (bits0 bits1 vals roots : List V) (c : Nat) : Unit := do
  let secret ← hint_witness "sp_fors_secrets"
  let held ← B.stackBuf 1
  let leafAt ← spForsAt a1 vals c 0
  keccak [pp, a0] [leafAt, secret] held
  let mut cur := held[0]
  for z in [0:SP_FORS_HEIGHT] do
    -- The two children, then three cells the compiler sets to the padding, so the node's hash reads the right child in place (`pad_tail=1`).
    let kids ← B.stackBuf 5
    hint_witness kids[0:2] "sp_fors_nodes"
    let bit ← spMdBit bits0 bits1 (SP_FORS_HEIGHT * c + SP_FORS_HEIGHT - 1 - z)
    isChild cur kids 0 bit
    let nodeAt ← spForsAt a1 vals c (z + 1)
    let parent ← if z + 1 = SP_FORS_HEIGHT then pure roots[c:c + 1] else B.stackBuf 1
    keccak [pp, a0] [nodeAt, kids[0]] parent (tail := kids[1:5]) (len := 80) (pad_tail := true)
    cur := parent[0]

/-- Word j of a T_l input: PK.seed, the address, then the values, value i at run[first + stride i] (the FORS roots, or a one-time key's chain tips). -/
inline_fn spWord (pp a0 a1 : Word) (run : List V) (first stride j : Nat) : Word := do
  return if j = 0 then pp
    else if j = 1 then a0
    else if j = 2 then a1
    else run[first + stride * (j - 3)]

set_option maxHeartbeats 4000000 in
/-- The leaf of the one-time key whose address is (a0, a1), a1 of type WOTS_HASH and so its key pair alone, and whose encoding digest is `encoding`. The codeword: DIGIT_GROUP digits at a time, hinted in the exponent and range checked, every group first, then the groups' dispatches back to back (each arm entering the next dispatch, as in verify_lean_xmss), the arm walking every chain's remaining steps and folding its digits in: their sums into a product that must be the target sum, and the digits, each group where the digest holds it, into the digest. One function for the three layers. Returns the leaf.
-/
guest_fn spWots (pp a0 a1 encoding : Word) : Word := do
  -- The key's address as a run, which every step's hash reads.
  let addrs ← B.stackBuf 2
  addrs[0] := a0
  addrs[1] := a1
  let walks ← B.stackBuf (SP_V * CHAIN_STEPS)
  let powers ← B.stackBuf (DIGIT_GROUP * CHAIN_STEPS + 1)
  for s in [0:DIGIT_GROUP * CHAIN_STEPS + 1] do
    powers[s] := GEN ^ s
  let mut digitProduct : FW := 1
  let mut encoded : FW := 0
  -- A leanSPHINCS chain index rides its step's address, so the chain-index table a leanXMSS walk reads is unused here and `powers` stands in for it. The last group is the chain the others leave over: its table is as wide as theirs (one unrolled `match`), its range check keeping it to one digit.
  let groups ← B.stackBuf (SP_V / DIGIT_GROUP + 1)
  for p in [0:SP_V / DIGIT_GROUP + 1] do
    hint_witness groups[p:p + 1] "digits"
  for p in [0:SP_V / DIGIT_GROUP] do
    assert log groups[p] < DIGIT_GROUPS
  assert log groups[SP_V / DIGIT_GROUP] < CHAIN_LENGTH
  for p in [0:SP_V / DIGIT_GROUP + 1] do
    -- Every arm writes sums: the digit product and the encoded digits so far.
    vm_match log groups[p] into sums = [_, _]
      for arm < DIGIT_GROUPS =>
        walkGroup addrs pp walks powers (DIGIT_GROUP * p) (if p < SP_V / DIGIT_GROUP then DIGIT_GROUP else 1) arm 0 powers digitProduct encoded sums
    digitProduct := sums[0]
    encoded := sums[1]
  assert encoded == encoding
  assert digitProduct == GEN ^ SP_TARGET_SUM
  -- The leaf: T_l over PK.seed, the key's public-key address and the chain tips.
  let leaf ← B.stackBuf 1
  let pkAt ← val (a1 + SP_WOTS_PK)
  let words ← (List.range (3 + SP_V)).mapM fun j => spWord pp a0 pkAt walks (CHAIN_STEPS - 1) CHAIN_STEPS j
  keccak_cells words leaf
  return leaf[0]

/-- The path from `node` up the tree whose address is a0, the leaf's bits from leaf bit `off` and its ancestors' indices in lvals, the two children of each node hinted in order (pinned by `is_child` and each parent's hash), the root into out. -/
inline_fn spPath (node pp : Word) (a0 : FW) (bits1 bits2 lvals out : List V) (off height : Nat) : Unit := do
  let mut cur := node
  for z in [0:height] do
    -- The two children, then three cells the compiler pads (as in sp_fors_tree).
    let kids ← B.stackBuf 5
    hint_witness kids[0:2] "siblings"
    let bit ← spLeafBit bits1 bits2 (off + z)
    isChild cur kids 0 bit
    -- The parent's height, then its index, none at the root.
    let heightAt : FW := (SP_TREE + (z + 1) * SP_WORD2_MUL : Nat)
    let (nodeAt, parent) ← if z + 1 = height then pure (heightAt, out) else do
      let index ← spBe16 lvals (off + z + 1) (height - z - 1)
      let nodeAt ← fold (index + heightAt)
      let parent ← B.stackBuf 1
      pure (nodeAt, parent)
    keccak [pp, a0] [nodeAt, kids[0]] parent (tail := kids[1:5]) (len := 80) (pad_tail := true)
    cur := parent[0]

/-- One layer: the key at (a0, key), `key` its key pair as A1 holds it, signs `signed`, its counter rebuilt from four hinted bytes (range checked by `sp_from_bytes`, pinned by the encoding's hash), then the path to its tree's root into out. -/
inline_fn spLayer (pp : Word) (a0 : FW) (key signed byteBits : Word) (bits1 bits2 lvals out : List V) (off height : Nat) : Unit := do
  let ctr ← B.stackBuf SP_COUNTER_BYTES
  hint_witness ctr "sp_counter"
  let counter ← spFromBytes byteBits ctr SP_COUNTER_BYTES
  let enc ← B.stackBuf 1
  let encAt ← val (key + SP_WOTS_ENC)
  keccak [pp, a0] [encAt, signed] enc (tail := [counter, 0, 0, 0]) (len := SP_ENCODING_BYTES)
  let leaf ← spWots.call pp a0 key enc[0]
  spPath leaf pp a0 bits1 bits2 lvals out off height

set_option maxHeartbeats 4000000 in
/-- `signer` is one 4-cell entry of the leanSPHINCS coverage table: the pubkey's PK.seed and PK.root, then the message THAT signer signed, the two bound together by the scheme's claim-list digest, as for leanXMSS. Verifies one leanSPHINCS signature, all of it advice from the witness streams, and returns nothing: the run fails unless the signature verifies against PK.root. -/
guest_fn verifySigLeanSphincs (signer byteBits : Word) : Unit := do
  let pp ← val signer[GEN ^ 0]
  let pkRoot ← val signer[GEN ^ 1]
  -- ---- H_msg, which picks the index and every FORS leaf ---- H(R | PK.seed | PK.root | M | BE_32(i)) for i = 0, 1, M the claim's two cells.
  let m0 ← val signer[GEN ^ 2]
  let m1 ← val signer[GEN ^ 3]
  let rho ← hint_witness "sp_rand"
  let d0 ← B.stackBuf 2
  let d1 ← B.stackBuf 1
  keccak [rho, pp] [pkRoot, m0] d0 (tail := [m1, 0, 0, 0]) (len := SP_HMSG_LEN)
  let counterOne ← val SP_COUNTER_ONE  -- BE_32(1)
  keccak [rho, pp] [pkRoot, m0] d1 (tail := [m1, counterOne, 0, 0]) (len := SP_HMSG_LEN)
  -- The digest's bits are advice pinned Boolean, and the digest is rebuilt from them:
  -- byte by byte from the FORS leaves' values, which their shifts give, then the tree index and the bottom leaf from the layers' leaves, the six bits the tree index leaves from their own bits, and the second call's unused bytes as hinted bytes (sp_from_bytes). Its high lane is what the rest leaves, checked to be a lane.
  let bits0 ← B.stackBuf SP_CELL_BITS
  let bits1 ← B.stackBuf SP_CELL_BITS
  let bits2 ← B.stackBuf (8 * SP_TAIL_BYTES)
  hint_bits bits0 d0[0] 0 SP_CELL_BITS
  hint_bits bits1 d0[1] 0 SP_CELL_BITS
  hint_bits bits2 d1[0] 0 (8 * SP_TAIL_BYTES)
  -- b = b * b, written where the hinted bit is: each bit is 0 or 1.
  for k in [0:SP_CELL_BITS] do
    bits0[k] := bits0[k] * bits0[k]
    bits1[k] := bits1[k] * bits1[k]
  for k in [0:8 * SP_TAIL_BYTES] do
    bits2[k] := bits2[k] * bits2[k]
  let vals ← B.stackBuf (SP_FORS_TREES * SP_FORS_HEIGHT)
  for c in [0:SP_FORS_TREES] do
    spForsField bits0 bits1 vals c
  let lvals ← B.stackBuf SP_H
  spLeafShifts bits1 bits2 lvals 0 SP_HEIGHT_0
  spLeafShifts bits1 bits2 lvals SP_MID SP_HEIGHT_1
  spLeafShifts bits1 bits2 lvals SP_TOP SP_HEIGHT_2
  let mut md0 ← spMdByte vals 0
  for i in [1:16] do
    let byte ← spMdByte vals i
    md0 ← val (md0 + byte)
  let mut md1 ← spMdByte vals 16
  for i in [17:SP_MD_BYTES] do
    let byte ← spMdByte vals i
    md1 ← val (md1 + byte)
  -- vals carries each tree's place across the trees (sp_fors_field), which the digest's bytes do not: take it out again, a constant per byte.
  let mut corr0 : E := 0
  let mut corr1 : E := 0
  for i in [0:SP_MD_BYTES] do
    let fc := 8 * i / SP_FORS_HEIGHT
    let pc : E :=
      if fc ≠ (8 * i + 7) / SP_FORS_HEIGHT then lit ((fc + 1) * 2 ^ (8 * i + 8 - SP_FORS_HEIGHT * (fc + 1))) * lit (2 ^ (8 * (i % 16)))
      else if 8 * i = SP_FORS_HEIGHT * fc then lit (fc * 256) * lit (2 ^ (8 * (i % 16)))
      else 0
    if i / 16 = 0 then corr0 := corr0 + pc else corr1 := corr1 + pc
  -- The tree index's middle byte, the top leaf's low byte; its high byte holds the top leaf's two high bits, then six unused ones.
  let treeMid ← val (lvals[SP_TOP] + Ex.v lvals[SP_TOP + 8] * GEN ^ 8)
  let mut pad := bits1[SP_TREE_HI_BIT + 7]
  for k in [1:SP_PAD_BITS] do
    pad ← val (bits1[SP_TREE_HI_BIT + 7 - k] + GEN * pad)
  d0[0] := md0 + corr0
  d0[1] := md1 + corr1 + (lvals[SP_TOP + 8] + pad * GEN ^ 2) * lit (2 ^ SP_TREE_HI_BIT) + treeMid * lit (2 ^ SP_TREE_MID_BIT)
  let unusedBytes ← B.stackBuf SP_UNUSED_BYTES
  hint_witness unusedBytes "sp_unused"
  let unused ← spFromBytes byteBits unusedBytes SP_UNUSED_BYTES
  let high ← val ((d1[0] + lvals[SP_MID] + Ex.v lvals[0] * GEN ^ 8 + unused * GEN ^ 16) * Y_INV)
  assert_in_k high unused
  -- ---- FORS: each tree's opening climbed to its root, then T_k over the roots ---- The FORS addresses are the bottom key's: its layer and tree, its leaf the key pair.
  let a0B ← val (lvals[SP_MID] * lit SP_TREE_MUL_0 + treeMid * lit SP_TREE_MUL_1 + lvals[SP_TOP + 8] * lit SP_TREE_MUL_2)
  let keyB ← val (lvals[0] * lit SP_KEY_MUL_0)
  let roots ← B.stackBuf SP_FORS_TREES
  let forsAt ← val (keyB + SP_FORS_TREE)
  for c in [0:SP_FORS_TREES] do
    spForsTree pp a0B forsAt bits0 bits1 vals roots c
  let forsPk ← B.stackBuf 1
  let rootsAt ← val (keyB + SP_FORS_ROOTS)
  let words ← (List.range (3 + SP_FORS_TREES)).mapM fun j => spWord pp a0B rootsAt roots 0 1 j
  keccak_cells words forsPk
  -- ---- the hypertree: each layer's one-time key signs what the layer below gives ---- The bottom key is in the digest's tree at its leaf; the middle key in that tree's top bits at its low byte; the top key in tree zero at the tree's top bits.
  let rootB ← B.stackBuf 1
  spLayer pp a0B keyB forsPk[0] byteBits bits1 bits2 lvals rootB 0 SP_HEIGHT_0
  let a0M ← val (SP_LAYER_MUL + treeMid * lit SP_TREE_MUL_0 + lvals[SP_TOP + 8] * lit SP_TREE_MUL_1)
  let keyM ← val (lvals[SP_MID] * lit SP_KEY_MUL_0)
  let rootM ← B.stackBuf 1
  spLayer pp a0M keyM rootB[0] byteBits bits1 bits2 lvals rootM SP_MID SP_HEIGHT_1
  let a0T : Nat := 2 * SP_LAYER_MUL
  let keyT ← val (treeMid * lit SP_KEY_MUL_0 + lvals[SP_TOP + 8] * lit SP_KEY_MUL_1)
  let root ← B.stackBuf 1
  spLayer pp a0T keyT rootM[0] byteBits bits1 bits2 lvals root SP_TOP SP_HEIGHT_2
  assert root[0] == pkRoot

end
end LeanVM.Guest.Program
