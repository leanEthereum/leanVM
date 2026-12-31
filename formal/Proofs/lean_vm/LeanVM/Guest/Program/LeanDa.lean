/-
  LeanVM.Guest.Program.LeanDa

  The guest's section "LeanDA".
-/

module

public import LeanVM.Guest.Program.StatementsAndClaimLists
public import LeanVM.Guest.Program.LeanPcsClaim

/-!
# LeanDA

Hash the encoded rows and build the membership vector from the challenge, then check their inner products. The external verifier derives the challenge from the root; recursion preserves both.

The functions come callee first (Lean's order); `daVerify`, at the end, is the entry.
-/

namespace LeanVM.Guest.Program

open LeanVM.Parameters LeanVM.Core LeanVM.Dsl

@[expose] public section

/-- g^(DA_MAX_ROWS - n) padding rows, for n_blob_g = g^n with 1 <= n <= DA_MAX_ROWS. The bounds on n are checked here; the quotient is the prover's, pinned by its product with n_blob_g. -/
guest_fn daPadding (nBlobG : Word) : Ex := do
  assert nBlobG != 1
  assert log nBlobG < DA_MAX_ROWS + 1
  return GEN ^ DA_MAX_ROWS / nBlobG

/-- offsets[LOG_CELL_SYMBOLS * h + j] = z_j Vhat_j at the cell index h's bits, for each factor j inside a cell: zero at h = 0, then one doubling per bit of h. Returns the pointer to the DA_CELLS rows of LOG_CELL_SYMBOLS offsets. -/
guest_fn daColumnOffsets (zs : Word) : Word := do
  let offsets ← B.heapBuf (DA_CELLS * LOG_CELL_SYMBOLS)
  for j in [0:LOG_CELL_SYMBOLS] do
    offsets[GEN ^ j] := 0
  for b in [0:DA_BLOCK_BITS] do
    -- Bit b's step of each factor: z_j times its Vhat_j's part at that bit.
    let steps ← B.heapBuf LOG_CELL_SYMBOLS
    for j in [0:LOG_CELL_SYMBOLS] do
      steps[GEN ^ j] := zs[GEN ^ j] * arrWord DA_VHAT_COLUMN (LOG_CELL_SYMBOLS * b + j)
    -- The rows below 2^b, copied 2^b rows on with bit b's step added.
    for xh in mul_range 1 (val (GEN ^ (2 ^ b))) carrying offsets, steps do
      let src ← val (offsets * xh ^ LOG_CELL_SYMBOLS)
      let shift := LOG_CELL_SYMBOLS * 2 ^ b
      for j in [0:LOG_CELL_SYMBOLS] do
        src[GEN ^ (shift + j)] := src[GEN ^ j] + steps[GEN ^ j]
  return offsets

/-- 1 + z_j Vhat_j(x) for each parent node n of a product tree over bits top, top - 1, ..., in heap order: j the bit n splits and x the point its path's bits make, DA_VHAT[base + n]. Returns the pointer to them. -/
guest_fn daFactors (top depth base : Nat) (zs : Word) : Word := do
  let factors ← B.heapBuf DA_CELL  -- the deepest tree's parents, the one inside a cell
  for d in [0:depth] do
    let z ← val zs[GEN ^ (top - d)]
    for y in [0:2 ^ d] do
      factors[GEN ^ (2 ^ d + y)] := z * arrWord DA_VHAT (base + 2 ^ d + y) + 1
  return factors

/-- The product tree below `root` over bits top, top - 1, ..., in heap order: node n's children 2n and 2n + 1 are n times its factor at the two values of the bit j it splits, factors[n] + shifts[j] and that plus z_j. Returns a pointer to its leaves. -/
guest_fn daExpand (top depth : Nat) (root factors zs shifts : Word) : Ex := do
  let nodes ← B.stackBuf (2 * DA_CELL)  -- the deepest tree's, the one inside a cell
  nodes[1] := root
  for d in [0:depth] do
    let z ← val zs[GEN ^ (top - d)]
    let shift ← val shifts[GEN ^ (top - d)]
    for y in [0:2 ^ d] do
      nodes[2 ^ (d + 1) + 2 * y] := nodes[2 ^ d + y] * (factors[GEN ^ (2 ^ d + y)] + shift)
      nodes[2 ^ (d + 1) + 2 * y + 1] := nodes[2 ^ (d + 1) + 2 * y] + nodes[2 ^ d + y] * z
  let leaves ← B.shifted (← B.addr nodes) 0
  return leaves * GEN ^ (2 ^ depth)

/-- L(x) = prod_(j < LOG_BLOB_SYMBOLS) (1 + z_j Vhat_j(x)), z_j = z^(2^j), as a binary tree over x's bits from the top down: factor j depends only on the bits from j up, so a node is its parent times one factor. The tree over the cell index runs once; each column expands the tree inside a cell from its leaf, its factors shifted by the cell index's part of each Vhat_j (da_column_offsets). Returns the powers z_j, the leaves of the tree over the cell index, the factors of the tree inside a cell and the column offsets, each a pointer. -/
guest_fn daVector (z : Word) : Word × Word × Word × Word := do
  let zs ← B.heapBuf DA_LOG_M
  let mut zj := z
  for j in [0:LOG_BLOB_SYMBOLS] do
    zs[GEN ^ j] := zj
    zj ← val (zj * zj)
  zs[GEN ^ LOG_BLOB_SYMBOLS] := 0  -- the top bit splits without a factor: the degree bound
  let aboveTop ← B.heapBuf DA_LOG_M  -- nothing sits above the tree over the cell index
  for j in [LOG_CELL_SYMBOLS:DA_LOG_M] do
    aboveTop[GEN ^ j] := 0
  let topFactors ← daFactors.call LOG_BLOB_SYMBOLS DA_BLOCK_BITS 0 zs
  let topLeaves ← daExpand.call LOG_BLOB_SYMBOLS DA_BLOCK_BITS 1 topFactors zs aboveTop
  let cellFactors ← daFactors.call (LOG_CELL_SYMBOLS - 1) LOG_CELL_SYMBOLS DA_CELLS zs
  let offsets ← daColumnOffsets.call zs
  return (zs, topLeaves, cellFactors, offsets)

/-- Column h's weights, once for every blob: the tree inside a cell expanded from the column's leaf of the tree above, its factors shifted by the column's offsets. Unrolled, so each pointer is into a callee's frame placed by this function. Returns the pointer to the DA_CELLS columns' weight pointers. -/
guest_fn daWeights (topLeaves cellFactors zs offsets : Word) : Word := do
  let weights ← B.heapBuf DA_CELLS
  for h in [0:DA_CELLS] do
    weights[GEN ^ h] := (← daExpand.call (LOG_CELL_SYMBOLS - 1) LOG_CELL_SYMBOLS topLeaves[GEN ^ h] cellFactors zs (offsets * GEN ^ (LOG_CELL_SYMBOLS * h)))
  return weights

/-- A symbol is a word of E whose top limb is zero, 16 bytes, so the hash and the inner product read the hinted cell as is: the hash pins its top limb. Returns the cell's digest, three cells in the odd layout, and its inner product with the weights at `lvals`. -/
guest_fn daVerifyCell (lvals : Word) : Word × Word × Word × Ex := do
  -- The cell is 2048 bytes, 128 cells: sixteen blocks, 136 cells, the padding's first byte in the cell after the symbols' and its last at the end of the last.
  let sym ← B.stackBuf (DA_CELL + 8)
  hint_witness sym[0:DA_CELL] "da_symbols"
  sym[DA_CELL] := LEAN_PCS_PAD
  for j in [1:7] do
    sym[DA_CELL + j] := 0
  sym[DA_CELL + 7] := LEAN_PCS_CLOSE_HI
  let mut s : FW := 0
  for e in [0:DA_CELL] do
    s ← fold (s + lvals[GEN ^ e] * sym[e])
  let st ← spongeBlocks sym DA_CELL_BLOCKS 1
  return (st[0], st[1], st[2], s)

/-- The internal levels of a Merkle tree whose leaves already sit at level 0 of `tree` (3 cells a node, a digest in the odd layout, level lvl at 6n - 6n//2**lvl). A node is H(left ‖ right), read from lane 1: the left child's cells as they lie, then the right child's lanes a lane earlier, its last two cells split into their limbs, then the padding. Returns the root's three cells. -/
guest_fn daLevels (n logN : Nat) (tree : Word) : Ex × Ex × Ex := do
  for lvl in [0:logN] do
    for xp in mul_range 1 (val (GEN ^ (n / 2 ^ (lvl + 1)))) carrying tree do
      let children ← val (tree * GEN ^ (6 * n - 6 * n / 2 ^ lvl) * xp ^ 6)
      let parent ← val (tree * GEN ^ (6 * n - 6 * n / 2 ^ (lvl + 1)) * xp ^ 3)
      let blk ← B.stackBuf 9
      for j in [0:3] do
        blk[j] := children[GEN ^ j]
      -- The right child (0, b0) (b1, b2) (b3, b4) as (b0, b1) (b2, b3) (b4, 0x1F).
      let (b1, b2) ← splitLimbs (← val children[GEN ^ 4])
      let (b3, b4) ← splitLimbs (← val children[GEN ^ 5])
      blk[3] := children[GEN ^ 3] * Y_INV + Y_TOWER * b1
      blk[4] := b2 + Y_TOWER * b3
      blk[5] := b4 + LEAN_PCS_PAD_HI
      blk[6] := 0
      blk[7] := 0
      blk[8] := LEAN_PCS_CLOSE_HI
      let st ← B.stackBuf KECCAK_STATE
      keccak_row blk[0:9] st (odd := 1) (out_odd := 1) (state := 1)
      for j in [0:3] do
        parent[GEN ^ j] := st[j]
  return (tree[GEN ^ (6 * n - 6)], tree[GEN ^ (6 * n - 5)], tree[GEN ^ (6 * n - 4)])

/-- One blob, cell by cell: cell log(xb)'s digest is leaf log(xb) of the blob's tree, and its inner product with the column's weights joins the running sum, which must end at zero. Returns the blob's root. Its region: its tree, then its running sum, a fresh write-once cell per column. -/
guest_fn daVerifyBlob (weights : Word) : Word × Word × Word := do
  let base ← B.heapBuf DA_REGION
  base[GEN ^ DA_SUM] := 0
  for xb in mul_range 1 (GEN ^ DA_CELLS) carrying weights, base do
    let (d0, d1, d2, s) ← daVerifyCell.call weights[xb]
    let chain ← val (base * xb)
    chain[GEN ^ (DA_SUM + 1)] := chain[GEN ^ DA_SUM] + s
    let leaf ← val (base * xb ^ 3)
    leaf[GEN ^ 0] := d0
    leaf[GEN ^ 1] := d1
    leaf[GEN ^ 2] := d2
  assert base[GEN ^ (DA_SUM + DA_CELLS)] == 0
  let (b0, b1, b2) ← daLevels.call DA_CELLS DA_BLOCK_BITS base
  return (b0, b1, b2)

/-- The padding rows' roots, past the n blobs' own: a constant root each, three cells, written without hashing anything. -/
guest_fn daPad (roots nBlobG gapG : Word) : Unit := do
  for xd in mul_range 1 gapG carrying roots, nBlobG do
    let pad ← val (roots * nBlobG ^ 3 * xd ^ 3)
    pad[GEN ^ 0] := DA_PAD_BLOB_0
    pad[GEN ^ 1] := DA_PAD_BLOB_1
    pad[GEN ^ 2] := DA_PAD_BLOB_2

/-- Returns the commitment H(tree root ‖ n), n a 32-byte word, three cells in the odd layout, and the membership challenge, one. The matrix always has DA_MAX_ROWS rows: a padding row's root is a constant, which the gap loop writes without hashing anything. The blob count and the challenge are advice: the count is range checked by `da_padding` and hashed into the commitment, the challenge bound by the external verifier, which derives it from the root. -/
guest_fn daVerify (tabs : Word) : Word × Word × Word × Word := do
  let nBlobG ← hint_witness "da_n_blobs"
  let gapG ← daPadding.call nBlobG
  -- The challenge, which `main` hashes into the DA claim's digest as its three lanes and a zero one.
  let z ← hint_witness "da_challenge"
  let (zs, topLeaves, cellFactors, offsets) ← daVector.call z
  let weights ← daWeights.call topLeaves cellFactors zs offsets
  -- The rows' roots: the tree over DA_MAX_ROWS leaves, three cells a node.
  let roots ← B.heapBufDyn (← val (GEN ^ (6 * DA_MAX_ROWS)))
  for xi in mul_range 1 nBlobG carrying weights, roots do
    let (b0, b1, b2) ← daVerifyBlob.call weights
    let slot ← val (roots * xi ^ 3)
    slot[GEN ^ 0] := b0
    slot[GEN ^ 1] := b1
    slot[GEN ^ 2] := b2
  daPad.call roots nBlobG gapG
  let (r0, r1, r2) ← daLevels.call DA_MAX_ROWS DA_LOG_MAX_ROWS roots
  let commitment ← B.stackBuf KECCAK_STATE
  -- The root read from lane 1, then the count n's bits, the window table's entry (n <= DA_MAX_ROWS, `da_padding`), its 24 zero bytes and the padding.
  keccak_row [r0, r1, r2, tabs[nBlobG], 0, LEAN_PCS_PAD, 0, 0, LEAN_PCS_CLOSE_HI] commitment (odd := 1) (out_odd := 1) (state := 1)
  return (commitment[0], commitment[1], commitment[2], z)

end
end LeanVM.Guest.Program
