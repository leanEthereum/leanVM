/-
  LeanVM.Guest.Program.LeanPcsOpeningProofs

  The guest's section "leanPCS opening proofs".
-/

module

public import LeanVM.Guest.Program.StackedWhirOpening
public import LeanVM.Guest.Program.LeanPcsClaim

/-!
# leanPCS opening proofs

`lean_pcs_open` verifies one opening proof as lean_pcs::verify does: `lean_pcs_level` runs a level before the final one, `lean_pcs_final` the final one, `lean_pcs_glued` a level's weights at the closing point. A level's tree is checked by `lean_pcs_tree`: a hinted cap (`lean_pcs_cap`), then each query's row hashed up its path into it (`lean_pcs_queries`).
-/

namespace LeanVM.Guest.Program

open LeanVM.Parameters LeanVM.Core LeanVM.Dsl

@[expose] public section

/-- A level-0 row: its leaf's cells hinted, two of its 2^LEAN_PCS_FOLD_0 lanes of K each, and hashed, the padding's two bytes in cells of their own: the KECCAK hashing a cell pins its top limb to zero, so it is two words of K. Leaves in the query's fold cell the row folded at the level's challenges, whose weights are at `eqw` (`level0_fold`). Returns a pointer to the leaf's node. -/
guest_fn leanPcsLeaf0 (eqw query : Word) : Word := do
  -- The leaf is 8 LANES_0 = 512 bytes, 32 cells: four blocks, 34 cells, the padding's first byte in the cell after the lanes' and its last at the end of the next.
  let cells ← B.stackBuf (LANES_0 / 2 + 2)
  hint_witness cells[0:LANES_0 / 2] "lean_pcs_rows"  -- advice, pinned by the leaf's hash, which its path carries to the root
  cells[LANES_0 / 2] := LEAN_PCS_PAD
  cells[LANES_0 / 2 + 1] := LEAN_PCS_CLOSE_HI
  let st ← spongeBlocks cells 4 1
  query[GEN ^ Q_FOLD] := (← level0Fold cells (← level0LoadWeights eqw) 0)
  let leaf ← B.shifted (← B.addr st) 0
  return leaf

/-- A later level's row: its leaf's cells hinted, three for every two lanes of E, and hashed; the lanes folded into the query's fold cell (`ext_row_fold`). Returns a pointer to the leaf's node. -/
guest_fn leanPcsLeaf1 (eqw query : Word) : Word := do
  -- The leaf is 24 LEAN_PCS_ROW = 768 bytes, 48 cells: six blocks, 51 cells, the padding's first byte in the cell after the row's and its last at the end of the third.
  let cells ← B.stackBuf (LEAN_PCS_ROW_CELLS + 3)
  hint_witness cells[0:LEAN_PCS_ROW_CELLS] "lean_pcs_rows"  -- advice, pinned by the leaf's hash, which its path carries to the root
  cells[LEAN_PCS_ROW_CELLS] := LEAN_PCS_PAD
  cells[LEAN_PCS_ROW_CELLS + 1] := 0
  cells[LEAN_PCS_ROW_CELLS + 2] := LEAN_PCS_CLOSE_HI
  let st ← spongeBlocks cells 6 1
  query[GEN ^ Q_FOLD] := (← extRowFold cells eqw LEAN_PCS_ROW)
  let leaf ← B.shifted (← B.addr st) 0
  return leaf

/-- The first `levels` levels of a window, from the node at `node`, their order bits k's: each hashes its node with its hinted sibling, on the side the bit names, into the node above. A node on the left goes as it lies, in the odd layout, before its sibling's cells and the padding. A node on the right follows its sibling's cells in the even layout, its first lane beside the sibling's last. Writes the window's run `run`. -/
inline_fn shakeLevels (run : List V) (node : Word) (k levels : Nat) : Unit := do
  for j in [0:3] do
    run[j] := node[GEN ^ j]
  for r in [0:levels] do
    let at_ := LEAN_PCS_BLK * r
    let sib := at_ + LEAN_PCS_SIB
    hint_witness run[sib:sib + 3] "lean_pcs_siblings"  -- advice, pinned by the hash above, up to the cap
    let last := run[sib + 1]
    assert_in_k last last
    if (k / 2 ^ r) % 2 = 0 then
      run[sib + 3] := last + LEAN_PCS_PAD_HI
      run[sib + 4] := 0
      run[sib + 5] := 0
      keccak_row [run[at_], run[at_ + 1], run[at_ + 2], run[sib], run[sib + 2], run[sib + 3], run[sib + 4], run[sib + 5], LEAN_PCS_CLOSE_HI] run[at_ + LEAN_PCS_BLK:at_ + LEAN_PCS_BLK + KECCAK_STATE] (odd := 1) (out_odd := 1) (state := 1)
    else
      run[sib + 3] := run[at_ + 2]
      run[sib + 4] := LEAN_PCS_PAD
      run[sib + 5] := 0
      run[sib + 6] := 0
      keccak_row [run[sib], run[sib + 2], last + run[at_], run[at_ + 1], run[sib + 3], run[sib + 4], run[sib + 5], run[sib + 6], CLOSE] run[at_ + LEAN_PCS_BLK:at_ + LEAN_PCS_BLK + KECCAK_STATE] (out_odd := 1) (state := 1)

/-- A window of a path, QW levels whose order bits are k's, from the node at `node`. Returns a pointer to its run. -/
guest_fn shakeWindow (k : Nat) (node : Word) : Word := do
  let run ← B.stackBuf LEAN_PCS_RUN
  shakeLevels run node k QW
  let p ← B.shifted (← B.addr run) 0
  return p

/-- A path's part of a window: its first L levels, whose order bits are k's, for a = 2^L - 2 + k. Returns a pointer to its run. -/
guest_fn shakePart (a : Nat) (node : Word) : Word := do
  let run ← B.stackBuf LEAN_PCS_RUN
  let levels := (a + 2).log2
  shakeLevels run node (a + 2 - 2 ^ levels) levels
  let p ← B.shifted (← B.addr run) 0
  return p

/-- A path's first w windows from its leaf's node, each window's order bits a dispatch; their runs into `rec`. Returns a pointer to the node above them, the leaf's for none. -/
inline_fn leanPcsWalk (leaf wins rec : Word) (w : Nat) : Shifted := do
  let mut up : Shifted := Shifted.of leaf
  for v in [0:w] do
    let window ← val wins[GEN ^ v]
    assert log window < LEAN_PCS_WINDOW_ARMS
    let walked ← vm_dispatch log window with k < LEAN_PCS_WINDOW_ARMS => shakeWindow k (up)
    rec[GEN ^ v] := walked
    up := ⟨walked, LEAN_PCS_TOP⟩
  return up

/-- The node (0, d0) (d1, d2) (d3, d4) and the sibling (d0, d1) (d2, d3) (d4, 0) are one digest: the sibling's first two cells split into their limbs, which weigh back to the node's cells. Returns nothing. -/
guest_fn leanPcsSameDigest (n0 n1 n2 s0 s1 s2 : Word) : Unit := do
  let (a0, a1) ← splitLimbs s0
  let (a2, a3) ← splitLimbs s1
  assert n0 == Y_TOWER * a0
  assert n1 == a1 + Y_TOWER * a2
  assert n2 == a3 + Y_TOWER * s2

/-- The position of windows `wins` follows that of `owins`, and they part at bit b of window i: the same `above` windows above it, the cap leaf's index the last of them, and the same bits of it above b, which is 0 there and 1 here (`exponent_tables`' split tables). Returns g^(the window's bits above b). -/
inline_fn leanPcsParted (owins wins tabs : Word) (i above b : Nat) : Word := do
  for j in [i + 1:i + 1 + above] do
    assert wins[GEN ^ j] == owins[GEN ^ j]
  let there ← val (tabs * owins[GEN ^ i])
  let here ← val (tabs * wins[GEN ^ i])
  let upper ← val here[GEN ^ (SPLIT_TAB + SPLIT_TAB_LEN + 2 ^ QW * b)]
  assert upper == there[GEN ^ (SPLIT_TAB + 2 ^ QW * b)]
  return upper

/-- A path of w windows that no earlier one meets below the cap: the first of all, c = LEAN_PCS_TIE_FIRST, the one the level's walk counter xi = g^0 opens, or one whose cap leaf's index is above that of the path before. It is hashed whole, up to its cap leaf, no earlier position's: the leaf's flag, which the cap check carries to the root, and its digest, which the path's top node must be. -/
inline_fn leanPcsReach (leaf rec prev xi cap flags : Word) (c w : Nat) : Unit := do
  let wins ← val rec[GEN ^ REC_WINS]
  let index ← val wins[GEN ^ w]
  if c = LEAN_PCS_TIE_FIRST then
    assert xi == GEN ^ 0
  else
    let pwins ← val prev[GEN ^ REC_WINS]
    -- log pwins[w] < log index: the bound's g⁻¹ multiple first, then the value
    let bound ← val (index * INV_GEN)
    discard <| B.rangeCheckK (← val pwins[GEN ^ w]) bound
  let top ← leanPcsWalk leaf wins rec w
  let flag ← val (flags * index)
  flag[GEN ^ 0] := 1
  let node ← val (cap * index ^ 3)
  for j in [0:3] do
    node[GEN ^ j] := top[GEN ^ j]
  rec[GEN ^ REC_REST] := GEN ^ 0

/-- A path of w windows at the position of the one before it, `prev`: its windows, the cap leaf's index the last, its row's fold and its leaf's node are the other's. It hashes no level. Its hinted row is bound by that digest and that fold only: the rows themselves are not compared. -/
inline_fn leanPcsSame (leaf rec prev : Word) (w : Nat) : Unit := do
  let wins ← val rec[GEN ^ REC_WINS]
  let pwins ← val prev[GEN ^ REC_WINS]
  for j in [0:w + 1] do
    assert wins[GEN ^ j] == pwins[GEN ^ j]
  assert rec[GEN ^ REC_FOLD] == prev[GEN ^ REC_FOLD]
  let pleaf ← val prev[GEN ^ REC_LEAF]
  for j in [0:3] do
    assert leaf[GEN ^ j] == pleaf[GEN ^ j]
  rec[GEN ^ REC_REST] := GEN ^ (QW * w)

/-- A path of w windows that parts from the one before it, `prev`, d levels below the cap's leaves, at bit b of window i. It is hashed up to its node at that level only, which must be the sibling an earlier path, the owner, hinted there (`lean_pcs_same_digest`). The owner is hinted as g^(its place in the level's walk): it comes before this path, its rest is at most d, so it hashed that level, and the two positions part at the same bit, the owner's to the left. The owner hashed their parent from its own node and that sibling, so this node is authenticated as the sibling is. Each such step goes to an earlier path and a higher level, and the first path is hashed up to the cap, so the chain ends at a cap leaf. The honest owner is the last path before this one whose rest is at most d. -/
inline_fn leanPcsMerge (leaf rec prev links xi tabs : Word) (d w : Nat) : Unit := do
  let above := d / QW
  let i := w - 1 - above
  let b := QW - 1 - d % QW
  let wins ← val rec[GEN ^ REC_WINS]
  let upper ← leanPcsParted (← val prev[GEN ^ REC_WINS]) wins tabs i (above + 1) b
  let owner ← hint_witness "lean_pcs_owners"  -- advice, pinned by the three checks on the owner below
  assert log owner < log xi
  let orec ← val (links * (owner * GEN) ^ LEAN_PCS_REC)
  assert log orec[GEN ^ REC_REST] < d + 1
  let _again ← leanPcsParted (← val orec[GEN ^ REC_WINS]) wins tabs i (above + 1) b  -- for its checks: the value is not read
  let mut node ← leanPcsWalk leaf wins rec i
  if b ≠ 0 then
    let part ← if b + 1 = QW then val (wins[GEN ^ i] * INV_GEN * INV_GEN) else do
      let mut power := upper
      for _ in [0:b + 1] do
        power ← val (power * power)
      val (wins[GEN ^ i] / power * INV_GEN * INV_GEN)
    assert log part < LEAN_PCS_PART_ARMS
    let run ← vm_dispatch log part with a < LEAN_PCS_PART_ARMS => shakePart a (node)
    rec[GEN ^ i] := run
    node := ⟨run, LEAN_PCS_BLK * b⟩
  let orun ← val orec[GEN ^ i]
  let sib := LEAN_PCS_BLK * b + LEAN_PCS_SIB
  leanPcsSameDigest.call node[GEN ^ 0] node[GEN ^ 1] node[GEN ^ 2] orun[GEN ^ sib] orun[GEN ^ (sib + 2)] orun[GEN ^ (sib + 1)]
  rec[GEN ^ REC_REST] := GEN ^ (d + 1)

/-- A query's path of w windows from its leaf's node, by its tie c to the path before it in position order, `prev`. Returns 0. -/
guest_fn leanPcsPath (c w : Nat) (leaf rec prev links xi tabs cap flags : Word) : Ex := do
  if c = LEAN_PCS_TIE_FIRST ∨ c = LEAN_PCS_TIE_CAP then
    leanPcsReach leaf rec prev xi cap flags c w
  else if c = LEAN_PCS_TIE_SAME then
    leanPcsSame leaf rec prev w
  else
    leanPcsMerge leaf rec prev links xi tabs (c - LEAN_PCS_TIE_LEVEL) w
  return 0

/-- The cap node at `node` is the hash of its children, the six cells at `kid`: the left one as it lies, the right one's lanes moved to the even layout, before the padding. Each child's first cell holds its first lane in its high limb and nothing below it. Returns nothing. -/
guest_fn leanPcsCapNode (node kid : Word) : Unit := do
  let l0 ← val kid[GEN ^ 0]
  let r0 ← val (kid[GEN ^ 3] * Y_INV)
  assert_in_k (← val (l0 * Y_INV)) r0
  let (r1, r2) ← splitLimbs (← val kid[GEN ^ 4])
  let (r3, r4) ← splitLimbs (← val kid[GEN ^ 5])
  let tail ← B.stackBuf 4
  tail[0] := r2 + Y_TOWER * r3
  tail[1] := r4 + LEAN_PCS_PAD_HI
  tail[2] := 0
  tail[3] := 0
  let out ← B.stackBuf KECCAK_STATE
  for j in [0:3] do
    out[j] := node[GEN ^ j]
  keccak_row [l0, kid[GEN ^ 1], kid[GEN ^ 2], r0 + Y_TOWER * r1, tail[0], tail[1], tail[2], tail[3], LEAN_PCS_CLOSE_HI] out (odd := 1) (out_odd := 1) (state := 1)

/-- A tree's top levels, down to its nodes_g = g^(2^depth) cap leaves: node x's digest at cells 3 x to 3 x + 3 of `cap`, the root x = 1, and its flag at cell x of `flags` (`lean_pcs_cap_hints`). A flagged node is the hash of its children. An unflagged one pins its children's flags to zero, so a flagged node's parent is flagged too, up to the root, which is always hashed. The queries flag the cap leaves they reach (`lean_pcs_reach`). Returns nothing. -/
guest_fn leanPcsCap (cap flags nodesG : Word) : Unit := do
  for xn in mul_range GEN nodesG carrying flags, cap do
    let kids ← val (xn * xn)
    vm_if flags[xn] != 0 then
      leanPcsCapNode.call (cap * xn ^ 3) (cap * kids ^ 3)
    else
      let kflag ← val (flags * kids)
      kflag[GEN ^ 0] := 0
      kflag[GEN] := 0

/-- A cap of `depth` levels below the root, in two buffers: node x's digest at cells 3 x to 3 x + 3 of cap, the root x = 1, and its flag at cell x of flags. Every digest and every flag below the root's are hinted, and the root's flag is 1: it is always hashed. Nothing reads the cells below the root's, which are 0. `lean_pcs_cap` checks every flagged node against its children. Returns cap, then the pointers to its leaves' digests and flags. -/
guest_fn leanPcsCapHints (depth : Nat) : Word × Ex × Ex := do
  let cap ← B.heapBufDyn (← val (GEN ^ (3 * 2 ^ (depth + 1))))
  let flags ← B.heapBufDyn (← val (GEN ^ (2 ^ (depth + 1))))
  cap[GEN ^ 0] := 0
  flags[GEN ^ 0] := 0
  flags[GEN] := 1
  hint_witness cap[3:3 * 2 ^ (depth + 1)] "lean_pcs_caps"  -- advice, pinned by `lean_pcs_cap`'s hashes up to the root the transcript carries
  hint_witness flags[2:2 ^ (depth + 1)] "lean_pcs_cap_active"
  let nodesG : Ex := GEN ^ (2 ^ depth)
  leanPcsCap.call cap flags nodesG
  return (cap, cap * GEN ^ (3 * 2 ^ depth), flags * nodesG)

/-- A level's n_g = g^n queries, each opened once (`open_query`), in the order of their positions: its row hashed (`lean_pcs_leaf0` at level 0, base = 1), then its path, of w windows below the cap, by its hinted tie g^met to the path before it (`lean_pcs_path`), below LEAN_PCS_TIE_LEVEL + QW w. A path's record follows the one before it in links. The first one's follows a record whose windows pointer is 0, through which no tie but LEAN_PCS_TIE_FIRST can read. Returns 0. -/
guest_fn leanPcsQueries (base w : Nat) (cap flags eqw queries tabs nG : Word) : Ex := do
  let links ← B.heapBufDyn (← val ((nG * GEN) ^ LEAN_PCS_REC))
  links[GEN ^ REC_WINS] := 0
  let nLast ← val (nG * INV_GEN)
  let ties := LEAN_PCS_TIE_LEVEL + QW * w
  for xi in mul_range 1 nG carrying links, queries, nLast, eqw, tabs, cap, flags do
    let prev ← val (links * xi ^ LEAN_PCS_REC)
    let record : Shifted := ⟨prev, LEAN_PCS_REC⟩
    let (query, met) ← openQuery queries nLast xi
    let leaf ← if base = 1 then leanPcsLeaf0.call eqw query else leanPcsLeaf1.call eqw query
    record[GEN ^ REC_WINS] := query[GEN ^ Q_WINS]
    record[GEN ^ REC_FOLD] := query[GEN ^ Q_FOLD]
    record[GEN ^ REC_LEAF] := leaf
    assert log met < ties
    let _tied ← vm_dispatch log met with c < ties => leanPcsPath c w (leaf, record, prev, links, xi, tabs, cap, flags)
  return 0

/-- A level's tree: its cap hinted and checked up to its root, and its queries opened and walked into it, which leaves every query's fold in its cell. An opened row folds by the level's challenges: level 0's by its weights (`level0Weights`, base = 1), a later level's by their eq table. capsel = g^(depth - LEAN_PCS_CAP_MIN). Returns the root's node. -/
guest_fn leanPcsTree (base folds : Nat) (queries alphas tabs nG capsel wsel : Word) : Ex × Ex × Ex := do
  let eqw : Shifted ← if base = 1 then do
      let weights ← B.heapBufDyn (← val (GEN ^ EQW_0))
      level0Weights (Shifted.of alphas) weights
      pure (Shifted.of weights)
    else do
      let eqs ← B.heapBufDyn (← val (GEN ^ (2 ^ (folds + 1) - 2)))
      eqtree (Shifted.of alphas) eqs folds
      pure ⟨eqs, 2 ^ folds - 2⟩
  assert log capsel < LEAN_PCS_CAPS
  assert log wsel < LEAN_PCS_WINDOWS
  let (cap, leaves, reached) ← vm_dispatch log capsel with c < LEAN_PCS_CAPS => leanPcsCapHints (c + LEAN_PCS_CAP_MIN) ()
  let _opened ← vm_dispatch log wsel with w < LEAN_PCS_WINDOWS => leanPcsQueries base (w + 1) (leaves, reached, eqw, queries, tabs, nG)
  return (cap[GEN ^ 3], cap[GEN ^ 4], cap[GEN ^ 5])

/-- `plain_round` with a grind of nbits bits before its challenge: the nonce is the round's third word, and its permutation draws the challenge. Returns the permutation's output, h(r) and r. -/
inline_fn leanPcsGrindRound (sp cursor claim : Word) (tabs : Shifted) (nbits : Nat) : List V × Word × Word := do
  let rate ← B.stackBuf 8
  let (c0, cursor) ← fsNext rate 0 (Shifted.of cursor)
  let (c2, cursor) ← fsNext rate 1 cursor
  let nxt ← fsAbsorbNonce sp rate 2 (← val cursor[GEN ^ 0])
  let (r, powLane) ← challengeLanes nxt
  grindCheck powLane tabs nbits
  return (nxt, ← val (c0 + r * (claim + (1 + r) * c2)), r)

/-- A level's rounds_g = g^rounds fold rounds, each after a grind of nbits bits, none when nbits is 0: the challenges into `alphas`. Returns the sponge, the cursor and the claim after them. -/
guest_fn leanPcsFoldRounds (nbits : Nat) (fs0 cursor claim alphas tabs roundsG : Word) : Ex × Word × Ex := do
  let chain ← B.heapBufDyn (← val ((roundsG * GEN) ^ PAIR_SLOTS))
  chain[GEN ^ 0] := fs0
  chain[GEN ^ 1] := claim
  for xr in mul_range 1 roundsG carrying chain, cursor, tabs, alphas do
    let rd ← val (chain * xr ^ PAIR_SLOTS)
    if nbits = 0 then
      let (fs, _cur, folded, alpha) ← plainRound.call rd[GEN ^ 0] (cursor * xr ^ 2) rd[GEN ^ 1]
      rd[GEN ^ 2] := fs
      rd[GEN ^ 3] := folded
      alphas[xr] := alpha
    else
      let sp ← val rd[GEN ^ 0]
      let at_ ← val (cursor * xr ^ 3)
      let (nxt, folded, alpha) ← leanPcsGrindRound sp at_ (← val rd[GEN ^ 1]) (Shifted.of tabs) nbits
      fsStore (Shifted.of rd) 2 1 nxt
      rd[GEN ^ 3] := folded
      alphas[xr] := alpha
  let end_ ← val (chain * roundsG ^ PAIR_SLOTS)
  let after ← if nbits = 0 then val (cursor * roundsG ^ 2) else val (cursor * roundsG ^ 3)
  return (end_[GEN ^ 0], after, end_[GEN ^ 1])

/-- x^n for n_g = g^n, n below 2^LEAN_PCS_Q_BITS: n's bits are advice, pinned by rebuilding g^n from them. Returns x^n. -/
guest_fn leanPcsPower (x nG : Word) : Word := do
  let bits ← B.stackBuf LEAN_PCS_Q_BITS
  hint_bits_exp bits nG LEAN_PCS_Q_BITS  -- advice, pinned below: each a bit, and together the exponent
  let mut rebuilt : FW := 1
  let mut power : FW := 1
  let mut square : Word := x
  for k in [0:LEAN_PCS_Q_BITS] do
    let b := bits[k]
    bits[k] := b * b  -- written again: b = b^2, so it is 0 or 1
    rebuilt ← fold (rebuilt * (1 + b * (1 + GEN ^ (2 ^ k))))
    power ← fold (power * (1 + b * (1 + square)))
    square ← val (square * square)
  assert rebuilt == nG
  return (← power.val)

set_option maxHeartbeats 4000000 in
/-- A level before the final one, from its record `lv` and its shape `ls`: its fold rounds, whose challenges go to `pt`; the next level's root, the out-of-domain point and value, the query nonce; its positions and its batching challenge lam; its tree, whose root is the one the transcript carries. Leaves in `lv` what `lean_pcs_glued` reads, and in the next record what the next level starts from: the claim takes lam times the out-of-domain value here, and lam^2 times the query batch in `lean_pcs_glued`. Returns nothing. -/
guest_fn leanPcsLevel (base folds : Nat) (lv ls pt tabs : Word) : Unit := do
  let fs0 ← val lv[GEN ^ LV_FS]
  let cursor ← val lv[GEN ^ LV_CURSOR]
  let claim ← val lv[GEN ^ LV_CLAIM]
  let grindG ← val ls[GEN ^ LS_GRIND]
  let stored ← val ls[GEN ^ LS_SQZ]
  let musel ← val ls[GEN ^ LS_MUSEL]
  let pair ← val ls[GEN ^ LS_PAIR]
  let nG ← val ls[GEN ^ LS_Q]
  let wsel ← val ls[GEN ^ LS_W]
  let ood ← B.heapBuf LEAN_PCS_MU_CAP
  let queries ← B.heapBuf (4 * LIG_POS_CAP)
  assert log grindG < LEAN_PCS_GRIND_ARMS
  assert log musel < LEAN_PCS_MUS
  assert log pair < LEAN_PCS_PAIRS
  assert log stored < LEAN_PCS_SQZ_CAP - 2
  let sqzG : Shifted := ⟨stored, 2⟩
  assert log nG < LEAN_PCS_Q_CAP
  let (fs0, cursor, claim) ← vm_dispatch log grindG with b < LEAN_PCS_GRIND_ARMS => leanPcsFoldRounds b (fs0, cursor, claim, pt, tabs, GEN ^ folds)
  let rate ← B.stackBuf 8
  let (rootLo, cursor) ← fsNext rate 0 (Shifted.of cursor)
  let (rootHi, cursor) ← fsNextCell rate 1 cursor
  let (sz, zFirst) ← squeeze fs0 rate 2
  let zp ← vm_dispatch log musel with m < LEAN_PCS_MUS => squeezePointFrom (m + LEAN_PCS_LEVEL_MU_MIN) (Ex.act (Sponge.ptrVal (.state sz)), zFirst, ood)
  let rate ← B.stackBuf 8
  let (oodY, cursor) ← fsNext rate 0 cursor
  let sq ← fsAbsorbNonce zp rate 1 (← val cursor[GEN ^ 0])
  let cursor : Shifted := ⟨cursor.base, cursor.exp + 1⟩
  let (word0, pow0) ← challengeLanes sq
  grindCheck pow0 (Shifted.of tabs) QUERY_GRIND_BITS
  let fs0 ← vm_dispatch log pair with p < LEAN_PCS_PAIRS => levelPositions (arrInt LEAN_PCS_PAIR_DEPTH p) (arrInt LEAN_PCS_PAIR_CAP p) (word0, Ex.act (Sponge.ptrVal (.state sq)), queries, tabs, sqzG)
  let noRate ← B.stackBuf 8
  let (sl, lam) ← squeeze fs0 noRate 0
  let lamInv ← val (1 / (lam + Ex.act (isZero.call lam)))  -- any value at lam = 0, which scales every use
  let (r0, r1, r2) ← leanPcsTree.call base folds queries pt tabs nG ls[GEN ^ LS_CAP] wsel
  assert lv[GEN ^ LV_ROOT_LO] == r0 * Y_INV + r1 * Y_TOWER
  assert lv[GEN ^ LV_ROOT_HI] == r2
  lv[GEN ^ LV_QUERIES] := queries
  lv[GEN ^ LV_LAM] := lam
  lv[GEN ^ LV_LAM_INV] := lamInv
  lv[GEN ^ LV_SCALE] := lam * lam * Ex.act (leanPcsPower.call lam nG)
  lv[GEN ^ LV_OOD] := ood
  let nxt : Shifted := ⟨lv, LEAN_PCS_LV⟩
  fsStore nxt LV_FS 1 sl
  nxt[GEN ^ LV_CURSOR] := cursor
  nxt[GEN ^ LV_CLAIM] := claim + lam * oodY
  nxt[GEN ^ LV_ROOT_LO] := rootLo
  nxt[GEN ^ LV_ROOT_HI] := rootHi

/-- The final level's n_g = g^n queries, each a check against the final polynomial of yr variables at `msg` (`final_folds`), which is scaled first (`scale_final_msg`). Returns 0. -/
guest_fn leanPcsFinalFolds (yr : Nat) (queries msg nG : Word) : Ex := do
  let hs ← B.heapBuf (2 ^ yr)
  scaleFinalMsg msg hs yr (yr * (yr + 1) / 2)
  finalFolds.call yr queries hs nG
  return 0

/-- The closing sumcheck over the yr variables of the final polynomial at `msg`, its challenges into `tail`. Returns the claim after it and the polynomial at those challenges (`fold_final_msg`). -/
guest_fn leanPcsClosing (yr : Nat) (fs0 cursor claim tail msg : Word) : Word × Word := do
  let mut fs0 := fs0
  let mut cursor := cursor
  let mut claim := claim
  for j in [0:yr] do
    let (fsNext_, cursorNext, claimNext, r) ← plainRound.call fs0 cursor claim
    fs0 := fsNext_
    cursor := cursorNext
    claim := claimNext
    tail[GEN ^ j] := r
  let atTail ← foldFinalMsg.call yr msg tail
  return (claim, atTail)

set_option maxHeartbeats 4000000 in
/-- The final level, from its record `lv` and its shape `ls`: its fold rounds, whose challenges go to `pt`; the final polynomial of yrsel = g^(variables - 1) variables and the query nonce; its positions and its tree, each query a check against the polynomial (`final_folds`); the closing sumcheck, whose challenges follow the level's in `pt`. Returns the closing claim and the final polynomial at the closing point. -/
guest_fn leanPcsFinal (lv ls pt tabs yrsel : Word) : Word × Word := do
  let fs0 ← val lv[GEN ^ LV_FS]
  let cursor ← val lv[GEN ^ LV_CURSOR]
  let claim ← val lv[GEN ^ LV_CLAIM]
  let grindG ← val ls[GEN ^ LS_GRIND]
  let stored ← val ls[GEN ^ LS_SQZ]
  let pair ← val ls[GEN ^ LS_PAIR]
  let nG ← val ls[GEN ^ LS_Q]
  let wsel ← val ls[GEN ^ LS_W]
  let finalMsg ← B.heapBuf (2 ^ LEAN_PCS_YR_CAP)
  let queries ← B.heapBuf (4 * LIG_POS_CAP)
  assert log grindG < LEAN_PCS_GRIND_ARMS
  assert log yrsel < LEAN_PCS_YR_CAP
  assert log pair < LEAN_PCS_PAIRS
  assert log stored < LEAN_PCS_SQZ_CAP - 2
  let sqzG : Shifted := ⟨stored, 2⟩
  assert log nG < LEAN_PCS_Q_CAP
  let (fs0, cursor, claim) ← vm_dispatch log grindG with b < LEAN_PCS_GRIND_ARMS => leanPcsFoldRounds b (fs0, cursor, claim, pt, tabs, GEN ^ LEAN_PCS_FOLD)
  let (word0, pow0, fs0, cursor) ← vm_dispatch log yrsel with y < LEAN_PCS_YR_CAP => openingMessage (2 ^ (y + 1)) 1 (fs0, cursor, finalMsg)
  grindCheck pow0 (Shifted.of tabs) QUERY_GRIND_BITS
  let fs0 ← vm_dispatch log pair with p < LEAN_PCS_PAIRS => levelPositions (arrInt LEAN_PCS_PAIR_DEPTH p) (arrInt LEAN_PCS_PAIR_CAP p) (word0, fs0, queries, tabs, sqzG)
  let (r0, r1, r2) ← leanPcsTree.call 0 LEAN_PCS_FOLD queries pt tabs nG ls[GEN ^ LS_CAP] wsel
  assert lv[GEN ^ LV_ROOT_LO] == r0 * Y_INV + r1 * Y_TOWER
  assert lv[GEN ^ LV_ROOT_HI] == r2
  let _checked ← vm_dispatch log yrsel with y < LEAN_PCS_YR_CAP => leanPcsFinalFolds (y + 1) (queries, finalMsg, nG)
  let tail : Shifted := ⟨pt, LEAN_PCS_FOLD⟩
  let (claim, yrAtTail) ← vm_dispatch log yrsel with y < LEAN_PCS_YR_CAP => leanPcsClosing (y + 1) (fs0, cursor, claim, tail, finalMsg)
  return (claim, yrAtTail)

/-- The inverses of the subspace-vanishing values of mu columns, into `invs`. Returns 0. -/
guest_fn leanPcsVanishInvs (mu : Nat) (invs : Word) : Ex := do
  for t in [0:mu] do
    invs[GEN ^ t] := arrWord VANISH_INVS_BY_COLS (mu * (mu + 1) / 2 + t)
  return 0

/-- A level's column weight prod_t (1 + c_t (1 + What_t(x))) over its mu_g = g^mu challenges c_t at `pts`, factored as in `open_stacked`: b_t = c_t invs_t comes out of every factor, which leaves row[t] = (1 + c_t) / b_t for `level_residual`, and the b_t scale the level's sum once. Returns scale times the b_t, the product of the challenges, and whether that is zero: then every division takes 1, the scale is zero, and `level_residual_slow` sums the level. -/
guest_fn leanPcsBasisRow (pts row invs scale muG : Word) : Ex × Word × Word := do
  let ac ← B.heapBufDyn (← val (muG * GEN))
  let sc ← B.heapBufDyn (← val (muG * GEN))
  ac[GEN ^ 0] := GEN ^ 0
  for xt in mul_range 1 muG carrying ac, pts do
    let next ← val (ac[xt] * pts[xt])
    ac[xt * GEN] := next
  let after ← val ac[muG]
  let zero ← isZero.call after
  let nonzero ← val (1 + zero)
  sc[GEN ^ 0] := scale
  for xt in mul_range 1 muG carrying pts, invs, row, nonzero, zero, sc do
    let c ← val pts[xt]
    let b ← val (c * invs[xt])
    let weight ← val ((1 + c) * (1 / (b * nonzero + zero)))
    row[xt] := weight
    let scaled ← val (sc[xt] * b)
    sc[xt * GEN] := scaled
  return (sc[muG], after, zero)

/-- `level_residual_slow` on a level of mu variables, its challenges the mu cells at `pts`: the last yr of them are the run that function takes second. Returns its sum. -/
guest_fn leanPcsResidualSlow (mu yr : Nat) (queries pts lam zero batchesG restG : Word) : Ret := do
  return Ret.into fun out =>
    call_into (levelResidualSlow (mu - yr) yr (mu * (mu + 1) / 2)) [queries, pts, pts * GEN ^ (mu - yr), lam, zero, batchesG, restG] [out]

/-- A level's glued claims at the closing point, whose coordinates after the level's folds are at `pts`, 1 + them at `pts1`: its out-of-domain claim's eq weight times lam, and its query batch's weight (`level_residual`, or `level_residual_slow` on a zero challenge) times lam^2. Adds them to the running weight, acc[0], into acc[2], and the batch's row folds, scaled by the challenges drawn after the level, to the running claim, acc[1], into acc[3]. Returns nothing. -/
guest_fn leanPcsGlued (lv ls pts pts1 acc : Word) : Unit := do
  let queries ← val lv[GEN ^ LV_QUERIES]
  let lam ← val lv[GEN ^ LV_LAM]
  let lamInv ← val lv[GEN ^ LV_LAM_INV]
  let scale ← val lv[GEN ^ LV_SCALE]
  let ood ← val lv[GEN ^ LV_OOD]
  let musel ← val ls[GEN ^ LS_MUSEL]
  let muG ← val ls[GEN ^ LS_MU]
  let qb ← val ls[GEN ^ LS_QB]
  let qr ← val ls[GEN ^ LS_QR]
  let invs ← B.heapBuf LEAN_PCS_MU_CAP
  let row ← B.heapBuf LEAN_PCS_MU_CAP
  let oc ← B.heapBuf (LEAN_PCS_MU_CAP + 1)
  assert log musel < LEAN_PCS_MUS
  assert log muG < LEAN_PCS_MU_CAP
  assert log qb < LEAN_PCS_QB_CAP
  assert log qr < RES_BATCH
  let _filled ← vm_dispatch log musel with m < LEAN_PCS_MUS => leanPcsVanishInvs (m + LEAN_PCS_LEVEL_MU_MIN) (invs)
  let (scaled, after, zero) ← leanPcsBasisRow.call pts row invs scale muG
  let (h, hFold) ← vm_dispatch log musel with m < LEAN_PCS_MUS => levelResidual (m + LEAN_PCS_LEVEL_MU_MIN) (queries, row, lamInv, qb, qr)
  let slow ← vm_dispatch log musel with m < LEAN_PCS_MUS => leanPcsResidualSlow (m + LEAN_PCS_LEVEL_MU_MIN) (arrInt LEAN_PCS_SLOW_YR m) (queries, pts, lam, zero, qb, qr)
  eqPrefixChain.call oc lam ood pts1 muG
  acc[GEN ^ 2] := acc[GEN ^ 0] + scaled * h + slow + oc[muG]
  acc[GEN ^ 3] := acc[GEN ^ 1] + scale * after * hFold

/-- The levels of the opening proof of 2^(LEAN_PCS_MIN_VARIABLES + i) words, into the shape record. Returns 0. -/
guest_fn leanPcsShape (i : Nat) (shape : Word) : Ex := do
  let levels := arrInt LEAN_PCS_LEVELS i
  shape[GEN ^ SH_MID] := GEN ^ (levels - 2)
  shape[GEN ^ SH_YR] := GEN ^ (arrInt LEAN_PCS_YR i - 1)
  shape[GEN ^ SH_REST] := GEN ^ (LEAN_PCS_MIN_VARIABLES + i - LEAN_PCS_FOLD_0)
  for l in [0:levels] do
    let il := i * LEAN_PCS_MAX_LEVELS + l
    let at_ := LEAN_PCS_HEAD + LEAN_PCS_LS * l
    shape[GEN ^ (at_ + LS_Q)] := GEN ^ arrInt LEAN_PCS_Q il
    shape[GEN ^ (at_ + LS_QB)] := GEN ^ (arrInt LEAN_PCS_Q il / RES_BATCH)
    shape[GEN ^ (at_ + LS_QR)] := GEN ^ (arrInt LEAN_PCS_Q il % RES_BATCH)
    shape[GEN ^ (at_ + LS_SQZ)] := GEN ^ (arrInt LEAN_PCS_SQZ il - 2)
    shape[GEN ^ (at_ + LS_GRIND)] := GEN ^ arrInt LEAN_PCS_GRIND il
    shape[GEN ^ (at_ + LS_PAIR)] := GEN ^ arrInt LEAN_PCS_PAIR il
    shape[GEN ^ (at_ + LS_W)] := GEN ^ (arrInt LEAN_PCS_W il - 1)
    shape[GEN ^ (at_ + LS_CAP)] := GEN ^ (arrInt LEAN_PCS_CAPD il - LEAN_PCS_CAP_MIN)
    if l + 1 ≠ levels then
      shape[GEN ^ (at_ + LS_MUSEL)] := GEN ^ (arrInt LEAN_PCS_MU il - LEAN_PCS_LEVEL_MU_MIN)
      shape[GEN ^ (at_ + LS_MU)] := GEN ^ arrInt LEAN_PCS_MU il
  return 0

set_option maxHeartbeats 4000000 in
/-- One opening proof, of the claim whose record is `crec` (CR_ROOT, CR_OOD, CR_VALUE, CR_SEED), of nsel = g^(n - LEAN_PCS_MIN_VARIABLES) variables, its point at `point` and its out-of-domain point at `oodp`. The opening proof's scalars are one hinted run, walked in protocol order. The closing check is lean_pcs's: the weight eq(point, .) + eps eq(oodp, .) at the closing point rotated left by level 0's folds, plus the glued claims' weights, times the final polynomial at the closing point, is the closing claim. Returns nothing. -/
guest_fn leanPcsOpen (nsel crec point oodp tabs : Word) : Unit := do
  let shape ← B.heapBuf (LEAN_PCS_HEAD + LEAN_PCS_LS * LEAN_PCS_MAX_LEVELS)
  let stream ← B.heapBuf LEAN_PCS_STREAM_CAP
  let pt ← B.heapBuf LEAN_PCS_MAX_VARIABLES
  let pt1 ← B.heapBuf LEAN_PCS_MAX_VARIABLES
  let chain ← B.heapBuf (LEAN_PCS_LV * (LEAN_PCS_MAX_LEVELS + 1))
  let acc ← B.heapBuf (2 * LEAN_PCS_MAX_LEVELS)
  let eqc ← B.heapBuf (4 * (LEAN_PCS_MAX_VARIABLES + 1))
  assert log nsel < LEAN_PCS_N_SIZES
  let _shaped ← vm_dispatch log nsel with i < LEAN_PCS_N_SIZES => leanPcsShape i (shape)
  hint_witness stream[0:LEAN_PCS_STREAM_CAP] "lean_pcs_stream"  -- advice, bound word by word as the transcript absorbs it
  -- The sponge's first permutation takes the seed as its first lanes, from the zero state; the first challenge batches the claim with the commitment's out-of-domain claim.
  let sp ← B.stackBuf KECCAK_STATE
  keccak_cells [crec[GEN ^ CR_SEED], crec[GEN ^ (CR_SEED + 1)], crec[GEN ^ (CR_SEED + 2)], 0] sp (final := false)
  let noRate ← B.stackBuf 8
  let (se, eps) ← squeeze sp noRate 0
  fsStore (Shifted.of chain) LV_FS 1 se
  chain[GEN ^ LV_CURSOR] := stream
  chain[GEN ^ LV_CLAIM] := crec[GEN ^ CR_VALUE] + eps * crec[GEN ^ CR_OOD]
  chain[GEN ^ LV_ROOT_LO] := crec[GEN ^ CR_ROOT] + Y_TOWER * crec[GEN ^ (CR_ROOT + 1)] + Y_SQ * crec[GEN ^ (CR_ROOT + 2)]
  chain[GEN ^ LV_ROOT_HI] := crec[GEN ^ (CR_ROOT + 3)] + Y_TOWER * crec[GEN ^ (CR_ROOT + 4)]
  let levels : Shifted := ⟨shape, LEAN_PCS_HEAD⟩
  let last ← val (shape[GEN ^ SH_MID] * GEN)
  assert log last < LEAN_PCS_MAX_LEVELS
  leanPcsLevel.call 1 LEAN_PCS_FOLD_0 chain levels pt tabs
  for xl in mul_range GEN last carrying chain, levels, pt, tabs do
    leanPcsLevel.call 0 LEAN_PCS_FOLD (chain * xl ^ LEAN_PCS_LV) (levels * xl ^ LEAN_PCS_LS) (pt * GEN * xl ^ LEAN_PCS_FOLD) tabs
  let (claim, yrAtTail) ← leanPcsFinal.call (chain * last ^ LEAN_PCS_LV) (levels * last ^ LEAN_PCS_LS) (pt * GEN * last ^ LEAN_PCS_FOLD) tabs shape[GEN ^ SH_YR]
  let _plussed ← vm_dispatch log nsel with i < LEAN_PCS_N_SIZES => plusOneRun (i + LEAN_PCS_MIN_VARIABLES) (pt1, pt)
  acc[GEN ^ 0] := 0
  acc[GEN ^ 1] := claim
  for xl in mul_range 1 last carrying chain, levels, pt, pt1, acc do
    let after ← val (GEN ^ LEAN_PCS_FOLD_0 * xl ^ LEAN_PCS_FOLD)
    leanPcsGlued.call (chain * xl ^ LEAN_PCS_LV) (levels * xl ^ LEAN_PCS_LS) (pt * after) (pt1 * after) (acc * xl ^ 2)
  let total ← val (acc * last ^ 2)
  -- The claim's two weights: coordinate j of a point meets the closing point's coordinate LEAN_PCS_FOLD_0 + j, and the last LEAN_PCS_FOLD_0 its first.
  let rest ← val shape[GEN ^ SH_REST]
  let eq1 : Shifted := ⟨eqc, LEAN_PCS_MAX_VARIABLES + 1⟩
  let eq2 : Shifted := ⟨eqc, 2 * (LEAN_PCS_MAX_VARIABLES + 1)⟩
  let eq3 : Shifted := ⟨eqc, 3 * (LEAN_PCS_MAX_VARIABLES + 1)⟩
  eqPrefixChain.call eqc 1 point (pt1 * GEN ^ LEAN_PCS_FOLD_0) rest
  eqPrefixChain.call eq1 eqc[rest] (point * rest) pt1 (GEN ^ LEAN_PCS_FOLD_0)
  eqPrefixChain.call eq2 eps oodp (pt1 * GEN ^ LEAN_PCS_FOLD_0) rest
  eqPrefixChain.call eq3 eq2[rest] (oodp * rest) pt1 (GEN ^ LEAN_PCS_FOLD_0)
  assert (total[GEN ^ 0] + eq1[GEN ^ LEAN_PCS_FOLD_0] + eq3[GEN ^ LEAN_PCS_FOLD_0]) * yrAtTail == total[GEN ^ 1]

end
end LeanVM.Guest.Program
