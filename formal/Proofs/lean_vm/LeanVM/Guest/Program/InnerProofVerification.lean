/-
  LeanVM.Guest.Program.InnerProofVerification

  The guest's section "inner-proof verification".
-/

module

public import LeanVM.Guest.Program.StackedWhirOpening

/-!
# Inner-proof verification

The phases of `verify_sub`, in the order it runs them. Each takes and returns the Fiat-Shamir state pair and the stream cursor, so the sequence is what binds them.
-/

namespace LeanVM.Guest.Program

open LeanVM.Parameters LeanVM.Core LeanVM.Dsl

@[expose] public section

/-- The trees' claims `vals` batched by powers of the combiner `lam`, tree t at lam^t: returns the sum, by Horner from the top tree. -/
inline_fn gkrCombine (vals : List V) (lam : Word) : Word := do
  let mut claim := vals[N_GKR_TREES - 1]
  for i in [1:N_GKR_TREES] do
    claim ← val (vals[N_GKR_TREES - 1 - i] + lam * claim)
  return claim

/-- Every tree's n children, tree by tree, nothing waiting before them, read from the stream at `cursor` into the frame run `evals` and observed by the sponge `sp`. Returns the sponge, the rate left waiting (its last one to four scalars) and the cursor. -/
inline_fn gkrChildren (sp : List V) (cursor : Shifted) (evals : List V) (n : Nat) : List V × List V × Shifted := do
  let mut rate ← B.stackBuf 8
  let mut sp := sp
  let mut cursor := cursor
  for i in [0:N_GKR_TREES * n] do
    if i % 4 = 0 ∧ i ≠ 0 then  -- the rate is full: permute, a fresh rate
      sp ← fsPerm sp rate 4
      rate ← B.stackBuf 8
    let (ev, next) ← fsNext rate (i % 4) cursor
    cursor := next
    evals[i] := ev
  return (sp, rate, cursor)

/-- The layer's sumcheck claim is the combined product of each tree's n children: checks claim == sum_t lam^t prod_j evals[n t + j]. -/
inline_fn gkrProductCheck (evals : List V) (lam claim : Word) (n : Nat) : Unit := do
  let mut combined : FW := 0
  for i in [0:N_GKR_TREES] do
    let tree := N_GKR_TREES - 1 - i  -- Horner in lam, so the top tree lands last
    let mut product := evals[n * tree]
    for j in [1:n] do
      product ← val (product * evals[n * tree + j])
    combined ← fold (product + lam * combined)
  assert claim == combined

/-- GKR round q from the point row `pt`: the prover sends every coefficient but c0, which the round's pulled-out eq factor leaves fixed: c0 + r (c1 + ... + c4) == claim, r being the previous point's coordinate pt[q]; the challenge goes to npt[q], npt being where pt is in the next row, two cells on. Takes the sponge `sp` and the stream cursor `cur`; returns the sponge, the cursor and the next claim. -/
inline_fn gkrRound (sp : Sponge) (cur : Shifted) (claim : Word) (pt npt : Shifted) (q : Nat) : List V × Shifted × Word := do
  let rate ← B.stackBuf 8
  let (c1, cur) ← fsNext rate 0 cur
  let (c2, cur) ← fsNext rate 1 cur
  let (c3, cur) ← fsNext rate 2 cur
  let (c4, cur) ← fsNext rate 3 cur
  let (nsp, rk) ← squeeze sp rate 4
  let c0 ← val (claim + pt[GEN ^ q] * (c1 + c2 + c3 + c4))
  npt[GEN ^ q] := rk
  let nclaim ← val (c0 + rk * (c1 + rk * (c2 + rk * (c3 + rk * c4))))
  return (nsp, cur, nclaim)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- Radix-four layer j = 4m + par (x_m = g^m = `xM`, x_j = g^j = `xJ`) sits at binary layer 2j + 2 - odd, its record's index, and runs 2j + 2 - odd rounds: 2 par rounds first, then m rounds of eight, then the last one or two. It reads row j + 1 of the point triangle and fills row j + 2, a row holding its point's coordinates from cell 0 and, at an odd length, a zero cell more; so each step's eight rounds read the cells the previous layer's wrote. The sponge, the stream cursor and the claim pass from layer to layer through the layer records (`layers`) and from step to step through the round records (`rounds`); it returns nothing. -/
guest_fn gkrLayer (par odd : Nat) (layers rounds gkrPts xM xJ startG stream : Word) : Unit := do
  let xLayer ← val (xJ * xJ * startG)
  let layer ← val (layers * xLayer ^ LAYER_SLOTS)
  let layerCap ← val layer[GEN ^ LAYER_FS]
  let layerRate ← B.stackBuf 8
  let (layerSp, layerLam) ← squeeze (Sponge.ptr layerCap) layerRate 0
  let layerCur ← val layer[GEN ^ LAYER_CURSOR]
  let layerVals ← B.stackBuf N_GKR_TREES
  for t in [0:N_GKR_TREES] do
    layerVals[t] := layer[GEN ^ (LAYER_VALS + t)]
  let roundPos ← val layer[GEN ^ LAYER_POS]
  let pointRow ← val (gkrPts * (xJ * GEN) ^ MU_CAP)
  let nextrow : Shifted := ⟨pointRow, MU_CAP⟩
  -- The steps' records: step i's keeps field k at rounds * g^(ROUND_SLOTS i + k), one product away from the layer's head.
  let head ← val (rounds * roundPos)
  let mut hsp := layerSp
  let mut hcur : Shifted := Shifted.of layerCur
  let mut hclaim ← gkrCombine layerVals layerLam
  for q in [0:2 * par] do
    (hsp, hcur, hclaim) ← gkrRound (.state hsp) hcur hclaim (Shifted.of pointRow) ⟨nextrow.base, nextrow.exp + 2⟩ q
  fsStore (Shifted.of head) ROUND_FS 1 hsp
  head[GEN ^ ROUND_CURSOR] := hcur
  head[GEN ^ ROUND_CLAIM] := hclaim
  let qrow : Shifted := ⟨pointRow, 2 * par⟩
  let nqrow : Shifted := ⟨nextrow.base, nextrow.exp + 2 * par + 2⟩
  for y in mul_range 1 xM carrying head, qrow, nqrow do
    let rd ← val (head * y ^ ROUND_SLOTS)
    let y2 ← val (y * y)
    let y4 ← val (y2 * y2)
    let y8 ← val (y4 * y4)
    let pt ← val (qrow * y8)
    let npt ← val (nqrow * y8)
    let mut sp : Sponge := .ptr (← val rd[GEN ^ ROUND_FS])
    let mut cur : Shifted := Shifted.of (← val rd[GEN ^ ROUND_CURSOR])
    let mut claim ← val rd[GEN ^ ROUND_CLAIM]
    let mut last : List V := []
    for q in [0:8] do
      let (nsp, ncur, nclaim) ← gkrRound sp cur claim (Shifted.of pt) (Shifted.of npt) q
      sp := .state nsp
      last := nsp
      cur := ncur
      claim := nclaim
    let rdNext : Shifted := ⟨rd, ROUND_SLOTS⟩
    fsStore rdNext ROUND_FS 1 last
    rdNext[GEN ^ ROUND_CURSOR] := cur
    rdNext[GEN ^ ROUND_CLAIM] := claim
  -- The last one or two rounds, their state kept in the frame.
  let rdLast ← val (head * xM ^ ROUND_SLOTS)
  let m2 ← val (xM * xM)
  let m4 ← val (m2 * m2)
  let m8 ← val (m4 * m4)
  let tpt ← val (qrow * m8)
  let ntpt ← val (nqrow * m8)
  let mut tsp : Sponge := .ptr (← val rdLast[GEN ^ ROUND_FS])
  let mut roundSp : List V := []
  let mut tcur : Shifted := Shifted.of (← val rdLast[GEN ^ ROUND_CURSOR])
  let mut tclaim ← val rdLast[GEN ^ ROUND_CLAIM]
  for q in [0:2 - odd] do
    let (nsp, ncur, nclaim) ← gkrRound tsp tcur tclaim (Shifted.of tpt) (Shifted.of ntpt) q
    tsp := .state nsp
    roundSp := nsp
    tcur := ncur
    tclaim := nclaim
  if odd = 1 then
    ntpt[GEN] := 0
  let evals ← B.stackBuf (4 * N_GKR_TREES)  -- the four children of each tree, in tree order
  let (childSp, rate, tailCur) ← gkrChildren roundSp tcur evals 4
  gkrProductCheck evals layerLam tclaim 4
  let (tailSp, c0) ← squeeze childSp rate ((4 * N_GKR_TREES + 3) % 4 + 1)
  let noRate ← B.stackBuf 8
  let (tailSp, c1) ← squeeze tailSp noRate 0
  nextrow[GEN ^ 0] := c0
  nextrow[GEN ^ 1] := c1
  let nxt : Shifted := ⟨layer, 2 * LAYER_SLOTS⟩
  fsStore nxt LAYER_FS 1 tailSp
  nxt[GEN ^ LAYER_CURSOR] := tailCur
  for t in [0:N_GKR_TREES] do
    let lo ← val (evals[4 * t] + c0 * (evals[4 * t] + evals[4 * t + 1]))
    let hi ← val (evals[4 * t + 2] + c0 * (evals[4 * t + 2] + evals[4 * t + 3]))
    nxt[GEN ^ (LAYER_VALS + t)] := lo + c1 * (lo + hi)
  nxt[GEN ^ LAYER_POS] := roundPos * (xM * GEN) ^ ROUND_SLOTS

/-- The r < 4 radix-four layers left after `gkr_layers`'s steps, layer p of them at x_j = m4 g^p (`m4` = x_m^4, x_m = `nFour`). Returns 0, the target of the dispatch on r. -/
guest_fn gkrLastLayers (r odd : Nat) (layers rounds gkrPts nFour m4 startG stream : Word) : Ex := do
  for p in [0:r] do
    gkrLayer.call p odd layers rounds gkrPts nFour (m4 * GEN ^ p) startG stream
  return 0

/-- Radix-four layers 4m .. 4m + 3 a loop step, then the r = rem_g's log left (`gkr_last_layers`). Returns 0, the target of the dispatch on the depth's parity. -/
guest_fn gkrLayers (odd : Nat) (layers rounds gkrPts nFour remG startG stream : Word) : Ex := do
  for xM in mul_range 1 nFour carrying layers, rounds, gkrPts, startG, stream do
    let x4 ← val (xM ^ 4)
    gkrLayer.call 0 odd layers rounds gkrPts xM x4 startG stream
    gkrLayer.call 1 odd layers rounds gkrPts xM (x4 * GEN) startG stream
    gkrLayer.call 2 odd layers rounds gkrPts xM (x4 * GEN ^ 2) startG stream
    gkrLayer.call 3 odd layers rounds gkrPts xM (x4 * GEN ^ 3) startG stream
  let m4 ← val (nFour ^ 4)
  -- A match needs a target: the zero every arm returns.
  vm_dispatch log remG into [_] with r < 4 =>
    gkrLastLayers r odd (layers, rounds, gkrPts, nFour, m4, startG, stream)
  return 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- ONE GKR grand product over the N_GKR_TREES trees (push, pull, then count), batched by powers of a combiner. Push and pull have equal depth (matched blocks) and the count tree is padded with identity leaves up to it (product unchanged), so a single sumcheck serves them all. Radix four contracts two binary levels per layer, each batched by a fresh combiner. All the trees reduce to the one shared point `zeta`, which this fills, returning their leaf values with the walked sponge and stream cursor. The root-most layer, which has no rounds and finds the roots waiting in the sponge, runs on its own: a binary layer for an odd depth, else a radix-four one. It is never the last, the depth being at least BUS_MIN_MU (`verify_sub`).

Takes the sponge `sp`, the stream cursor and g^depth (`gBusMu`); returns the sponge, the cursor and a heap buffer of the trees' leaf values. -/
guest_fn verifyBusGkr (sp : Word) (cursor : Shifted) (gBusMu zeta stream : Word) : Ex × Word × Word := do
  let layers ← B.heapBufDyn (← val ((gBusMu * GEN ^ 2) ^ LAYER_SLOTS))
  -- The round records and point rows a depth reaches, past L <= depth // 2 radix-four layers: layer j's j // 4 + 1 records after one unused, and rows 0 to L + 1 of MU_CAP cells.
  let gkrSizes ← B.heapBuf (2 * COUNT_BITS)
  for depth in [0:COUNT_BITS] do
    gkrSizes[GEN ^ depth] := GEN ^ (ROUND_SLOTS * (1 + depth / 2 + 2 * (depth / 8) * (depth / 8) + (depth / 2 % 4) * (depth / 8) - 2 * (depth / 8)))
    gkrSizes[GEN ^ (COUNT_BITS + depth)] := GEN ^ ((depth / 2 + 2) * MU_CAP)
  assert log gBusMu < COUNT_BITS
  let rounds ← B.heapBufDyn (← val gkrSizes[gBusMu])
  let gkrPts ← B.heapBufDyn (← val gkrSizes[gBusMu * GEN ^ COUNT_BITS])
  let rate ← B.stackBuf 8
  -- Push and pull's one root, then the count's.
  let vals ← B.stackBuf N_GKR_TREES
  let (root, cursor) ← fsNext rate 0 cursor
  vals[PUSH_SIDE] := root
  vals[PULL_SIDE] := root
  let (rootCount, cursor) ← fsNext rate 1 cursor
  vals[COUNT_SIDE] := rootCount
  assert rootCount != 0  -- count-tree root nonzero: no read count self-cancels
  let (sp, lam) ← squeeze (Sponge.ptr sp) rate 2
  let claim ← gkrCombine vals lam
  -- Past the root-most layer, L = (depth - 1) // 2 radix-four layers: g^(L // 4) and g^(L % 4); and g exactly when the depth is odd.
  let depthOdd ← B.heapBuf COUNT_BITS
  depthOdd[GEN ^ 0] := GEN ^ 0
  let fourBounds ← B.heapBuf COUNT_BITS
  let fourRem ← B.heapBuf COUNT_BITS
  fourBounds[GEN ^ 0] := GEN ^ 0
  fourRem[GEN ^ 0] := GEN ^ 0
  for depth in [1:COUNT_BITS] do
    depthOdd[GEN ^ depth] := GEN ^ (depth % 2)
    fourBounds[GEN ^ depth] := GEN ^ ((depth - 1) / 8)
    fourRem[GEN ^ depth] := GEN ^ ((depth - 1) / 2 % 4)
  let oddG ← val depthOdd[gBusMu]
  let nextrow : Shifted := ⟨gkrPts, MU_CAP⟩
  -- The root-most layer's record: binary layer 1 for an odd depth, else 2.
  let startG ← val (GEN ^ 2 / oddG)
  let nxt ← val (layers * startG ^ LAYER_SLOTS)
  vm_if oddG != 1 then
    -- The binary root layer: two children a tree, y one coordinate.
    let evals ← B.stackBuf (2 * N_GKR_TREES)
    let (sp, rate, cursor) ← gkrChildren sp cursor evals 2
    gkrProductCheck evals lam claim 2
    let (sp, c0) ← squeeze sp rate ((2 * N_GKR_TREES + 3) % 4 + 1)
    nextrow[GEN ^ 0] := c0
    nextrow[GEN ^ 1] := 0
    fsStore (Shifted.of nxt) LAYER_FS 1 sp
    nxt[GEN ^ LAYER_CURSOR] := cursor
    for t in [0:N_GKR_TREES] do
      nxt[GEN ^ (LAYER_VALS + t)] := evals[2 * t] + c0 * (evals[2 * t] + evals[2 * t + 1])
    nxt[GEN ^ LAYER_POS] := GEN ^ ROUND_SLOTS
  else
    -- The radix-four root layer: four children a tree, y two coordinates.
    let evals ← B.stackBuf (4 * N_GKR_TREES)
    let (sp, rate, cursor) ← gkrChildren sp cursor evals 4
    gkrProductCheck evals lam claim 4
    let (sp, c0) ← squeeze sp rate ((4 * N_GKR_TREES + 3) % 4 + 1)
    let noRate ← B.stackBuf 8
    let (sp, c1) ← squeeze sp noRate 0
    nextrow[GEN ^ 0] := c0
    nextrow[GEN ^ 1] := c1
    fsStore (Shifted.of nxt) LAYER_FS 1 sp
    nxt[GEN ^ LAYER_CURSOR] := cursor
    for t in [0:N_GKR_TREES] do
      let lo ← val (evals[4 * t] + c0 * (evals[4 * t] + evals[4 * t + 1]))
      let hi ← val (evals[4 * t + 2] + c0 * (evals[4 * t + 2] + evals[4 * t + 3]))
      nxt[GEN ^ (LAYER_VALS + t)] := lo + c1 * (lo + hi)
    nxt[GEN ^ LAYER_POS] := GEN ^ ROUND_SLOTS
  -- The radix-four layers past the root-most, four a step (gkr_layers).
  let nFour ← val fourBounds[gBusMu]
  let remG ← val fourRem[gBusMu]
  let nPairs ← val (nFour ^ 4 * remG)
  -- A match needs a target: the zero every arm returns.
  vm_dispatch log oddG into [_] with odd < 2 =>
    gkrLayers odd (layers, rounds, gkrPts, nFour, remG, startG, stream)
  let last ← val (layers * (nPairs * nPairs * startG) ^ LAYER_SLOTS)  -- binary layer g_bus_mu
  let cursor ← val last[GEN ^ LAYER_CURSOR]
  let finalPointRow ← val (gkrPts * (nPairs * GEN) ^ MU_CAP)
  for xt in mul_range 1 gBusMu carrying zeta, finalPointRow do
    let coord ← val finalPointRow[xt]  -- the ONE shared point
    zeta[xt] := coord
  let leaves ← B.heapBuf N_GKR_TREES
  for t in [0:N_GKR_TREES] do
    leaves[GEN ^ t] := last[GEN ^ (LAYER_VALS + t)]
  return (last[GEN ^ LAYER_FS], cursor, leaves)

/-- The Index coordinate's MLE over the block's n = κ low coords at `zeta`: returns prod_t (1 + zeta_t * (1 + g^(2^t))). -/
guest_fn indexMle (n : Nat) (zeta : Word) : Ex := do
  let mut v : FW := 1
  for t in [0:n] do
    v ← fold (v * (1 + zeta[GEN ^ t] * arrWord INDEX_MLE_FACTORS t))
  return v

/-- The eq tables over coordinates z[0..t] for t < width, level t at 2^(t+1) - 2, coordinate t being index bit t; z1 = 1 + z. Writes them to the heap from `out`, padded with zeros to 8·width words. -/
inline_fn selEqNibble (out z z1 : Word) (width : Nat) : Unit := do
  let levels ← B.stackBuf SEL_EQ_STRIDE
  levels[0] := z1[GEN ^ 0]
  levels[1] := z[GEN ^ 0]
  for t in [1:width] do
    let r ← val z[GEN ^ t]
    let r1 ← val z1[GEN ^ t]
    for i in [0:2 ^ t] do
      levels[2 ^ (t + 1) - 2 + i] := levels[2 ^ t - 2 + i] * r1
      levels[2 ^ (t + 1) - 2 + 2 ^ t + i] := levels[2 ^ t - 2 + i] * r
  for i in [0:2 ^ (width + 1) - 2] do
    out[GEN ^ i] := levels[i]
  -- padded to 8·width cells, so the tables of n coordinates fill [0, 8n)
  for i in [2 ^ (width + 1) - 2:8 * width] do
    out[GEN ^ i] := 0

/-- out[u] = prod_t gs[t]^(bit t of u) for u < 2^width, written to the heap from `out` and padded with zeros to 4·width words. -/
inline_fn selGNibble (out gs : Word) (width : Nat) : Unit := do
  let vals ← B.stackBuf 16
  vals[0] := 1
  vals[1] := gs[GEN ^ 0]
  for t in [1:width] do
    let gT ← val gs[GEN ^ t]
    for i in [0:2 ^ t] do
      vals[2 ^ t + i] := vals[i] * gT
  for i in [0:2 ^ width] do
    out[GEN ^ i] := vals[i]
  -- padded to 4·width cells, so the tables of n coordinates fill [0, 4n)
  for i in [2 ^ width:4 * width] do
    out[GEN ^ i] := 0

/-- The tables of a selector run's last nibble, `width` < 4 coordinates wide (none at width 0): the eq tables into `eqOut` (`sel_eq_nibble`) and the g-powers into `gOut` (`sel_g_nibble`). Returns 0, the target of the dispatch on the width. -/
guest_fn selPartialNibble (width : Nat) (eqOut gOut z z1 gs : Word) : Ex := do
  if width ≠ 0 then
    selEqNibble eqOut z z1 width
    selGNibble gOut gs width
  return 0

/-- Per nibble j of a selector run of length n = 4q + r (coordinates 4j..4j+3 past κ, the last nibble r wide), the eq tables over its low 1..4 coordinates and the g-powers of its indices' offset shares. The split of n is advice, each bit pinned and the whole tied back to len_g. Takes the tables' heap buffers `eqTab` and `gTab`, the run's coordinates `zetaHi`, `zeta1Hi` = 1 + zetaHi and weights `gsqHi`, and len_g = g^n; returns nothing. -/
guest_fn sharedSelectorTables (eqTab gTab zetaHi zeta1Hi gsqHi lenG : Word) : Unit := do
  -- Advice: the six bits of n, low first; each pinned boolean (b = b^2, write-once), then rebuilt into len_g below.
  let nb ← B.stackBuf 6
  hint_bits_exp nb[0:6] lenG 6
  for k in [0:6] do
    let b := nb[k]
    nb[k] := b * b
  let rG ← val ((1 + nb[0] * (1 + GEN)) * (1 + nb[1] * (1 + GEN ^ 2)))
  let mut qG : FW := 1
  for k in [2:6] do
    qG ← fold (qG * (1 + nb[k] * (1 + GEN ^ (2 ^ (k - 2)))))
  let q4 ← val (qG ^ 4)
  assert q4 * rG == lenG
  -- The q whole nibbles, one a step.
  for xq in mul_range 1 qG carrying eqTab, zetaHi, zeta1Hi, gTab, gsqHi do
    let x4 ← val (xq ^ 4)
    let x16 ← val (x4 ^ 4)
    selEqNibble (← val (eqTab * x16 * x16)) (← val (zetaHi * x4)) (← val (zeta1Hi * x4)) 4
    selGNibble (← val (gTab * x16)) (← val (gsqHi * x4)) 4
  -- The last r-wide nibble. A match needs a target: the zero every arm returns.
  let q16 ← val (q4 ^ 4)
  vm_dispatch log rG into [_] with width < 4 =>
    selPartialNibble width (eqTab * q16 * q16, gTab * q16, zetaHi * q4, zeta1Hi * q4, gsqHi * q4)

/-- d = g^u with u < 2^width, width 1 to 4: three cycles, no XOR. -/
inline_fn assertDigit (d : Word) (width : Nat) : Unit := do
  assert log d < 2 ^ width

/-- block_selector off the shared tables: per nibble, a hinted g-power digit g^u, range-checked below the nibble's table size, reads its eq factor and its share of g^offset. The caller pins the shares' product to the certified offset, which makes every digit the offset's own (a base-16 representation is unique). Takes the hinted digits' heap buffer and the run's tables `eqTab`, `gTab`; returns the eq and the rebuilt g^offset. -/
guest_fn blockSelectorTab (n : Nat) (digits eqTab gTab : Word) : Ex × Ex := do
  let mut eq : FW := 1
  let mut rebuilt : FW := 1
  for j in [0:(n + 3) / 4] do
    let width := if j = n / 4 then n - 4 * j else 4  -- the last nibble is n % 4 wide
    let d ← val digits[GEN ^ j]
    assertDigit d width
    eq ← fold (eq * eqTab[GEN ^ (SEL_TAB_EQ_STRIDE * j + 2 ^ width - 2) * d])
    rebuilt ← fold (rebuilt * gTab[GEN ^ (16 * j) * d])
  return (eq, rebuilt)

/-- A bus block's eq over its n = mu - κ selector bits, the offset's bits above κ, each boolean-pinned, and g^offset rebuilt from those bits alone (weights g^(2^(κ+k)) = idxc_hi[k] + 1), which the caller pins to the certified offset. Takes the hinted bits' heap buffer `selBits` and the coordinates and weights above κ; returns the eq and the rebuilt g^offset. -/
guest_fn blockSelector (n : Nat) (selBits zeta1Hi idxcHi : Word) : Ex × Ex := do
  let mut eq : FW := 1
  let mut rebuilt : FW := 1
  for k in [0:n] do
    let sbit ← val selBits[GEN ^ k]
    selBits[GEN ^ k] := sbit * sbit  -- booleanity as a write-once pin
    eq ← fold (eq * (sbit + zeta1Hi[GEN ^ k]))  -- eq over GF(2) is 1 + b + z
    rebuilt ← fold (rebuilt * (1 + sbit * idxcHi[GEN ^ k]))
  return (eq, rebuilt)

/-- pad_n(zeta[..tau]) for n = rows <= 2^tau (doc lem:suffix). The advice is the bits of n + (2^tau - 1): the complements of n's low bits, as the step reads them, then n's bit tau, set only alone. Returns the padding weight and `lead`, `rest`, which the caller checks to certify tau. -/
guest_fn paddingWeight (tau : Nat) (rows zeta : Word) : Ex × Ex × Ex := do
  let word ← val (rows + lit (2 ^ tau - 1))
  let bits ← B.stackBuf N_COLUMN_LOGS
  hint_bits bits[0:tau + 1] word 0 (tau + 1)
  let mut pad : FW := 1
  for k in [0:tau] do
    let c := bits[k]
    bits[k] := c * c
    let z ← val zeta[GEN ^ k]
    pad ← fold (c * z + (c + z) * pad)
  let top := bits[tau]
  bits[tau] := top * top
  -- tau is the least height holding n iff lead == 1 and rest != 0: n's highest bit is tau - 1 with more below it, or n = 2^tau.
  let (low, lead, rest) ← if tau = 0 then pure ((0, 1, 1) : FW × FW × FW) else do
    -- The bits below bit tau - 1, by Horner from their high end: one constant, 2.
    let mut below : FW := 0
    for k in [1:tau] do
      below ← fold (below * 2 + bits[tau - 1 - k])
    let low ← fold (below + bits[tau - 1] * 2 ^ (tau - 1))
    let lead ← fold (top + 1 + bits[tau - 1])
    let rest ← fold (top + below + lit (2 ^ (tau - 1) - 1))
    pure (low, lead, rest)
  assert low + top * 2 ^ tau == word
  assert top * (low + lit (2 ^ tau - 1)) == 0
  return ((1 + top) * pad, lead, rest)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- Settle the bus against the six tables, in four steps: certify each side's leaf-cube tiling, decompose the sides' GKR leaf values over it, run the ONE table sumcheck they all reduce to, and bind the public input. Pooled claims land in claim_pool, the reduced point in `chi` and the bytecode sumcheck's in `bc_point`; the batch's round count g^n, the bytecode value there (the deferred claim) and the PI point come back.

Takes the sponge `sp0` and the stream cursor, the public input `pi0`, `pi1`, the bus GKR's point `zeta` and g^depth (`gBusMu`), the tables' dimensions and heights, the exponent tables (`gSquares`), the fingerprint weights `fpW` and `beta`, the Index MLE's factors `idxcTab` and the GKR's leaf values; returns the sponge, the cursor, g^n, the bytecode value, the PI point and where the column evaluations are in the stream.

Bus-leaf packing offsets, for the selector certification. Each side's blocks tile its leaf cube, block b at offset_b, and offsets accumulate as g^offset = Π_{earlier} g^(2^κ). The hinted order is certified to be the native one, as certify_placement does for the columns: descending κ, then ascending block index, the guest's per-side block order being the native verifier's (framework blocks, then each table's in table order). The decompose below pins each block's selector bits against this offset, forcing κ-alignment. Pull's blocks mirror push's and share zeta, so only push and count need offsets (pull's slots go unread).
-/
guest_fn verifyTables (sp0 : Word) (cursor : Shifted) (pi0 pi1 zeta gBusMu dimsG tableRows gSquares fpW beta claimPool chi idxcTab gkrLeaves bcPoint stream : Word) : Ex × Ex × Word × Word × Word × Ex := do
  let mut cursor := cursor
  let mut sp : Sponge := .ptr sp0
  let mut rate ← B.stackBuf 8
  let kb ← B.stackBuf 8  -- kappa_base, in the frame
  kb[0] := 1
  for t_k in [0:N_TABLES + 1] do
    kb[1 + t_k] := dimsG[GEN ^ t_k]
  -- A block group, a run of a side's blocks sharing one kappa source, is consecutive in its side's order, so a hinted order of the groups, certified strictly descending in its rank key (descending κ, then ascending first index: a side's blocks share one base, so the native ascending index), places every block.
  let groupSideTab : Shifted := ⟨gSquares, SIDE_TAB_AT⟩  -- group -> its side (exponent_tables)
  let rankKeys : Shifted := ⟨gSquares, RANK_KEYS_AT⟩
  let groupKey ← B.heapBuf N_BLOCK_GROUPS
  let groupSize ← B.heapBuf N_BLOCK_GROUPS
  let groupBase ← B.heapBuf N_BLOCK_GROUPS
  let groupOrder ← B.heapBuf N_BLOCK_GROUPS
  hint_witness groupOrder[0:N_BLOCK_GROUPS] "block_group_order"
  let blockOff ← B.stackBuf N_BLOCKS  -- g^offset per push and count block
  for cert in [0:2] do
    let s := COUNT_SIDE * cert  -- PUSH_SIDE (0), then COUNT_SIDE (2)
    let first := arrInt SIDE_GROUP_START s
    let stop := arrInt SIDE_GROUP_START (s + 1)
    for gi_k in [first:stop] do
      let b0 := arrInt BLOCK_GROUP_START gi_k
      let kappaG ← val (Ex.v kb[arrInt BLOCK_KAPPA_SRC b0] * GEN ^ (arrInt BLOCK_KAPPA_ADJ b0))
      groupKey[GEN ^ gi_k] := rankKeys[kappaG] * INV_GEN ^ b0
      groupSize[GEN ^ gi_k] := gSquares[kappaG] ^ (arrInt BLOCK_GROUP_START (gi_k + 1) - b0)
    let mut gOff : FW := 1
    let mut prevKey : Option Word := none
    for r in [first:stop] do
      let gi ← val groupOrder[GEN ^ r]
      assert log gi < N_BLOCK_GROUPS  -- a valid group...
      let side ← val (lit s)  -- ...of THIS side
      groupSideTab[gi] := side
      let key ← val groupKey[gi]
      if let some prev := prevKey then
        assert log (prev / key * INV_GEN) < RANK_KEY_BOUND
      -- write-once: a repeat collides (g_off has grown since), so the side's ranks name as many distinct groups of the side as it has, omitting none
      let base ← val gOff
      groupBase[gi] := base
      gOff ← fold (gOff * groupSize[gi])
      prevKey := some key
    for gi_k in [first:stop] do
      let b0 := arrInt BLOCK_GROUP_START gi_k
      let step ← val gSquares[GEN ^ (arrInt BLOCK_KAPPA_ADJ b0) * kb[arrInt BLOCK_KAPPA_SRC b0]]
      blockOff[b0] := groupBase[GEN ^ gi_k]
      for b_k in [b0 + 1:arrInt BLOCK_GROUP_START (gi_k + 1)] do
        blockOff[b_k] := blockOff[b_k - 1] * step
  -- ---- the leaf decomposition (claims pooled; bytecode Public DEFERRED) ---- Reconstruct Ṽ₀(ζ) per side and assert it equals the GKR leaf value. The committed-coordinate values ride the stream (observed, pooled); Index coordinates use the factored index MLE; and the program's whole share of a bytecode leaf, its slots being aligned with the tuple, is ONE sum over the slots of the stacked polynomial at ζ_lo, which rides the stream after the framework values and a sumcheck reduces to one evaluation, the deferred claim (doc sec:e2e-bc).
  --
  -- Pull's blocks mirror push's (same kappas, same offsets, generator-asserted pairing) and share zeta, so each pull block REUSES its push twin's eq_hi and Index-MLE value instead of recomputing them; its column values are mostly deduped pool reads (COORD_FRESH). The identity check against pull's own GKR claim still binds everything. Each table's padding rows: their weight on a claim at zeta[..tau], dispatched on its hinted log height tau, which this certifies: the least holding its rows, or its floor. A table is at most the stack, so tau has an arm.
  -- Table t's selector run and its shared tables (below), sized before this function's first call.
  let sharedLen ← B.stackBuf N_TABLES
  let sharedEq ← B.stackBuf N_TABLES
  let sharedG ← B.stackBuf N_TABLES
  for t_k in [0:N_TABLES] do
    sharedLen[t_k] := gBusMu / kb[2 + t_k]
    assert log sharedLen[t_k] < SIZE_BITS
    let len1 ← val (Ex.v sharedLen[t_k] * GEN)  -- a frame cell times g: a product, not a shifted pointer
    let eqT ← B.heapBufDyn (← val (len1 ^ 8))
    sharedEq[t_k] := eqT
    let gT ← B.heapBufDyn (← val (len1 ^ 4))
    sharedG[t_k] := gT
  let padWeight ← B.stackBuf N_TABLES
  for t_k in [0:N_TABLES] do
    let tauG := kb[2 + t_k]
    assert log tauG < N_COLUMN_LOGS
    let rows ← val tableRows[GEN ^ t_k]
    -- Every arm writes table t's padding weight into padWeight[t] and returns lead and rest.
    vm_dispatch log tauG into pw = [padWeight[t_k], _, _] with tau < N_COLUMN_LOGS =>
      paddingWeight tau (rows, zeta)
    let lead := pw[1]
    let rest := pw[2]
    let floorLog := arrInt FLOORS t_k
    if floorLog = 0 then
      assert lead == 1
      assert rest != 0
    else
      assert log (tauG / GEN ^ floorLog) < N_COLUMN_LOGS
      vm_if tauG != GEN ^ floorLog then  -- above its floor, tau is the least height holding the rows
        assert lead == 1
        assert rest != 0
  let zeta1 ← B.heapBufDyn gBusMu  -- 1 + zeta, so an eq factor 1 + b + z is one XOR
  -- A match needs a target: the zero every arm returns.
  vm_dispatch log gBusMu into [_] with n < SIZE_BITS => plusOneRun n (zeta1, zeta)
  -- A block sized by table t's tau (kappa source 2 + t, unadjusted) has block_kappa = kappa_base[2 + t] = dims_g[t + 1] (verify_sub), so all of one table's blocks walk the same selector run and read the same tables. A run of n = 4q + r coordinates fills 32q eq cells and 16q g cells, then at most 2^(r+1) - 2 and 2^r: 8(n + 1) and 4(n + 1) bound them.
  for t_k in [0:N_TABLES] do
    let tauG := kb[2 + t_k]
    sharedSelectorTables.call sharedEq[t_k] sharedG[t_k] (zeta * tauG) (zeta1 * tauG) (gSquares * tauG) sharedLen[t_k]
  let blockEqHi ← B.stackBuf N_BLOCKS  -- every block's eq_hi, reused below
  let blockIndexMle ← B.heapBuf N_BLOCKS  -- per push block with an Index coord
  -- A framework coordinate's value at zeta, and a table coordinate's at the table sumcheck's point (a pull one's less its push twin's), by coordinate index.
  let coordVals ← B.stackBuf N_COORDS
  let selectorSums ← B.stackBuf N_GKR_SIDES  -- per side, its blocks' eq_hi summed
  let publicEqs ← B.stackBuf N_GKR_SIDES  -- per side, the eq_hi of its blocks with public slots
  for s_k in [0:N_GKR_SIDES] do
    let mut selectorSum : FW := 0
    let mut publicEq : FW := 0
    for b_k in [arrInt SIDE_BLOCK_START s_k:arrInt SIDE_BLOCK_START (s_k + 1)] do
      let src := arrInt BLOCK_KAPPA_SRC b_k
      let adj := arrInt BLOCK_KAPPA_ADJ b_k
      let kappaG ← val (Ex.v kb[src] * GEN ^ adj)
      -- Every certified log is under SIZE_BITS (log_mem below COUNT_BITS, a tau below N_COLUMN_LOGS), so only an adjusted one needs bounding.
      if src ≠ 0 ∧ adj ≠ 0 then
        assert log kappaG < SIZE_BITS
      let eqHi ← if s_k = PULL_SIDE then
          pure blockEqHi[b_k - arrInt SIDE_BLOCK_START PULL_SIDE]
        else
          -- eq_hi over the ζ coords above κ against the selector bits, whose run is mu_s − κ = g^mu_s / g^κ long. Selector bits = offset >> κ:
          -- advice-decompose the offset and read it shifted by κ. Rebuilding g^offset from those high bits alone (weights g^(2^(κ+k))) and asserting it equals block_off_g pins the bits AND the κ-alignment in one shot; the low κ bit cells are written but never read.
          let (eqHi, goff) ← if src / 2 ≠ 0 ∧ adj = 0 then
              -- A table's block (unadjusted kappa source 2 + t): the shared tables, read by hinted base-16 digits.
              let t := src - 2
              let digits ← B.heapBuf SEL_TAB_NIBBLES
              B.hintDigitsExp digits[0:SEL_TAB_NIBBLES] blockOff[b_k] SIZE_BITS SEL_TAB_NIBBLES 4 0 (startCell := some kb[2 + t])
              let lenG := sharedLen[t]
              vm_dispatch log lenG with n < SIZE_BITS => blockSelectorTab n (digits, sharedEq[t], sharedG[t])
            else
              let selLenG ← val (gBusMu / kappaG)  -- g^(mu - κ)
              assert log selLenG < SIZE_BITS
              let offsetBits ← B.heapBufDyn (← val (GEN ^ SIZE_BITS))
              hint_bits_exp offsetBits[0:SIZE_BITS] blockOff[b_k] SIZE_BITS
              let selBits ← val (offsetBits * kappaG)
              let zeta1Hi ← val (zeta1 * kappaG)
              let idxcHi ← val (idxcTab * kappaG)
              vm_dispatch log selLenG with n < SIZE_BITS => blockSelector n (selBits, zeta1Hi, idxcHi)
          assert goff == blockOff[b_k]  -- bits == offset >> κ, κ-aligned
          pure eqHi
      selectorSum ← fold (selectorSum + eqHi)
      blockEqHi[b_k] := eqHi
      -- A TABLE's block streams no value here: the table sumcheck settles its fingerprint from that table's column evaluations. Only the framework blocks (boundary, memory, bytecode) still decompose.
      if arrInt BLOCK_TABLE b_k = NO_TABLE then
        let mut blockHasPublic := false
        for i in [0:arrInt BLOCK_COORD_COUNT b_k] do
          let ci := arrInt BLOCK_COORD_OFF b_k + i  -- a compile-time index, so `ci` costs nothing
          let kind := arrInt COORD_TYPE ci
          if kind = COORD_KIND_CONST then
            coordVals[ci] := arrWord COORD_CONST ci
          if kind = COORD_KIND_COL ∨ kind = COORD_KIND_SCALED then
            -- A fresh value rides the stream, observed, and is pooled; any other is read back from the pool.
            let slot := arrInt COORD_CLAIM_SLOT ci
            let raw ← if arrInt COORD_FRESH ci = 1 then
                let pos := arrInt COORD_FRESH_POS ci
                if pos % 4 = 0 ∧ pos ≠ 0 then  -- the rate is full: permute, a fresh rate
                  sp := .state (← fsPerm sp rate 4)
                  rate ← B.stackBuf 8
                let (raw, next) ← fsNext rate (pos % 4) cursor
                cursor := next
                claimPool[GEN ^ slot] := raw
                pure raw
              else
                val claimPool[GEN ^ slot]
            if kind = COORD_KIND_COL then
              coordVals[ci] := raw
            else
              coordVals[ci] := arrWord COORD_CONST ci * raw
          if kind = COORD_KIND_INDEX then
            if s_k = PULL_SIDE then
              coordVals[ci] := blockIndexMle[GEN ^ (b_k - arrInt SIDE_BLOCK_START PULL_SIDE)]
            else
              let mle ← vm_dispatch log kappaG with n < SIZE_BITS => indexMle n (zeta)
              coordVals[ci] := mle
              if s_k = PUSH_SIDE then
                blockIndexMle[GEN ^ b_k] := mle
          if kind = COORD_KIND_PUBLIC then
            -- The public slots carry no value of their own here: their weighted sum IS bc_share, added once per block below (push and pull share zeta, so both get the same one).
            coordVals[ci] := 0
            blockHasPublic := true
        if blockHasPublic then
          publicEq ← fold (publicEq + eqHi)
    selectorSums[s_k] := selectorSum
    publicEqs[s_k] := publicEq
  -- ---- the bytecode's share (verifier::bus) ---- S = sum_x fp_w[x] P(ζ_lo, x) over the stacked bytecode P's slots x, after the framework values, then a sumcheck over x, low bit first, of degree two: each round sends c0 and c2, and the first round's two join S in the rate.
  let bcMsg ← B.stackBuf 3  -- S, then the first round's c0 and c2
  for j in [0:3] do
    if (N_FRESH + j) % 4 = 0 then  -- the rate is full: permute, a fresh rate
      sp := .state (← fsPerm sp rate 4)
      rate ← B.stackBuf 8
    let (bcWord, next) ← fsNext rate ((N_FRESH + j) % 4) cursor
    cursor := next
    bcMsg[j] := bcWord
  let bcShare := bcMsg[0]
  let (bcSp, bcR) ← squeeze sp rate ((N_FRESH + 2) % 4 + 1)
  bcPoint[GEN ^ 0] := bcR
  let mut bcClaim ← val (bcMsg[1] + bcR * (bcShare + (1 + bcR) * bcMsg[2]))
  let mut bfs0 ← (Sponge.state bcSp).ptrVal
  for x in [1:N_TUPLE_BITS] do
    let (f0, next, nextClaim, r) ← plainRound.call bfs0 cursor bcClaim
    bfs0 := f0
    cursor := Shifted.of next
    bcClaim := nextClaim
    bcPoint[GEN ^ x] := r  -- the round's challenge
  -- It ends on fp_w's multilinear at bc_point times P(ζ_lo, bc_point), the value read next, which the deferred claim pins. fp_w folds a round at a time: round j's 2^(3 - j) values from offset N_TUPLE_SLOTS - 2^(4 - j).
  sp := .ptr bfs0
  rate ← B.stackBuf 8
  let (bcValue, next) ← fsNext rate 0 cursor
  cursor := next
  let wFold ← B.stackBuf 15
  let r0 ← val bcPoint[GEN ^ 0]
  for i in [0:N_TUPLE_SLOTS / 2] do
    let wLo ← val fpW[GEN ^ (2 * i)]
    wFold[i] := wLo + r0 * (wLo + fpW[GEN ^ (2 * i + 1)])
  for j in [1:N_TUPLE_BITS] do
    let rj ← val bcPoint[GEN ^ j]
    for i in [0:2 ^ (N_TUPLE_BITS - 1 - j)] do
      let wLo := wFold[N_TUPLE_SLOTS - 2 ^ (N_TUPLE_BITS + 1 - j) + 2 * i]
      let wHi := wFold[N_TUPLE_SLOTS - 2 ^ (N_TUPLE_BITS + 1 - j) + 2 * i + 1]
      wFold[N_TUPLE_SLOTS - 2 ^ (N_TUPLE_BITS - j) + i] := wLo + rj * (wLo + wHi)
  assert bcClaim == wFold[N_TUPLE_SLOTS - 2] * bcValue
  -- ---- the sides' framework decomposition ---- Per side, what its tables' blocks owe: its GKR leaf value less the framework blocks' fingerprints and the padding mass. DERIVED, not read: a transmitted total would be a free value in its own check. The table sumcheck's target pins it below. Pull's padding is push's (same blocks, same padding tuples), and the count side weighs its counts alone, at beta = 0.
  let busTableTotal ← B.stackBuf N_GKR_SIDES
  let beta1 ← val (beta + 1)
  let mut pushPadding : Word := default  -- push's padding mass, which pull reuses
  for s_k in [0:N_GKR_SIDES] do
    let mut acc : FW := 0
    for b_k in [arrInt SIDE_BLOCK_START s_k:arrInt SIDE_BLOCK_START (s_k + 1)] do
      if arrInt BLOCK_TABLE b_k = NO_TABLE then
        let mut innerSum : FW := 0
        for i in [0:arrInt BLOCK_COORD_COUNT b_k] do
          let ci := arrInt BLOCK_COORD_OFF b_k + i
          if arrInt COORD_TYPE ci ≠ COORD_KIND_PUBLIC then
            if s_k = COUNT_SIDE then
              innerSum ← fold (innerSum + coordVals[ci])
            else
              innerSum ← fold (innerSum + fpW[GEN ^ i] * coordVals[ci])
        if s_k = COUNT_SIDE then
          acc ← fold (acc + Ex.v blockEqHi[b_k] * innerSum)
        else
          acc ← fold (acc + blockEqHi[b_k] * (beta + innerSum))
    if s_k ≠ COUNT_SIDE then
      acc ← fold (acc + Ex.v publicEqs[s_k] * bcShare)
    -- The table sumcheck sums a table block's form phi over every row, padding rows included, whose leaves are 1 instead: the difference, (1 - phi(p_j)) times the table's pad_weight, is public and joins the padding mass.
    if s_k = PULL_SIDE then
      acc ← fold (acc + pushPadding)
    else
      let mut paddingSum : FW := 0
      for t_k in [0:N_TABLES] do
        let mut tableSum : FW := 0
        for b_k in [arrInt SIDE_BLOCK_START s_k:arrInt SIDE_BLOCK_START (s_k + 1)] do
          if arrInt BLOCK_TABLE b_k = t_k then
            let mut coeff : FW := if s_k = COUNT_SIDE then 1 else beta1
            for i in [0:arrInt BLOCK_COORD_COUNT b_k] do
              let ci := arrInt BLOCK_COORD_OFF b_k + i
              if arrInt COORD_PADDING ci ≠ 0 then
                if s_k = COUNT_SIDE then
                  coeff ← fold (coeff + arrWord COORD_PADDING ci)
                else
                  coeff ← fold (coeff + fpW[GEN ^ i] * arrWord COORD_PADDING ci)
            tableSum ← fold (tableSum + Ex.v blockEqHi[b_k] * coeff)
        paddingSum ← fold (paddingSum + Ex.v padWeight[t_k] * tableSum)
      acc ← fold (acc + paddingSum)
      if s_k = PUSH_SIDE then
        pushPadding ← val paddingSum
    acc ← fold (acc + (1 + selectorSums[s_k]))
    busTableTotal[s_k] := acc + gkrLeaves[GEN ^ s_k]
  let mut claimIdx := N_BUS_CLAIMS  -- the table and public-input claims follow the deduped bus claims
  -- ---- ONE table sumcheck for all six tables ---- Mirrors crates/verifier's table_sumcheck. zc_xi ONCE, each table folding its own identities with a DISJOINT range of its powers (ETA_OFFSET[t]); one shared point zeta (the bus GKR's); n = max_t tau_t rounds. Rounds bind the HIGHEST variable first, so a 2^tau table sits out the first n - tau and joins carrying the challenges it sat out, weighing cprod[n - tau] * peq[tau] where peq[tau] = eq(zeta[..tau], chi[..tau]); the zc_xi-powers are inside constraint_eval.
  --
  -- g^n is hinted, then pinned exactly: the range-checked division slacks force it to dominate every certified tau and the product identity forces it to BE one.
  let gZcN ← hint_witness "zc_tau_max"
  let mut zcIsATau : FW := 1
  for t_k in [0:N_TABLES] do
    let tauG := kb[2 + t_k]
    assert log (gZcN / tauG) < COUNT_BITS
    zcIsATau ← fold (zcIsATau * (gZcN + tauG))
  assert zcIsATau == 0
  -- n <= mu, the `Error::Truncated` of constraints.rs. Every table pushes at kappa = tau, so it holds structurally, but zc_peq below reads zeta[..n] and zeta only holds mu coords: unwritten heap there is prover-chosen.
  assert log (gBusMu / gZcN) < COUNT_BITS
  -- xi, the bytecode value waiting.
  let (xiSp, zcXi) ← squeeze sp rate 1
  let zcXiPows ← B.stackBuf N_ETA_POWS
  zcXiPows[0] := 1
  for k in [1:N_ETA_POWS] do
    zcXiPows[k] := zcXiPows[k - 1] * zcXi
  -- The eq point is the bus GKR's zeta, NOT a fresh one, which is what lets the batch settle the bus forms alongside the constraints. It is also why no target is read: what the three sides' tables owe, each in its own shared power of zc_xi, IS the sum the batch must reach, and zc_xi is squeezed after those totals are fixed, so hitting one number forces all three side equations.
  let mut busTarget : FW := 0
  for sd in [0:N_GKR_SIDES] do
    busTarget ← fold (busTarget + zcXiPows[ETA_FORM_BASE + sd] * busTableTotal[sd])
  -- n vanilla sumcheck rounds: the round polynomial arrives whole, so a round is `h(0) + h(1) == claim` and a fold, with no eq to reapply. The tables still waiting ride inside h, so nothing here is indexed by height; the heights enter only the per-table weights below.
  -- Sized at their cap, n <= mu <= SIZE_BITS, so that they are reserved before the first call.
  let zcRounds ← B.heapBuf ((SIZE_BITS + 1) * ROUND_SLOTS)
  let zcCprod ← B.heapBuf (SIZE_BITS + 1)  -- the challenges bound so far, multiplied
  fsStore (Shifted.of zcRounds) ROUND_FS 1 xiSp
  zcRounds[GEN ^ ROUND_CURSOR] := cursor
  zcRounds[GEN ^ ROUND_CLAIM] := busTarget
  zcCprod[GEN ^ 0] := 1
  let zcRk ← B.heapBuf SIZE_BITS  -- round j's challenge, as chi holds at most SIZE_BITS
  for xk in mul_range 1 gZcN carrying zcRounds, zcRk, zcCprod do
    let rd ← val (zcRounds * xk ^ ROUND_SLOTS)
    let rdCur ← val rd[GEN ^ ROUND_CURSOR]
    let rdClaim ← val rd[GEN ^ ROUND_CLAIM]
    let (ncur, nclaim, rk) ← sumcheckRound4 rd (Shifted.of rdCur) rdClaim
    zcRk[xk] := rk
    let nxt : Shifted := ⟨rd, ROUND_SLOTS⟩
    nxt[GEN ^ ROUND_CURSOR] := ncur
    nxt[GEN ^ ROUND_CLAIM] := nclaim
    -- cprod is the weight of a table that joins here; peq below is the rest
    let cprod ← val (zcCprod[xk] * rk)
    zcCprod[GEN * xk] := cprod
  let zcLast ← val (zcRounds * gZcN ^ ROUND_SLOTS)
  sp := .ptr (← val zcLast[GEN ^ ROUND_FS])
  rate ← B.stackBuf 8
  cursor ← Shifted.of <$> val zcLast[GEN ^ ROUND_CURSOR]
  let claim ← val zcLast[GEN ^ ROUND_CLAIM]
  -- peq[g^tau] = eq(zeta[..tau], chi[..tau]), as a prefix chain.
  let zcPeq ← B.heapBuf (SIZE_BITS + 1)
  -- chi[i]: the variable round n - 1 - i binds, written in the order chi is read
  eqPrefixChainRev.call zcPeq chi zcRk zeta1 gZcN
  -- Per table: every committed column's evaluation (pooled), its AIR constraint at its own reduced point chi[..tau_t], weighted into the batch's final claim.
  let mut airAcc : FW := 0
  -- The column evaluations stay where the stream holds them, N_COL_EVALS consecutive words that fs_next bound: the pool's slots from N_BUS_CLAIMS on are read there rather than copied.
  let colEvalWords : Shifted := cursor
  for t_k in [0:N_TABLES] do
    let tauG := kb[2 + t_k]
    let colEvals ← B.stackBuf TABLE_COLS_CAP
    let colBase := arrInt TABLE_COL_BASE t_k
    for pos in [colBase:colBase + arrInt TABLE_WIDTHS t_k] do
      if pos % 4 = 0 ∧ pos ≠ 0 then  -- the rate is full: permute, a fresh rate
        sp := .state (← fsPerm sp rate 4)
        rate ← B.stackBuf 8
      let (e, next) ← fsNext rate (pos % 4) cursor
      cursor := next
      colEvals[pos - colBase] := e
      claimIdx := claimIdx + 1
    -- The table's AIR constraint at the final point (col_evals is indexed by local column index; the formulas mirror tables.rs Table::constraint). Every value relation rides the bus as a degree-2 coordinate, so only JUMP's is-nonzero indicator has identities of its own.
    let mut constraintEval : FW := 0
    if t_k = TABLE_JUMP then
      -- `b = c*w` and `c*(b+1) = 0`. The condition is K-valued, its memory read carrying literal zeros above the low limb, so both identities are single-lane (tables.rs JumpTable::constraint). Local columns: v_cond at 5, w at 12, the indicator b at 13.
      let c := colEvals[5]
      let b := colEvals[13]
      constraintEval ← fold (zcXiPows[arrInt ETA_OFFSET t_k] * (b + c * Ex.v colEvals[12]))
      constraintEval ← fold (constraintEval + zcXiPows[arrInt ETA_OFFSET t_k + 1] * (c * (b + 1)))
    -- The table's bus coordinates, evaluated at the SAME column evaluations, each the sum of its terms over this table's column evaluations (a product term, an address or an arithmetic result, is degree 2, which the batch's round polynomial already allows); a pull coordinate as its difference from its push twin's, where the two differ. This is what replaces opening those columns at ζ.
    for b_k in [0:N_BLOCKS] do
      if arrInt BLOCK_TABLE b_k = t_k then
        for i in [0:arrInt BLOCK_COORD_COUNT b_k] do
          let ci := arrInt BLOCK_COORD_OFF b_k + i  -- a compile-time index, so `ci` costs nothing
          let (nTerms, first) := if arrInt BLOCK_SIDE b_k = PULL_SIDE then
              (arrInt COORD_DIFF_COUNT ci, arrInt COORD_DIFF_OFF ci)
            else
              (arrInt COORD_TERM_COUNT ci, arrInt COORD_TERM_OFF ci)
          if nTerms ≠ 0 then
            let mut cv : FW := 0
            for j in [0:nTerms] do
              let tj := first + j
              let kind := arrInt TERM_TYPE tj
              if kind = COORD_KIND_CONST then
                cv ← fold (cv + arrWord TERM_CONST tj)
              if kind = COORD_KIND_COL then
                cv ← fold (cv + colEvals[arrInt TERM_COL_A tj])
              if kind = COORD_KIND_SCALED then
                cv ← fold (cv + arrWord TERM_CONST tj * colEvals[arrInt TERM_COL_A tj])
              if kind = COORD_KIND_PROD then
                cv ← fold (cv + arrWord TERM_CONST tj * (colEvals[arrInt TERM_COL_A tj] * colEvals[arrInt TERM_COL_B tj]))
            coordVals[ci] := cv
    -- Its forms, one a side: Σ_b eq_hi(b) · (β + Σ_i w(i) · coord_i). A pull block shares its push twin's eq_hi, so a pull form is push's plus the coordinates where the two differ.
    let mut pushForm : Word := default  -- push's form, which pull's adds to
    for sd in [0:N_GKR_SIDES] do
      let mut form : FW := 0
      for b_k in [arrInt SIDE_BLOCK_START sd:arrInt SIDE_BLOCK_START (sd + 1)] do
        if arrInt BLOCK_TABLE b_k = t_k then
          let mut inner : FW := 0
          for i in [0:arrInt BLOCK_COORD_COUNT b_k] do
            let ci := arrInt BLOCK_COORD_OFF b_k + i
            let nTerms := if sd = PULL_SIDE then arrInt COORD_DIFF_COUNT ci else arrInt COORD_TERM_COUNT ci
            if nTerms ≠ 0 then
              if sd = COUNT_SIDE then
                inner ← fold (inner + coordVals[ci])
              else
                inner ← fold (inner + fpW[GEN ^ i] * coordVals[ci])
          if sd = PUSH_SIDE then
            form ← fold (form + blockEqHi[b_k] * (beta + inner))
          else
            form ← fold (form + Ex.v blockEqHi[b_k] * inner)
      if sd = PUSH_SIDE then
        pushForm ← val form
      if sd = PULL_SIDE then
        form ← fold (pushForm + form)
      constraintEval ← fold (constraintEval + Ex.v zcXiPows[ETA_FORM_BASE + sd] * form)
    airAcc ← fold (airAcc + zcCprod[GEN ^ 0 * (gZcN / tauG)] * zcPeq[tauG] * constraintEval)  -- cprod[n - tau] * peq[tau]
  assert airAcc == claim
  -- ---- public-input binding claim: one per MEM limb, read off no stream ---- The VM's bind_pi_claim claims each committed MEM limb at [rm, 0..] equals that limb's line through the public words, lo_0 + rm*(lo_0 + lo_1) and so on, which the statement alone determines. split_limbs binds each word's two limbs, and the public words' top limbs are zero, as is the top limb's line (doc sec:e2e-pi).
  let (finalSp, rm) ← squeeze sp rate ((N_COL_EVALS + 3) % 4 + 1)
  let (lo0, hi0) ← splitLimbs pi0
  let (lo1, hi1) ← splitLimbs pi1
  claimPool[GEN ^ claimIdx] := lo0 + rm * (lo0 + lo1)
  claimPool[GEN ^ (claimIdx + 1)] := hi0 + rm * (hi0 + hi1)
  claimPool[GEN ^ (claimIdx + 2)] := 0
  return (Ex.act (Sponge.ptrVal (.state finalSp)), cursor, gZcN, bcValue, rm, colEvalWords)

/-- Extend every t-bit prefix p of r by bit t of r, to p and p + 2^t: c0[p], c1[p] weigh the carry 0 and 1 into bit t, and e_t, u_t, v_t are bit t's weights for (x, y) equal, (1, 0) and (0, 1). The zero prefix never carries. Writes the extended weights into the frame runs n0, n1. -/
inline_fn carryStep (c0 c1 n0 n1 : List V) (eT uT vT : Word) (t : Nat) : Unit := do
  for p in [0:2 ^ t] do
    if p = 0 then
      n0[0] := c0[0] * eT
      n0[2 ^ t] := c0[0] * uT
      n1[2 ^ t] := c0[0] * vT
    else
      n0[p] := c0[p] * eT + c1[p] * uT
      n1[p] := c1[p] * vT
      n0[p + 2 ^ t] := c0[p] * uT
      n1[p + 2 ^ t] := c0[p] * vT + c1[p] * eT

/-- carry_step's last bit, the carry out dropped: u_t + v_t = s_t weighs it either way. Writes the weights into the frame run `out`. -/
inline_fn carryWrap (c0 c1 out : List V) (eT sT : Word) (t : Nat) : Unit := do
  for p in [0:2 ^ t] do
    if p = 0 then
      out[0] := c0[0] * eT
      out[2 ^ t] := c0[0] * sT
    else
      out[p] := c0[p] * eT + c1[p] * sT
      out[p + 2 ^ t] := c0[p] * sT + c1[p] * eT

/-- shifts[r] for every used r: the multilinear extension of "x = y + r mod 64" at (a, b), a ripple of the carry over the six bits. Split r = rl + 8 rh: the low three bits leave a carry c into the high three, which then add rh + c, so shifts[r] = L0[rl] H[rh] + L1[rl] H[rh + 1] over tables of eight. Reads the six coordinates of the heap points `a`, `b`; writes the frame run `shifts`. -/
inline_fn keccakShiftsEq (a b : Word) (shifts : List V) : Unit := do
  let wEq ← B.stackBuf KECCAK_Z_BITS
  let wSum ← B.stackBuf KECCAK_Z_BITS
  let wUp ← B.stackBuf KECCAK_Z_BITS
  let wDown ← B.stackBuf KECCAK_Z_BITS
  -- Bits 0 and 3 start the two tables: their weights are the first level itself.
  let lo0 ← B.stackBuf 2
  let lo1 ← B.stackBuf 2
  let hi0 ← B.stackBuf 2
  let hi1 ← B.stackBuf 2
  -- As products, (1 + a)(1 + b) + ab, a(1 + b) and (1 + a)b, trading XORs for MULs; b's 1 + b_t is the local sumcheck's, already in the frame.
  for t in [0:KECCAK_Z_BITS] do
    let aT ← val a[GEN ^ t]
    let bT ← val b[GEN ^ t]
    let aT1 ← val (1 + aT)
    let bT1 ← val (1 + bT)
    if t = 0 then
      lo0[0] := aT1 * bT1 + aT * bT
      lo0[1] := aT * bT1
      lo1[1] := aT1 * bT
    else if t = 3 then
      hi0[0] := aT1 * bT1 + aT * bT
      hi0[1] := aT * bT1
      hi1[1] := aT1 * bT
    else if t + 1 = KECCAK_Z_BITS then
      wEq[t] := aT1 * bT1 + aT * bT
      wSum[t] := aT + bT
    else
      wEq[t] := aT1 * bT1 + aT * bT
      wUp[t] := aT * bT1
      wDown[t] := aT1 * bT
  let mid0 ← B.stackBuf 4
  let mid1 ← B.stackBuf 4
  carryStep lo0 lo1 mid0 mid1 wEq[1] wUp[1] wDown[1] 1
  let low0 ← B.stackBuf 8
  let low1 ← B.stackBuf 8
  carryStep mid0 mid1 low0 low1 wEq[2] wUp[2] wDown[2] 2
  let hmid0 ← B.stackBuf 4
  let hmid1 ← B.stackBuf 4
  carryStep hi0 hi1 hmid0 hmid1 wEq[4] wUp[4] wDown[4] 1
  let high ← B.stackBuf 8
  carryWrap hmid0 hmid1 high wEq[5] wSum[5] 2
  for r in [0:64] do
    if arrInt KECCAK_SHIFT_USED r = 1 then
      if r % 8 = 0 then
        shifts[r] := low0[0] * high[r / 8]
      else
        shifts[r] := low0[r % 8] * high[r / 8] + low1[r % 8] * high[(r / 8 + 1) % 8]

/-- One node of `fold_shifts`: x0 + a (x0 + x1) as (1 + a) x0 + a x1, a MUL for an XOR, the scarcer row. Reads node p of depth t from `src` (its cells for bit t of r equal to `b`) and writes its half into `dst`; `aT` is a_t and `aT1` is 1 + a_t. -/
inline_fn foldNode (src dst : List V) (aT aT1 : Word) (p b t : Nat) : Unit := do
  let n := 2 ^ (KECCAK_Z_BITS - t)
  for k in [0:n / 2] do
    let x0 := src[p * n + (2 * k + (n - 1) * b) % n]
    let x1 := src[p * n + (2 * k + 1 + (n - 1) * b) % n]
    dst[(p + 2 ^ t * b) * (n / 2) + k] := aT1 * x0 + aT * x1

/-- One level of sum_w eq(a, w) V[w - r] for every used r at once, LSB first: node p of depth t is the vector for the residue p of r mod 2^t, 2^(6 - t) cells at p 2^(6 - t). Folding bit t splits it by bit t of r, b: V[w - r] pairs the parent's cells 2k - b and 2k + 1 - b. Reads the level from `src`, writes the next into `dst`, `aT` the slice point's coordinate t; the last level folds only the r that KECCAK_SHIFT_USED marks. -/
inline_fn foldShifts (src dst : List V) (aT : Word) (t : Nat) : Unit := do
  let aT1 ← val (1 + aT)
  for p in [0:2 ^ t] do
    for b in [0:2] do
      if t + 1 ≠ KECCAK_Z_BITS ∨ arrInt KECCAK_SHIFT_USED (p + 2 ^ t * b) = 1 then
        foldNode src dst aT aT1 p b t

/-- <L^T(E), f> for theta, rho, pi's transpose L^T, on weights that factor as lane times slice: E = lanes (x) eZ and f = f_lanes (x) fZ, the slices entering only through shifts[r] = sum_z fZ[z] eZ[(z + r) % 64]. `lanes` is the heap table of E's lane weights, `shifts` the frame cells shifts[r], f_lanes are frame cells from f_off. Returns the form's value. -/
inline_fn keccakForm (lanes : Word) (shifts fLanes : List V) (fOff : Nat) : FW := do
  let mut total : FW := 0
  let column ← B.stackBuf 5
  let columnNext ← B.stackBuf 5
  let fColumn ← B.stackBuf 5
  for x in [0:5] do
    let mut acc : FW := 0
    let mut accNext : FW := 0
    let mut fAcc : FW := 0
    for y in [0:5] do
      let lane := x + 5 * y
      let laneWeight ← val lanes[GEN ^ (arrInt KECCAK_PI lane)]
      let moved ← val (laneWeight * shifts[arrInt KECCAK_RHO lane])
      let fWeight := fLanes[fOff + x + 5 * y]
      total ← fold (total + fWeight * moved)
      acc ← fold (acc + moved)
      accNext ← fold (accNext + laneWeight * Ex.v shifts[(arrInt KECCAK_RHO lane + 1) % 64])
      fAcc ← fold (fAcc + fWeight)
    column[x] := acc
    columnNext[x] := accNext
    fColumn[x] := fAcc
  for x in [0:5] do
    total ← fold (total + fColumn[x] * (column[(x + 1) % 5] + columnNext[(x + 4) % 5]))
  return total

/-- eq(local, z) from the five-coordinate tree `slices` (frame cells) and the top coordinate: `top` where bit 5 of z is set, else `top1` = 1 + top. -/
inline_fn sliceWeight (slices : List V) (top top1 : Word) (z : Nat) : Word := do
  let topFactor := if z / 32 = 1 then top else top1
  val (slices[2 ^ (KECCAK_Z_BITS - 1) - 2 + z % 32] * topFactor)

/-- `total` plus the output windows' weight (verifier::keccak::output_weights): each window's word weight in `words` times its SCALE and its run of bits runs[END / unit] + runs[FROM / unit], summed per lane and weighed by the lane's lanes[off + lane]. -/
inline_fn owinTotal (total : FW) (words : Word) (lanes : List V) (off : Nat) (runs : List V) (unit : Nat) : FW := do
  let mut total := total
  for lane in [0:KECCAK_LANES] do
    let mut used := false
    let mut win : FW := 0
    for k in [0:KECCAK_OWIN_WORD.length] do
      if arrInt KECCAK_OWIN_LANE k = lane then
        used := true
        win ← fold (win + (words[GEN ^ (arrInt KECCAK_OWIN_WORD k)] * arrWord KECCAK_OWIN_SCALE k) * (runs[arrInt KECCAK_OWIN_END k / unit] + runs[arrInt KECCAK_OWIN_FROM k / unit]))
    if used then
      total ← fold (total + lanes[off + lane] * win)
  return total

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- One layer (verifier::keccak::verify_layer): the claim on the states after a round becomes one on the states before it. A claim's position weights are never written out: they are the transpose of the linear layer applied to a lane table times the eq table of six slice coordinates, which is all the record keeps, and what `keccak_form` evaluates them from. The first layer starts with the committed outputs' value waiting in the sponge, its two rate cells p0 and p1.

Takes the sponge `sp`, the stream cursor, y_g = step_g^KR_STEP rem_g (the rounds a layer runs, in the exponent), the claim's record `claim` and the record `out` it fills for the next layer, the claim's iota term, and `stream` (unread, it names the run the cursor reads); returns the sponge and the cursor. -/
guest_fn keccakLayer (first : Nat) (sp0 p0 p1 : Word) (cursor : Shifted) (yG stepG remG claim out iota stream : Word) : Ex × Ex := do
  let mut sp : Sponge := .ptr sp0
  let mut rate ← B.stackBuf 8
  if first = 1 then
    rate[0] := p0
    rate[1] := p1
  -- Each product coefficient's reader, a straight line of sums over the instance weights.
  let readers ← B.stackBuf KECCAK_PROJ_CELLS
  for i in [0:KECCAK_PACK] do
    readers[i] := claim[GEN ^ (KC_MU + i)]
  for t in [0:KECCAK_PROJ_A.length] do
    readers[KECCAK_PACK + t] := readers[arrInt KECCAK_PROJ_A t] + readers[arrInt KECCAK_PROJ_B t]
  -- The product polynomial carries the claim.
  let product ← B.stackBuf KECCAK_PROD_BITS
  let mut projected : FW := 0
  for pos in [first:first + KECCAK_PROD_BITS] do
    -- fs_next, the word read straight into its cell, k = pos - first.
    product[pos - first] := cursor[GEN ^ (pos - first)]
    let coefficient := product[pos - first]
    if pos % 4 = 0 ∧ pos ≠ 0 then
      sp := .state (← fsPerm sp rate 4)
      rate ← B.stackBuf 8
    fsPack rate (pos % 4) coefficient DS_OBSERVE
    projected ← fold (projected + Ex.v readers[arrInt KECCAK_PROJ_OUT (pos - first)] * coefficient)
  let cursor : Shifted := ⟨cursor.base, cursor.exp + KECCAK_PROD_BITS⟩
  assert projected + iota * claim[GEN ^ KC_KAPPA] == claim[GEN ^ KC_VALUE]
  -- At a random point a pack is one field element.
  let (spT, sT) ← squeeze sp rate ((first + KECCAK_PROD_BITS + 3) % 4 + 1)
  -- The point generates E (verifier::keccak::layer_point).
  let s ← val ((sT * sT + sT + KECCAK_POINT_OFFSET) * Y_INV)
  -- mu[i] = emb_i(s), each embedding a product of small irreducible factors.
  let sPowers ← B.stackBuf KECCAK_FAC_DEG
  sPowers[0] := 1
  sPowers[1] := s
  for b in [2:KECCAK_FAC_DEG] do
    sPowers[b] := sPowers[b - 1] * s
  let factors ← B.stackBuf KECCAK_EMB_CELLS
  for f in [0:KECCAK_FAC_N] do
    let mut acc : FW := 0
    for t in [arrInt KECCAK_FAC_START f:arrInt KECCAK_FAC_START (f + 1)] do
      acc ← fold (acc + sPowers[arrInt KECCAK_FAC_IDX t])
    factors[f] := acc
  for t in [0:KECCAK_EMB_A.length] do
    factors[KECCAK_FAC_N + t] := factors[arrInt KECCAK_EMB_A t] * factors[arrInt KECCAK_EMB_B t]
  let mut kappa : FW := 0  -- the sum of the weights
  for i in [0:KECCAK_PACK] do
    out[GEN ^ (KC_MU + i)] := factors[arrInt KECCAK_EMB_OUT i]
    kappa ← fold (kappa + factors[arrInt KECCAK_EMB_OUT i])
  out[GEN ^ KC_KAPPA] := kappa
  let mut value := product[KECCAK_PROD_BITS - 1]
  for k in [1:KECCAK_PROD_BITS] do
    value ← val (value * s + product[KECCAK_PROD_BITS - 1 - k])
  -- The pack and the segment, a runtime number of rounds: KR_STEP step_g, KR_STEP a loop step, then rem_g, one a loop step (a loop rather than an unrolled arm per remainder, whose shared frame would grow every layer's). Each step reads the sponge, the cursor and the running claim from its record in `rounds` and writes them into the next record.
  let prevPoint ← val claim[GEN ^ KC_POINT]
  let point ← B.heapBufDyn yG
  let rounds ← B.heapBuf (KR_SLOTS * KR_CAP)
  fsStore (Shifted.of rounds) KR_FS KR_CAP spT
  rounds[GEN ^ (KR_CURSOR * KR_CAP)] := cursor
  rounds[GEN ^ (KR_CLAIM * KR_CAP)] := value
  for xs in mul_range 1 stepG carrying rounds, prevPoint, point do
    let rd ← val (rounds * xs)
    let pp ← val (prevPoint * xs ^ KR_STEP)
    let pt ← val (point * xs ^ KR_STEP)
    let mut roundSp : Sponge := .ptr (← val rd[GEN ^ (KR_FS * KR_CAP)])
    let mut last : List V := []
    let mut curI : Shifted := Shifted.of (← val rd[GEN ^ (KR_CURSOR * KR_CAP)])
    let mut run ← val rd[GEN ^ (KR_CLAIM * KR_CAP)]
    for q in [0:KR_STEP] do
      -- q has degree two with the eq factor pulled out, and the prover sends its coefficients c1 and c2 (g_1, g_2), c0 being fixed by the claim. With r the round's coordinate and c its challenge, q(c) = claim + (r + c) c1 + (r + c^2) c2, which is the next normalized claim.
      let rEq ← val pp[GEN ^ q]
      let rate ← B.stackBuf 8
      let (g1, cur) ← fsNext rate 0 curI
      let (g2, cur) ← fsNext rate 1 cur
      let (spNext, challenge) ← squeeze roundSp rate 2
      roundSp := .state spNext
      last := spNext
      curI := cur
      pt[GEN ^ q] := challenge
      let gap ← val (rEq + challenge)
      run ← val (run + gap * g1 + (rEq + challenge * challenge) * g2)
    let nxt : Shifted := ⟨rd, 1⟩
    fsStore nxt KR_FS KR_CAP last
    nxt[GEN ^ (KR_CURSOR * KR_CAP)] := curI
    nxt[GEN ^ (KR_CLAIM * KR_CAP)] := run
  let remRounds ← val (rounds * stepG)
  let remPrev ← val (prevPoint * stepG ^ KR_STEP)
  let remPoint ← val (point * stepG ^ KR_STEP)
  for x1 in mul_range 1 remG carrying remRounds, remPrev, remPoint do
    let rd ← val (remRounds * x1)
    let rEq ← val remPrev[x1]
    let roundSp ← val rd[GEN ^ (KR_FS * KR_CAP)]
    let curI : Shifted := Shifted.of (← val rd[GEN ^ (KR_CURSOR * KR_CAP)])
    let rate ← B.stackBuf 8
    let (g1, curI) ← fsNext rate 0 curI
    let (g2, curI) ← fsNext rate 1 curI
    let (roundSp, challenge) ← squeeze (Sponge.ptr roundSp) rate 2
    remPoint[x1] := challenge
    let gap ← val (rEq + challenge)
    let nxt : Shifted := ⟨rd, 1⟩
    fsStore nxt KR_FS KR_CAP roundSp
    nxt[GEN ^ (KR_CURSOR * KR_CAP)] := curI
    nxt[GEN ^ (KR_CLAIM * KR_CAP)] := rd[GEN ^ (KR_CLAIM * KR_CAP)] + gap * g1 + (rEq + challenge * challenge) * g2
  let last ← val (remRounds * remG)
  sp := .ptr (← val last[GEN ^ (KR_FS * KR_CAP)])
  let mut cursor : Shifted := Shifted.of (← val last[GEN ^ (KR_CURSOR * KR_CAP)])
  value ← val last[GEN ^ (KR_CLAIM * KR_CAP)]
  -- The bit position: degree three, the weights being one more multilinear factor.
  let localPt ← B.heapBuf KECCAK_LOCAL_BITS
  for i in [0:KECCAK_LOCAL_BITS] do
    rate ← B.stackBuf 8
    let (c0, cur) ← fsNext rate 0 cursor
    let (c2, cur) ← fsNext rate 1 cur
    let (c3, cur) ← fsNext rate 2 cur
    let (spNext, challenge) ← squeeze sp rate 3
    sp := .state spNext
    cursor := cur
    localPt[GEN ^ i] := challenge
    -- c1 = value + c2 + c3, so h(c) = c0 + c (value + (1 + c) (c2 + (1 + c) c3)).
    let challenge1 ← val (1 + challenge)
    value ← val (c0 + challenge * (value + challenge1 * (c2 + challenge1 * c3)))
  rate ← B.stackBuf 8
  let (tSum0, cur) ← fsNext rate 0 cursor
  let (tSum1, cur) ← fsNext rate 1 cur
  let (tSum2, cur) ← fsNext rate 2 cur
  cursor := cur
  -- The claim's weights at the local point.
  let fLanes ← B.stackBuf (2 ^ (KECCAK_LANE_BITS + 1) - 2)
  eqtreeFrame ⟨localPt, KECCAK_Z_BITS⟩ fLanes KECCAK_LANE_BITS KECCAK_LANES
  let prevLanes ← val claim[GEN ^ KC_LANES]
  let weightAtLocal ← B.stackBuf 1
  if first = 1 then
    -- The first claim weighs the output words (verifier::keccak::output_weights): bit z of lane l by the lane's weight times x^z, and bit z of an output window by its word's weight times SCALE x^z. Bit z = u + 16 h: its eq factors as the low four slice coordinates' against u, `low`, times the top two's against h, B_h, so the bits [16 a, 16 b) weigh low (Q_b + Q_a), Q_k = sum_(h < k) x^(16 h) B_h.
    let mut low : FW := 1
    for t in [0:4] do
      low ← fold (low * (1 + localPt[GEN ^ t] * (1 + GEN ^ (2 ^ t))))
    let z4 ← val localPt[GEN ^ 4]
    let z5 ← val localPt[GEN ^ 5]
    let z41 ← val (1 + z4)
    let z51 ← val (1 + z5)
    let blocks ← B.stackBuf 5  -- Q_k
    blocks[0] := 0
    blocks[1] := z41 * z51
    blocks[2] := blocks[1] + GEN ^ 16 * (z4 * z51)
    blocks[3] := blocks[2] + GEN ^ 32 * (z41 * z5)
    blocks[4] := blocks[3] + GEN ^ 48 * (z4 * z5)
    let mut lanesEq : FW := 0
    for lane in [0:KECCAK_LANES] do
      lanesEq ← fold (lanesEq + fLanes[LANE_OFF + lane] * prevLanes[GEN ^ lane])
    let ow ← owinTotal (← fold (lanesEq * blocks[4])) prevLanes fLanes LANE_OFF blocks 16
    weightAtLocal[0] := low * ow
  else
    let shifts ← B.stackBuf 64
    keccakShiftsEq (← val claim[GEN ^ KC_LOCAL]) localPt shifts
    weightAtLocal[0] := (← keccakForm prevLanes shifts fLanes LANE_OFF)
  assert weightAtLocal[0] * (kappa * tSum0 + (kappa + tSum1) * tSum2) == value
  -- t[k] = sum_j eq[j] T[j + k]: one claim on the state before chi.
  let (spB, beta) ← squeeze sp rate 3
  out[GEN ^ KC_VALUE] := tSum0 + beta * (tSum1 + beta * tSum2)
  out[GEN ^ KC_POINT] := point
  out[GEN ^ KC_LOCAL] := localPt
  let lanes ← B.heapBuf KECCAK_LANES
  for y in [0:5] do
    for x in [0:5] do
      lanes[GEN ^ (x + 5 * y)] := fLanes[LANE_OFF + x + 5 * y] + beta * (fLanes[LANE_OFF + (x + 4) % 5 + 5 * y] + beta * fLanes[LANE_OFF + (x + 3) % 5 + 5 * y])
  out[GEN ^ KC_LANES] := lanes
  -- The next layer's iota term: for every i, the new claim's weight on slice 2^i - 1 of lane 0, through the linear layer's transpose, from its lane and slice weights. The slice weights are an eq tree on the low five coordinates, times the top one's factor where a weight is read.
  let slices ← B.stackBuf (2 ^ KECCAK_Z_BITS - 2)
  eqtreeFrame (Shifted.of localPt) slices (KECCAK_Z_BITS - 1) (2 ^ (KECCAK_Z_BITS - 1))
  let top ← val localPt[GEN ^ (KECCAK_Z_BITS - 1)]
  let top1 ← val (1 + top)
  let flips ← B.heapBuf KECCAK_IOTA_BITS
  for i in [0:KECCAK_IOTA_BITS] do
    let laneW ← val lanes[GEN ^ (arrInt KECCAK_PI 0)]
    let sliceW ← sliceWeight slices top top1 ((2 ^ i - 1 + arrInt KECCAK_RHO 0) % 64)
    let mut flipped ← val (laneW * sliceW)
    for y in [0:5] do
      let laneW ← val lanes[GEN ^ (arrInt KECCAK_PI (1 + 5 * y))]
      let sliceW ← sliceWeight slices top top1 ((2 ^ i - 1 + arrInt KECCAK_RHO (1 + 5 * y)) % 64)
      flipped ← val (flipped + laneW * sliceW)
      let laneW ← val lanes[GEN ^ (arrInt KECCAK_PI (4 + 5 * y))]
      let sliceW ← sliceWeight slices top top1 ((2 ^ i + arrInt KECCAK_RHO (4 + 5 * y)) % 64)
      flipped ← val (flipped + laneW * sliceW)
    flips[GEN ^ i] := flipped
  out[GEN ^ KC_FLIPS] := flips
  return (Ex.act (Sponge.ptrVal (.state spB)), (cursor : Ex))

/-- n rounds of a degree-2 sumcheck with no equality factor. Takes the sponge `sp`, the stream cursor, the claimed sum `value` and the heap run `point` the challenges go to; returns the sponge, the cursor and the reduced claim. -/
guest_fn keccakPlainRounds (n : Nat) (sp0 : Word) (cursor : Shifted) (value point : Word) : Ex × Ex × Word := do
  let mut cursor := cursor
  let mut value := value
  let mut sp : Sponge := .ptr sp0
  for i in [0:n] do
    let rate ← B.stackBuf 8
    let (c0, cur) ← fsNext rate 0 cursor
    let (c2, cur) ← fsNext rate 1 cur
    let (spNext, challenge) ← squeeze sp rate 2
    sp := .state spNext
    cursor := cur
    let c1 ← val (value + c2)
    point[GEN ^ i] := challenge
    value ← val (c0 + challenge * (c1 + challenge * c2))
  return (Ex.act sp.ptrVal, (cursor : Ex), value)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- The KECCAK table's claims at its point on its output words and its input words (verifier keccak_claims), batched by the eq table e of KECCAK_WORD_BITS fresh challenges into a claim on the output words, weighed by e from 0, and one on the input words, weighed by e from KECCAK_INPUT_BASE: what the Keccak reduction takes. `words` are the table's column evaluations from its output words on, the output words then the input words. Writes the output words' weights into `weights`, then the input words' from KECCAK_OUT_WORDS on, and returns the sponge and what the input words and the output words sum to under them. -/
guest_fn keccakClaims (sp0 words weights : Word) : Ex × Ex × Ex := do
  let mut sp : Sponge := .ptr sp0
  let noRate ← B.stackBuf 8
  let rW ← B.heapBuf KECCAK_WORD_BITS
  for i in [0:KECCAK_WORD_BITS] do
    let (spNext, r) ← squeeze sp noRate 0
    sp := .state spNext
    rW[GEN ^ i] := r
  -- The weight of word index i is e_i = eq(r_w, i): the eq table of the low WORD_LOW_BITS challenges, times the top two's quarter weight, which multiplies a quarter's sum once.
  let lows ← B.stackBuf (2 ^ (WORD_LOW_BITS + 1) - 2)
  eqtreeFrame (Shifted.of rW) lows WORD_LOW_BITS (2 ^ WORD_LOW_BITS)
  let rA ← val rW[GEN ^ WORD_LOW_BITS]
  let rB ← val rW[GEN ^ (WORD_LOW_BITS + 1)]
  let quarters ← B.stackBuf 4
  quarters[0] := (1 + rA) * (1 + rB)
  quarters[1] := rA * (1 + rB)
  quarters[2] := (1 + rA) * rB
  quarters[3] := rA * rB
  let mut outValue : FW := 0
  let mut inValue : FW := 0
  for q in [0:4] do
    let mut part : FW := 0
    let mut used := false
    for w in [0:KECCAK_OUT_WORDS] do
      if w / WORD_QUARTER = q then
        used := true
        let low := lows[WORD_LOW_OFF + w % WORD_QUARTER]
        weights[GEN ^ w] := quarters[q] * low
        part ← fold (part + low * words[GEN ^ w])
    if used then
      outValue ← fold (outValue + quarters[q] * part)
    part := 0
    used := false
    for v in [0:KECCAK_IN_WORDS] do
      if (KECCAK_INPUT_BASE + v) / WORD_QUARTER = q then
        used := true
        let low := lows[WORD_LOW_OFF + (KECCAK_INPUT_BASE + v) % WORD_QUARTER]
        weights[GEN ^ (KECCAK_OUT_WORDS + v)] := quarters[q] * low
        part ← fold (part + low * words[GEN ^ (KECCAK_OUT_WORDS + v)])
    if used then
      inValue ← fold (inValue + quarters[q] * part)
  return (Ex.act sp.ptrVal, (inValue : Ex), (outValue : Ex))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- KECCAK validity (verifier::keccak::verify_keccak): a claim on every segment's output, KECCAK_DEPTH layers down to the committed states, every segment at once, then one opening of them. The last segment's output is the permutation's: the table's claim on it at its point rho[..tau] (`keccak_claims`) weighs its words by `weights`' first KECCAK_OUT_WORDS, e, and sums to out_value, and the prover sends the committed outputs' part. Its claim on the input words, weighed by e from KECCAK_OUT_WORDS on and summing to in_value at rho, is opened with them. The opening leaves 64 slices of q_keccak, `slices`, at the point written to `z_vals`: the step, tau coordinates, then the slot. tau >= FLOORS[TABLE_KECCAK] is certified, so the pack count is a real count.

Returns the sponge and the cursor, and the ring-switching map's first challenge, which the permutation taking the last slices draws. -/
guest_fn verifyKeccak (sp0 : Word) (cursor : Shifted) (tauG rho weights inValue outValue zVals slices stream : Word) : Ex × Ex × Word := do
  let noRate ← B.stackBuf 8
  let packG ← val (tauG * INV_GEN ^ KECCAK_PACK_LOG)
  let yG : Shifted := ⟨packG, KECCAK_SEG_LOG⟩
  -- A layer runs y = log(y_g) rounds KR_STEP at a time: y_g = step_g^KR_STEP rem_g, from y's bits, pinned boolean and tied back (y = tau - 3 < 2^5 as tau < COUNT_BITS).
  let yBits ← B.stackBuf 5
  hint_bits_exp yBits[0:5] (← val yG) 5
  for j in [0:5] do
    let bit := yBits[j]
    yBits[j] := bit * bit
  let mut stepG : FW := 1
  for j in [KR_STEP_LOG:5] do
    stepG ← fold (stepG * (1 + yBits[j] * (1 + GEN ^ (2 ^ (j - KR_STEP_LOG)))))
  let mut remG : FW := 1
  for j in [0:KR_STEP_LOG] do
    remG ← fold (remG * (1 + yBits[j] * (1 + GEN ^ (2 ^ j))))
  assert stepG ^ KR_STEP * remG == yG
  let rounds ← B.heapBufDyn (← val ((packG * GEN) ^ OPEN_SLOTS))  -- the opening's, sized before the first call
  -- The claim's point: rho's pack coordinates, then a fresh segment, which `rho` has room for.
  let point : Shifted := ⟨rho, KECCAK_PACK_LOG⟩
  -- The segment: the first claim is multilinear in it.
  let segment ← val (point * packG)
  let mut sp : Sponge := .ptr sp0
  for i in [0:KECCAK_SEG_LOG] do
    let (spNext, r) ← squeeze sp noRate 0
    sp := .state spNext
    segment[GEN ^ i] := r
  -- The committed outputs' value waits in the sponge until the first layer's words.
  let valueRate ← B.stackBuf 8
  let (committed, cur) ← fsNext valueRate 0 cursor
  let mut cursor : Shifted := cur
  let mut fs0 : Ex := Ex.act sp.ptrVal
  -- The first claim combines the output words: instance weights eq(rho_low), position weights e on the word times x^z on the bit.
  let claims ← B.heapBuf ((KECCAK_DEPTH + 1) * KC_SIZE)
  claims[GEN ^ KC_KAPPA] := 1
  claims[GEN ^ KC_POINT] := point
  let muTree ← B.heapBuf (2 ^ (KECCAK_PACK_LOG + 1) - 2)
  eqtree (Shifted.of rho) muTree KECCAK_PACK_LOG
  for i in [0:KECCAK_PACK] do
    claims[GEN ^ (KC_MU + i)] := muTree[GEN ^ (2 ^ KECCAK_PACK_LOG - 2 + i)]
  let firstWords := weights
  claims[GEN ^ KC_LANES] := firstWords
  -- `committed` is the committed outputs' part; the last segment's is the table's.
  let segTree ← B.stackBuf (2 ^ (KECCAK_SEG_LOG + 1) - 2)
  eqtreeFrame (Shifted.of segment) segTree KECCAK_SEG_LOG (2 ^ KECCAK_SEG_LOG)
  claims[GEN ^ KC_VALUE] := committed + segTree[2 ^ KECCAK_SEG_LOG - 2 + KECCAK_SEGMENTS - 1] * outValue
  for step in [0:KECCAK_DEPTH] do
    let claim : Shifted := ⟨claims, step * KC_SIZE⟩
    -- iota flips known positions of lane 0, per segment a different round's. The first claim's segment is `segment`.
    let segmentTree ← if step = 0 then pure segTree else do
      let claimPoint ← val claim[GEN ^ KC_POINT]
      let tree ← B.stackBuf (2 ^ (KECCAK_SEG_LOG + 1) - 2)
      eqtreeFrame (Shifted.of (← val (claimPoint * packG))) tree KECCAK_SEG_LOG (2 ^ KECCAK_SEG_LOG)
      pure tree
    -- The claim's weights where iota can flip, slice 2^i - 1 of lane 0, for the i this step's round constants set: the first claim's are x^(2^i - 1) times lane 0's word weight and the scaled weights of the output windows holding the bit (FROM <= z < END); a later claim's come from its lane and slice weights through the linear layer's transpose.
    let flips ← B.stackBuf KECCAK_IOTA_BITS
    let stepLo := arrInt KECCAK_IOTA_START (KECCAK_SEGMENTS * step)
    let stepHi := arrInt KECCAK_IOTA_START (KECCAK_SEGMENTS * step + KECCAK_SEGMENTS)
    for i in [0:KECCAK_IOTA_BITS] do
      if (List.range' stepLo (stepHi - stepLo)).any (arrInt KECCAK_IOTA_IDX · = i) then
        if step = 0 then
          let mut bitWeight : FW ← fold firstWords[GEN ^ 0]
          for k in [0:KECCAK_OWIN_WORD.length] do
            if arrInt KECCAK_OWIN_LANE k = 0 ∧ arrInt KECCAK_OWIN_FROM k / 2 ^ i = 0 ∧ (2 ^ i - 1) / arrInt KECCAK_OWIN_END k = 0 then
              bitWeight ← fold (bitWeight + firstWords[GEN ^ (arrInt KECCAK_OWIN_WORD k)] * arrWord KECCAK_OWIN_SCALE k)
          flips[i] := bitWeight * GEN ^ (2 ^ i - 1)
        else
          let claimFlips ← val claim[GEN ^ KC_FLIPS]
          flips[i] := claimFlips[GEN ^ i]
    let mut iota : FW := 0
    for m in [0:KECCAK_SEGMENTS] do
      let mut flipped : FW := 0
      for t in [arrInt KECCAK_IOTA_START (KECCAK_SEGMENTS * step + m):arrInt KECCAK_IOTA_START (KECCAK_SEGMENTS * step + m + 1)] do
        flipped ← fold (flipped + flips[arrInt KECCAK_IOTA_IDX t])
      iota ← fold (iota + Ex.v segmentTree[2 ^ KECCAK_SEG_LOG - 2 + m] * flipped)
    -- The first layer finds the committed outputs' value waiting in `valueRate`.
    let (first, p0, p1) : Nat × Ex × Ex :=
      if step = 0 then (1, valueRate[0], valueRate[1]) else (0, 0, 0)
    let (n0, cursorW) ← keccakLayer.call first fs0 p0 p1 cursor yG stepG remG claim (claim * GEN ^ KC_SIZE) iota stream
    fs0 := n0
    cursor := Shifted.of cursorW
  -- ---- the opening: the inputs the layers leave, and at rho the committed outputs and the input words ---- Batched by the powers of gamma: one sumcheck over the step, a pack's instances first, then over the slot, then the 64 slices there.
  let last : Shifted := ⟨claims, KECCAK_DEPTH * KC_SIZE⟩
  let (gSp, gamma) ← squeeze (Sponge.ptr (← val fs0)) noRate 0
  let value ← val (last[GEN ^ KC_VALUE] + gamma * (committed + gamma * inValue))
  let (packSp, packCur, value) ← keccakPlainRounds.call KECCAK_PACK_LOG (Ex.act (Sponge.ptrVal (.state gSp))) cursor value zVals
  let mut eqLow ← val (1 + rho[GEN ^ 0] + zVals[GEN ^ 0])
  for i in [1:KECCAK_PACK_LOG] do
    eqLow ← val (eqLow * (1 + rho[GEN ^ i] + zVals[GEN ^ i]))
  -- The pack coordinates, a runtime number of rounds, each record carrying eq(P, step) and eq(rho, step) so far, P the last claim's pack point.
  let lastPoint ← val last[GEN ^ KC_POINT]
  let zPack : Shifted := ⟨zVals, KECCAK_PACK_LOG⟩
  rounds[GEN ^ ROUND_FS] := packSp
  rounds[GEN ^ ROUND_CURSOR] := packCur
  rounds[GEN ^ ROUND_CLAIM] := value
  rounds[GEN ^ OPEN_EQ_PACK] := 1
  rounds[GEN ^ OPEN_EQ_INST] := eqLow
  for xt in mul_range 1 packG carrying rounds, zPack, lastPoint, point do
    let rd ← val (rounds * xt ^ OPEN_SLOTS)
    let roundSp ← val rd[GEN ^ ROUND_FS]
    let cur : Shifted := Shifted.of (← val rd[GEN ^ ROUND_CURSOR])
    let rate ← B.stackBuf 8
    let (c0, cur) ← fsNext rate 0 cur
    let (c2, cur) ← fsNext rate 1 cur
    let (roundSp, challenge) ← squeeze (Sponge.ptr roundSp) rate 2
    zPack[xt] := challenge
    let challenge1 ← val (1 + challenge)
    let rdNext : Shifted := ⟨rd, OPEN_SLOTS⟩
    fsStore rdNext ROUND_FS 1 roundSp
    rdNext[GEN ^ ROUND_CURSOR] := cur
    rdNext[GEN ^ ROUND_CLAIM] := c0 + challenge * (rd[GEN ^ ROUND_CLAIM] + challenge1 * c2)
    rdNext[GEN ^ OPEN_EQ_PACK] := rd[GEN ^ OPEN_EQ_PACK] * (challenge1 + lastPoint[xt])
    rdNext[GEN ^ OPEN_EQ_INST] := rd[GEN ^ OPEN_EQ_INST] * (challenge1 + point[xt])
  let opened ← val (rounds * packG ^ OPEN_SLOTS)
  let slot ← val (zVals * tauG)
  let (spW, cursorW, value) ← keccakPlainRounds.call QKECCAK_SLOT_LOG opened[GEN ^ ROUND_FS] opened[GEN ^ ROUND_CURSOR] opened[GEN ^ ROUND_CLAIM] slot
  cursor := Shifted.of cursorW
  sp := .ptr spW
  let mut rate ← B.stackBuf 8
  for z in [0:BASE_FIELD_BITS] do
    if z % 4 = 0 ∧ z ≠ 0 then
      sp := .state (← fsPerm sp rate 4)
      rate ← B.stackBuf 8
    let (w, cur) ← fsNext rate (z % 4) cursor
    cursor := cur
    slices[GEN ^ z] := w
  let (spM, mapFirst) ← squeeze sp rate 4
  -- The check: the slices weigh mu~(step_lo) eq(P, step_hi) on the inputs' weights and eq(rho, step) gamma on the committed outputs' plus gamma times the input words', each a row of 64 at the slot point.
  let slotTree ← B.stackBuf (2 ^ (QKECCAK_SLOT_LOG + 1) - 2)
  eqtreeFrame (Shifted.of slot) slotTree QKECCAK_SLOT_LOG KECCAK_SLOTS_USED
  -- The inputs, state m at slots KECCAK_LANES m on: each lane's weight, and the last claim's weights on the slices through shifts[r] = sum_z slices[z] eq(a, z + r), a the last layer's slice point, folded a bit at a time for every r at once.
  let lastSeg ← B.stackBuf (2 ^ (KECCAK_SEG_LOG + 1) - 2)
  eqtreeFrame (Shifted.of (← val (lastPoint * packG))) lastSeg KECCAK_SEG_LOG (2 ^ KECCAK_SEG_LOG)
  let inLanes ← B.stackBuf KECCAK_LANES
  for lane in [0:KECCAK_LANES] do
    let mut laneAcc : FW := 0
    for m in [0:KECCAK_SEGMENTS] do
      laneAcc ← fold (laneAcc + lastSeg[2 ^ KECCAK_SEG_LOG - 2 + m] * slotTree[SLOT_OFF + KECCAK_LANES * m + lane])
    inLanes[lane] := laneAcc
  let lastLocal ← val last[GEN ^ KC_LOCAL]
  let mut level ← B.stackBuf 64
  for z in [0:BASE_FIELD_BITS] do
    level[z] := slices[GEN ^ z]
  for t in [0:KECCAK_Z_BITS] do
    let folded ← B.stackBuf 64
    foldShifts level folded (← val lastLocal[GEN ^ t]) t
    level := folded
  let shifts := level
  let lowTree ← B.stackBuf (2 ^ (KECCAK_PACK_LOG + 1) - 2)
  eqtreeFrame (Shifted.of zVals) lowTree KECCAK_PACK_LOG KECCAK_PACK
  let mut muAtLow : FW := 0
  for i in [0:KECCAK_PACK] do
    muAtLow ← fold (muAtLow + lowTree[2 ^ KECCAK_PACK_LOG - 2 + i] * last[GEN ^ (KC_MU + i)])
  let partInputs ← val (muAtLow * opened[GEN ^ OPEN_EQ_PACK])
  let form ← keccakForm (← val last[GEN ^ KC_LANES]) shifts inLanes 0
  let onInputs ← val (partInputs * form)
  -- A run of bits [8 a, 8 b) of the slices weighing x^z on slice z is pfx[b] + pfx[a], pfx[k] = sum_(z < 8 k) x^z s_z, a byte at a time by Horner.
  let pfx ← B.stackBuf 9
  pfx[0] := 0
  for j in [0:8] do
    let mut byte ← val slices[GEN ^ (8 * j + 7)]
    for u in [1:8] do
      byte ← val (byte * GEN + slices[GEN ^ (8 * j + 7 - u)])
    if j = 0 then
      pfx[1] := byte
    else
      pfx[j + 1] := pfx[j] + GEN ^ (8 * j) * byte
  -- The committed outputs, state m + 1 at slots KECCAK_LANES (1 + m) on: each lane's word, then the output windows.
  let outLanes ← B.stackBuf KECCAK_LANES
  let mut laneWords : FW := 0
  for lane in [0:KECCAK_LANES] do
    let mut laneAcc : FW := 0
    for m in [0:KECCAK_SEGMENTS - 1] do
      laneAcc ← fold (laneAcc + segTree[2 ^ KECCAK_SEG_LOG - 2 + m] * slotTree[SLOT_OFF + KECCAK_LANES * (1 + m) + lane])
    outLanes[lane] := laneAcc
    laneWords ← fold (laneWords + laneAcc * firstWords[GEN ^ lane])
  let total ← owinTotal (← fold (laneWords * pfx[8])) firstWords outLanes 0 pfx 8
  -- The input words (verifier::keccak::input_slice_weights): the flags, bit v of slot KECCAK_FLAG_SLOT at bit 0, then each group of input windows, its words' weights e times their slots' weights.
  let inWeights : Shifted := ⟨weights, KECCAK_OUT_WORDS⟩
  let mut flags : FW := 0
  for v in [0:KECCAK_N_FLAGS] do
    flags ← fold (flags + inWeights[GEN ^ v] * slices[GEN ^ v])
  let mut inputs ← fold (slotTree[SLOT_OFF + KECCAK_FLAG_SLOT] * flags)
  for g in [0:KECCAK_IWIN_FROM.length] do
    let mut coef : FW := 0
    for e in [arrInt KECCAK_IWIN_START g:arrInt KECCAK_IWIN_START (g + 1)] do
      coef ← fold (coef + inWeights[GEN ^ (arrInt KECCAK_IWIN_WORD e)] * slotTree[SLOT_OFF + arrInt KECCAK_IWIN_SLOT e])
    inputs ← fold (inputs + (coef * arrWord KECCAK_IWIN_SCALE g) * (pfx[arrInt KECCAK_IWIN_END g / 8] + pfx[arrInt KECCAK_IWIN_FROM g / 8]))
  assert onInputs + opened[GEN ^ OPEN_EQ_INST] * gamma * (total + gamma * inputs) == value
  return (Ex.act (Sponge.ptrVal (.state spM)), (cursor : Ex), mapFirst)

/-- out[r] = Psi(v) = sum_b g_b v^(2^b), the inner stage: 7 squarings and 8 products. `g` holds the map's challenges g_0 .. g_7 in frame cells. -/
inline_fn ringPsi (out : List V) (r : Nat) (v : Word) (g : List V) : Unit := do
  let mut psi ← val (g[0] * v)
  let mut v := v
  for b in [1:RING_MAP_WIDTH - 1] do
    v ← val (v * v)
    psi ← val (psi + g[b] * v)
  v ← val (v * v)
  out[r] := psi + g[RING_MAP_WIDTH - 1] * v

/-- T = sum_i x^i Phi(s_i) = sum_p f_p (sum_i z_p^i Psi(s_i))^(2^(8p)), z_p = x^(2^(64 - 8p)) in K, so a slice takes Psi alone. The eight sums run Horner over the slices from the bottom, RS_CHUNK an iteration, in w_p = 1/z_p: they come out as sum_i w_p^(63 - i) Psi(s_i), and the final x^63 = (z_p^63)^(2^(8p)) restores them all. Takes the heap runs `slices` (the 64 slices s_i) and `mapChallenges` (f_0 .. f_7, then g_0 .. g_7); returns T. -/
guest_fn ringSwitchTarget (slices mapChallenges : Word) : Ex := do
  let rsChain ← B.heapBuf 72
  for p in [0:RING_MAP_WIDTH] do
    rsChain[GEN ^ p] := 0
  for xRound in mul_range 1 (GEN ^ RS_CHUNK) carrying mapChallenges, slices, rsChain do
    let g ← B.stackBuf RING_MAP_WIDTH  -- read once an iteration, not once a row
    for b in [0:RING_MAP_WIDTH] do
      g[b] := mapChallenges[GEN ^ (RING_MAP_WIDTH + b)]
    let rows ← val (slices * xRound ^ RS_CHUNK)
    let psi ← B.stackBuf RS_CHUNK
    for r in [0:RS_CHUNK] do
      ringPsi psi r (← val rows[GEN ^ r]) g
    let row ← val (rsChain * xRound ^ RING_MAP_WIDTH)
    for p in [0:RING_MAP_WIDTH] do
      let mut acc ← val row[GEN ^ p]
      for r in [0:RS_CHUNK] do
        acc ← val (acc * arrWord RING_W p + psi[r])
      row[GEN ^ (RING_MAP_WIDTH + p)] := acc
  let sums ← val (rsChain * (GEN ^ 8) ^ 8)
  let mut total ← val (mapChallenges[GEN ^ 0] * sums[GEN ^ 0])
  for p in [1:RING_MAP_WIDTH] do
    let mut h ← val sums[GEN ^ p]
    for _ in [0:RING_MAP_WIDTH * p] do
      h ← val (h * h)
    total ← val (total + mapChallenges[GEN ^ p] * h)
  return total * GEN ^ 63

/-- One ring-switched claim's transparent weight at the opening point: sum_k c_k eq-run_k, the map's Frobenius coefficients `cTable` against `rs_eq_run`'s products over the slot point at `zVals` (`point1` = 1 + the opening point, `qkeccakvG` the q_keccak column's coordinate count in the exponent). Returns the weight. -/
guest_fn ringSwitchWeight (zVals point1 cTable qkeccakvG : Word) : Ex := do
  let prodFinal ← rsEqRun.call zVals point1 qkeccakvG
  let mut rsWeight : FW := 0
  for k in [0:BASE_FIELD_BITS] do
    rsWeight ← fold (rsWeight + cTable[GEN ^ k] * prodFinal[GEN ^ k])
  return rsWeight

/-- Certify the native order (descending kappa, then ascending column index) group by group: a column group, a run of columns sharing one kappa source, is consecutive in it, so a hinted order of the groups, certified strictly descending in its rank key, places every column. Takes the heap runs `kappaBase` (each kappa source's certified log, in the exponent) and `gSquares` (the exponent tables); returns g^(sum 2^kappa) and the heap run of each column's g^offset. -/
guest_fn certifyPlacement (kappaBase gSquares : Word) : Ex × Word := do
  let kb ← B.stackBuf 8
  for i in [0:N_TABLES + 2] do
    kb[i] := kappaBase[GEN ^ i]
  let rankKeys : Shifted := ⟨gSquares, RANK_KEYS_AT⟩
  let groupKey ← B.heapBuf N_COL_GROUPS
  let groupSize ← B.heapBuf N_COL_GROUPS
  for group in [0:N_COL_GROUPS] do
    let c0 := arrInt COL_GROUP_START group
    let kappaG ← val (Ex.v kb[arrInt COL_KAPPA_SRC c0] * GEN ^ (arrInt COL_KAPPA_ADJ c0))
    -- g_squares spans SIZE_BITS, and every kappa is under it: a certified log <= 30 (log_mem or a tau), the baked bytecode log, or q_keccak's tau_5 + QKECCAK_SLOT_LOG.
    assert log kappaG < SIZE_BITS
    -- Descending kappa, then the group's first (compact, native-order) index ascending.
    groupKey[GEN ^ group] := rankKeys[kappaG] * INV_GEN ^ c0
    groupSize[GEN ^ group] := gSquares[kappaG] ^ (arrInt COL_GROUP_START (group + 1) - c0)
  -- Advice: the groups in native order, each index range-checked and placed once (write-once), each key below the one before.
  let groupOrder ← B.heapBuf N_COL_GROUPS
  hint_witness groupOrder[0:N_COL_GROUPS] "col_group_order"
  let groupBase ← B.heapBuf N_COL_GROUPS
  let mut gTotal : FW := 1
  let mut prevKey : Option Word := none
  for rank in [0:N_COL_GROUPS] do
    let gi ← val groupOrder[GEN ^ rank]
    assert log gi < N_COL_GROUPS
    let key ← val groupKey[gi]
    -- A negative step wraps around the order of GEN and cannot pass this check.
    if let some prev := prevKey then
      assert log (prev / key * INV_GEN) < RANK_KEY_BOUND
    let base ← val gTotal  -- write-once: a repeated group collides
    groupBase[gi] := base
    gTotal ← fold (gTotal * groupSize[gi])
    prevKey := some key
  let colOffG ← B.heapBuf N_COMMITTED_COLS
  for group in [0:N_COL_GROUPS] do
    let c0 := arrInt COL_GROUP_START group
    let step ← val gSquares[GEN ^ (arrInt COL_KAPPA_ADJ c0) * kb[arrInt COL_KAPPA_SRC c0]]
    let mut off ← val groupBase[GEN ^ group]
    for col in [c0:arrInt COL_GROUP_START (group + 1)] do
      colOffG[GEN ^ col] := off
      if col + 1 ≠ arrInt COL_GROUP_START (group + 1) then
        off ← val (off * step)
  return (gTotal, colOffG)

/-- The column's selector at the complete opening point, from hinted g-power digits of its offset's nibbles at and above kappa // 4, each range-checked below 16. Pinning their weighted product to the certified offset makes them its own nibbles (a base-16 representation is unique), and that offset is 2^kappa-aligned (certify_placement orders kappa descending), so the lowest digit, kappa's own nibble, is a multiple of 2^(4 - width): the strided level-width table holds it. Both offset and point are zero above m, so extending to 4 * SEL_NIBBLES adds only factors eq(0, 0) = 1. Takes the column's g^offset, the heap tables `selEq` (`selector_tables`) and `selG` (the nibbles' g-power shares); returns the selector. -/
guest_fn columnSelector (kappa : Nat) (offset selEq selG : Word) : Ex := do
  let lo := kappa / 4
  let digits ← B.stackBuf SEL_NIBBLES
  B.hintDigitsExp digits[0:SEL_NIBBLES - lo] offset (4 * SEL_NIBBLES) (SEL_NIBBLES - lo) 4 (4 * lo)
  let mut selector : FW := 1
  let mut rebuilt : FW := 1
  for j in [lo:SEL_NIBBLES] do
    let width := if j = lo then 4 * j + 4 - kappa else 4
    let d := digits[j - lo]
    assert log d < 16
    selector ← fold (selector * selEq[GEN ^ (SEL_EQ_STRIDE * j + SEL_EQ_OFF.getD (width - 1) 0) * d])
    rebuilt ← fold (rebuilt * selG[GEN ^ (16 * j) * d])
  assert rebuilt == offset
  return selector

/-- Per nibble j of the selector bits, the eq tables over its top 1..4 coordinates, the level-w one at SEL_EQ_OFF[w - 1], strided: entry u, a multiple of 2^(4 - w), holds the eq of bit t of u against coordinate 4j + t for t >= 4 - w. Takes the heap runs `point` and `point1` = 1 + point; returns the heap table. -/
guest_fn selectorTables (point point1 : Word) : Word := do
  let selEq ← B.heapBuf (SEL_NIBBLES * SEL_EQ_STRIDE)
  for j in [0:SEL_NIBBLES] do
    let levels ← B.stackBuf 64
    levels[0] := point1[GEN ^ (4 * j + 3)]
    levels[8] := point[GEN ^ (4 * j + 3)]
    for w in [1:4] do
      let r ← val point[GEN ^ (4 * j + 3 - w)]
      let r1 ← val point1[GEN ^ (4 * j + 3 - w)]
      for i in [0:2 ^ w] do
        let e := i * 2 ^ (4 - w)
        levels[16 * w + e] := levels[16 * (w - 1) + e] * r1
        levels[16 * w + e + 2 ^ (3 - w)] := levels[16 * (w - 1) + e] * r
    for w in [0:4] do
      for i in [0:2 ^ (w + 1)] do
        let e := i * 2 ^ (3 - w)
        selEq[GEN ^ (SEL_EQ_STRIDE * j + SEL_EQ_OFF.getD w 0 + e)] := levels[16 * w + e]
  return selEq

set_option maxHeartbeats 4000000 in
/-- Evaluate each transparent weight at the complete point in witness order. A claim is its low point followed by the certified column's selector bits; a q_keccak lane puts its slot's bits between the two. point1 = 1 + point holds each coordinate's eq factor against a zero bit.

Takes the exponent tables `gSquares`, the points `zeta` (GKR), `chi` (table sumcheck) and `oodZ` (OOD sample), the public-input value `rm`, the certified sizes g^mu, g^n, g^log_mem, g^tau_keccak, `kappaBase`, the batching challenge `lamCl`, the columns' g^offsets, the Keccak openings' points `zVals` and the ring-switch table `cTable`, `open_stacked`'s results (the complete point, 1 + it, the inner sum, the tail weight and the sumcheck target) and g^m; returns nothing, the run failing unless the batched weights times the tail weight equal the sumcheck target. -/
guest_fn checkOpeningTerminal (gSquares zeta chi rm gBusMu gZcN gLogMem tauKeccakG kappaBase lamCl colOffsets
    zVals cTable point point1 innerTotal yrAtTail sumcheckTarget oodZ gmv : Word) : Unit := do
  let zetaEqChain ← B.heapBuf 35
  eqPrefixChain.call zetaEqChain 1 zeta point1 gBusMu
  let chiEqChain ← B.heapBuf 35
  eqPrefixChain.call chiEqChain 1 chi point1 gZcN
  let slotPoint ← val (point * tauKeccakG)
  let slotPoint1 ← val (point1 * tauKeccakG)
  let piChain ← B.heapBuf 35
  piChain[GEN ^ 0] := 1
  piChain[GEN ^ 1] := rm + point1[GEN ^ 0]
  for xk in mul_range GEN gLogMem carrying piChain, point1 do
    let prefixEq ← val (piChain[xk] * point1[xk])
    piChain[GEN * xk] := prefixEq
  let piEq ← val piChain[gLogMem]
  -- Every low dimension here is a certified log at a baked kappa source, as certify_placement derives the columns'.
  let kb ← B.stackBuf 8
  for i in [0:N_TABLES + 2] do
    kb[i] := kappaBase[GEN ^ i]
  let selEq ← selectorTables.call point point1
  let selG : Shifted := ⟨gSquares, SIZE_BITS⟩  -- exponent_tables' constant nibble shares
  let selectors ← B.stackBuf N_COMMITTED_COLS
  for col in [0:N_COMMITTED_COLS] do
    let offset ← val colOffsets[GEN ^ col]
    let kappaG ← val (Ex.v kb[arrInt COL_KAPPA_SRC col] * GEN ^ (arrInt COL_KAPPA_ADJ col))
    vm_dispatch log kappaG into [selectors[col]] with
      arm < N_COLUMN_LOGS => columnSelector arm (offset, selEq, selG)
  let mut innerSum := innerTotal
  let mut lamPow := lamCl  -- the pool's powers, as verify_sub batched it
  for j in [0:N_CLAIMS] do
    let buf := arrInt CLAIM_POINT_BUF j
    if buf ≠ POINT_BUF_KECCAK_OUT then
      let col := arrInt CLAIM_COMMITTED_COL j
      let cplenG ← val (Ex.v kb[arrInt CLAIM_KAPPA_SRC j] * GEN ^ (arrInt CLAIM_KAPPA_ADJ j))
      let lowEq ←
        if buf = POINT_BUF_PI then pure piEq
        else if buf = POINT_BUF_ZETA then val zetaEqChain[cplenG]
        else if buf = POINT_BUF_RHO then val chiEqChain[cplenG]
        else do
          -- POINT_BUF_QKECCAK_RHO, the slot's bits between the low point and the selector bits. Top bit first, so claims sharing high slot bits share partial products.
          let mut slotEq : FW := 1
          for kk in [0:QKECCAK_SLOT_LOG] do
            let k := QKECCAK_SLOT_LOG - 1 - kk
            let slotFactor ← if arrInt CLAIM_QKECCAK_SLOT_BITS (QKECCAK_SLOT_LOG * j + k) = 1 then
                val slotPoint[GEN ^ k]
              else
                val slotPoint1[GEN ^ k]
            slotEq ← fold (slotEq * slotFactor)
          val (slotEq * chiEqChain[cplenG])
      let nlowAdj := if buf = POINT_BUF_QKECCAK_RHO then arrInt CLAIM_KAPPA_ADJ j + QKECCAK_SLOT_LOG else arrInt CLAIM_KAPPA_ADJ j
      -- The claim's low dimension is its column's kappa: by construction when the two share a kappa source, else checked.
      if arrInt CLAIM_KAPPA_SRC j ≠ arrInt COL_KAPPA_SRC col ∨ nlowAdj ≠ arrInt COL_KAPPA_ADJ col then
        assert Ex.v kb[arrInt CLAIM_KAPPA_SRC j] * GEN ^ nlowAdj == Ex.v kb[arrInt COL_KAPPA_SRC col] * GEN ^ (arrInt COL_KAPPA_ADJ col)
      innerSum ← val (innerSum + lamPow * lowEq * selectors[col])
      lamPow ← val (lamPow * lamCl)
  let lamOut := lamPow
  -- The Keccak reduction's claim on q_keccak, over the whole column and ring-switched: it leads the batch at lam_cl^0. A lane claim's low point is tau_keccak long, the kappa check above holding it to this column.
  let qkeccakvG : Shifted := ⟨tauKeccakG, QKECCAK_SLOT_LOG⟩
  if arrInt COL_KAPPA_SRC QKECCAK_COMMITTED_COL ≠ TABLE_KECCAK + 2 ∨ arrInt COL_KAPPA_ADJ QKECCAK_COMMITTED_COL ≠ QKECCAK_SLOT_LOG then
    assert qkeccakvG == Ex.v kb[arrInt COL_KAPPA_SRC QKECCAK_COMMITTED_COL] * GEN ^ (arrInt COL_KAPPA_ADJ QKECCAK_COMMITTED_COL)
  innerSum ← val (innerSum + (← ringSwitchWeight.call zVals point1 cTable qkeccakvG) * selectors[QKECCAK_COMMITTED_COL])
  -- The OOD sample's claim, after the pool's: eq(z, .) over the stack's m variables.
  let oodChain ← B.heapBuf (MAX_STACK_LOG + 1)
  eqPrefixChain.call oodChain lamOut oodZ point1 gmv
  assert (innerSum + oodChain[gmv]) * yrAtTail == sumcheckTarget

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- In-circuit verification of ONE inner proof for the statement (pi_0, pi_1), mirroring `crates/verifier` step for step; the `# ---- ... ----` headers below run in that order. All proof data is hinted HERE, so each call pops the next sub-proof's entry of every witness stream and the body lowers once. The exponent tables are shared read-only; the deferred claim goes to `defer_out`.

The pool holds every committed-coordinate claim's value in decompose order (the points are the GKR zetas, resolvable from the baked block structure) and its certified low dimension, which the terminal pins its lengths against.

Takes the statement `pi0`, `pi1`, the Fiat-Shamir IV `iv0`, `iv1`, the exponent tables `gSquares` and the heap run `deferOut`; returns nothing, the run failing unless the proof verifies.
-/
guest_fn verifySub (pi0 pi1 iv0 iv1 gSquares deferOut : Word) : Unit := do
  let claimPool ← B.heapBuf N_CLAIMS
  let tabs : Shifted := ⟨gSquares, WIN_TAB_AT⟩
  -- ---- sponge seed (statement pre-bound: the hinted IV and public input) ---- The sponge's first permutation takes the IV and the public input as its rate, from the zero state.
  let seed ← B.stackBuf KECCAK_STATE
  keccak_cells [iv0, iv1, pi0, pi1] seed (final := false)
  let mut sp : Sponge := .state seed
  let stream ← B.heapBuf STREAM_CAP
  hint_witness stream[0:STREAM_CAP] "stream"
  let mut cursor : Shifted := Shifted.of stream  -- the proof stream, replayed word by word (advance = * g)
  -- verify_keccak and its layers take `stream` too, unread: it names, for formal/, the run their cursor reads stay in.
  -- ---- announced layout and PCS rate (observed, then certified) ---- The stream announces the memory's log size and each table's row count as integer WORDS; the shape-generic phases need logs as G-POWERS (loop bounds, match scrutinees). log_mem is reassembled from its advice-decomposed bits, with no hint and no g^j -> j lookup. A table's log height is advice, which verify_tables certifies to be the least holding its rows, above its floor.
  let tableRows ← B.heapBuf N_TABLES
  let mut rate ← B.stackBuf 8
  let mut logMemWord : Word := default
  for i in [0:N_TABLES + 1] do
    if i % 4 = 0 ∧ i ≠ 0 then
      sp := .state (← fsPerm sp rate 4)
      rate ← B.stackBuf 8
    let (x, cur) ← fsNext rate (i % 4) cursor
    cursor := cur
    if i = 0 then
      logMemWord := x
    else
      tableRows[GEN ^ (i - 1)] := x
  if (N_TABLES + 1) % 4 = 0 then
    sp := .state (← fsPerm sp rate 4)
    rate ← B.stackBuf 8
  let (logInvRate, cur) ← fsNext rate ((N_TABLES + 1) % 4) cursor
  cursor := cur
  let rateSel ← val (gPowerOfWord.call logInvRate / GEN)
  assert log rateSel < LIG_N_RATES
  let dimsG ← B.heapBuf (N_TABLES + 1)  -- [g^log_mem, g^tau_0 .. g^tau_{N_TABLES-1}]
  let gLogMem ← gPowerOfWord.call logMemWord
  assert log gLogMem < MAX_LOG_MEM + 1  -- native log_mem <= MAX_LOG_MEM
  assert log (gLogMem / GEN ^ MIN_LOG_MEM) < COUNT_BITS  -- native MIN_LOG_MEM <= log_mem
  dimsG[GEN ^ 0] := gLogMem
  hint_witness dimsG[1 : 1 + N_TABLES] "table_logs"  -- certified in verify_tables
  -- kappa_base maps a kappa source index to its certified log (source 0 = const via the baked adj). Each block's kappa then DERIVES from its structural source as a compile-time offset off a certified log: no hint, and nothing left free.
  let kappaBase ← B.heapBuf (N_TABLES + 2)
  let kb ← B.stackBuf (N_TABLES + 2)  -- the same, in the frame
  kb[0] := 1
  kb[1] := gLogMem
  for t in [0:N_TABLES] do
    kb[2 + t] := dimsG[GEN ^ (t + 1)]
  for i in [0:N_TABLES + 2] do
    kappaBase[GEN ^ i] := kb[i]
  -- The ONE bus depth, COMPUTED (not hinted): mu = log2_ceil(Σ_b 2^κ_b) over PUSH's blocks; pull matches by pairing, the count tree is padded to it.
  let mut pushTotal : FW := 1
  for b in [arrInt SIDE_BLOCK_START PUSH_SIDE:arrInt SIDE_BLOCK_START (PUSH_SIDE + 1)] do
    pushTotal ← fold (pushTotal * gSquares[GEN ^ (arrInt BLOCK_KAPPA_ADJ b) * kb[arrInt BLOCK_KAPPA_SRC b]])  -- g^(sum of 2^kappa)
  let gBusMu ← log2CeilInTheExponent.call 0 SIZE_BITS pushTotal gSquares
  let zeta ← B.heapBuf SIZE_BITS  -- the ONE shared GKR point: its first mu coords, mu <= SIZE_BITS
  -- ---- commitment root (2 words), kept for the opening phase ---- The announcement's N_TABLES + 2 words, then the root's two halves, wait as one run.
  if (N_TABLES + 2) % 4 = 0 then
    sp := .state (← fsPerm sp rate 4)
    rate ← B.stackBuf 8
  let (commitRoot0, cur) ← fsNextCell rate ((N_TABLES + 2) % 4) cursor
  cursor := cur
  if (N_TABLES + 3) % 4 = 0 then
    sp := .state (← fsPerm sp rate 4)
    rate ← B.stackBuf 8
  let (commitRoot1, cur) ← fsNextCell rate ((N_TABLES + 3) % 4) cursor
  cursor := cur
  -- ---- the committed size: placement, then g^m, m = max(log2_ceil(sum_cols 2^kappa), PCS_MIN_MU) ---- g_total is g^(sum 2^kappa) from the certified placement walk.
  let (gTotal, colOffsets) ← certifyPlacement.call kappaBase gSquares
  let gmv ← log2CeilInTheExponent.call PCS_MIN_MU SIZE_BITS gTotal gSquares  -- g^m
  let sizeSel ← val (gmv * LIG_MIN_SHIFT_INV)  -- g^(m - MIN)
  assert log sizeSel < LIG_N_LOG_SIZES
  -- ---- the root's OOD sample (verifier read_ood) ---- z of the stack's m variables, the first drawn by the permutation that takes the root's halves, then the stack's value at z.
  let (zSp, zFirst) ← squeeze sp rate ((N_TABLES + 3) % 4 + 1)
  let oodZ ← B.heapBuf MAX_STACK_LOG
  let fsOut : Ex := Ex.act (Sponge.ptrVal (.state zSp))
  let fs0 ← vm_dispatch log sizeSel with
    s < LIG_N_LOG_SIZES => squeezePointFrom (LIG_MIN_LOG_SIZE + s) (fsOut, zFirst, oodZ)
  -- The value's permutation draws the first fingerprint weight.
  rate ← B.stackBuf 8
  let (oodValue, cur) ← fsNext rate 0 cursor
  cursor := cur
  let (wSp, w0) ← squeeze (Sponge.ptr fs0) rate 1
  sp := .state wSp
  -- ---- bus challenges ---- A tuple is fingerprinted linearly: slot x weighs its own challenge fp_w[x] (doc sec:gp). The bus GKR's root-most layer is never its last, the push depth being at least BUS_MIN_MU, its least over executions of this bytecode.
  assert log (gBusMu * INV_GEN ^ BUS_MIN_MU) < SIZE_BITS
  let noRate ← B.stackBuf 8
  let fpW ← B.heapBuf N_TUPLE_SLOTS
  fpW[GEN ^ 0] := w0
  for x in [1:N_TUPLE_SLOTS] do
    let (spNext, wx) ← squeeze sp noRate 0
    sp := .state spNext
    fpW[GEN ^ x] := wx
  let (betaSp, beta) ← squeeze sp noRate 0
  -- ---- ONE GKR grand product: every tree batched ----
  let (fs0, next, gkrLeaves) ← verifyBusGkr.call (Ex.act (Sponge.ptrVal (.state betaSp))) cursor gBusMu zeta stream
  cursor := Shifted.of next
  -- ---- the bus leaves, the table sumcheck, and the public-input claim ----
  let chi ← B.heapBuf SIZE_BITS  -- chi[i] = the challenge that bound variable i
  let idxTab ← B.heapBuf SIZE_BITS  -- INDEX_MLE_FACTORS[t] = 1 + g^(2^t)
  for t in [0:SIZE_BITS] do
    idxTab[GEN ^ t] := arrWord INDEX_MLE_FACTORS t
  let bcPoint ← B.heapBuf N_TUPLE_BITS
  let (fs0, next, gZcN, bcValue, rm, colEvalWords) ← verifyTables.call fs0 cursor pi0 pi1 zeta gBusMu dimsG tableRows gSquares fpW beta claimPool chi idxTab gkrLeaves bcPoint stream
  cursor := Shifted.of next
  -- ---- KECCAK validity, by GKR over the rounds ----
  let tauKeccakG ← val dimsG[GEN ^ (TABLE_KECCAK + 1)]  -- the KECCAK table's certified tau
  let zVals ← B.heapBuf QKECCAK_VARS_CAP
  let slices ← B.heapBuf BASE_FIELD_BITS
  -- The table's point, then the Keccak reduction's segment.
  let rho ← B.heapBuf (SIZE_BITS + KECCAK_SEG_LOG)
  for xk in mul_range 1 tauKeccakG carrying rho, chi do
    let coordinate ← val chi[xk]
    rho[xk] := coordinate
  let wordWeights ← B.heapBuf (KECCAK_OUT_WORDS + KECCAK_IN_WORDS)
  let (fs0, inValue, outValue) ← keccakClaims.call fs0 (colEvalWords * GEN ^ (KECCAK_OUT_POOL - N_BUS_CLAIMS)) wordWeights
  let (kSp, cursorW, mapFirst) ← verifyKeccak.call fs0 cursor tauKeccakG rho wordWeights inValue outValue zVals slices stream
  cursor := Shifted.of cursorW
  sp := .ptr kSp
  -- ---- stacked mixed opening: ring-switch front + claim combination ---- The opening's slices were read and bound above; this block only binds them to the commitment. Phi(v) = sum_p f_p Psi(v)^(2^(8p)), Psi(v) = sum_b g_b v^(2^b): its expansion has all 64 Frobenius terms soundness needs. Then the batching challenge lam_cl.
  rate ← B.stackBuf 8
  let ch ← B.stackBuf (2 * RING_MAP_WIDTH)  -- f_0 .. f_7, then g_0 .. g_7
  ch[0] := mapFirst
  for i in [1:2 * RING_MAP_WIDTH] do
    let (spNext, mapChallenge) ← squeeze sp rate 0
    sp := .state spNext
    ch[i] := mapChallenge
  let mapChallenges ← B.heapBuf (2 * RING_MAP_WIDTH)
  for i in [0:2 * RING_MAP_WIDTH] do
    mapChallenges[GEN ^ i] := ch[i]
  -- The same map as a Frobenius sum, for the transparent weight: c_(8p+b) = f_p g_b^(2^(8p)).
  let cTable ← B.heapBuf BASE_FIELD_BITS
  for b in [0:RING_MAP_WIDTH] do
    let mut power := ch[RING_MAP_WIDTH + b]
    for p in [0:RING_MAP_WIDTH] do
      cTable[GEN ^ (RING_MAP_WIDTH * p + b)] := ch[p] * power
      if p + 1 ≠ RING_MAP_WIDTH then
        for _ in [0:RING_MAP_WIDTH] do
          power ← val (power * power)
  let mut target ← ringSwitchTarget.call slices mapChallenges
  -- ONE batching challenge for the whole pool: N_CLAIMS - 1 fewer Fiat-Shamir hashes than a challenge per claim, and none for the values themselves, `fs_next` having bound every one it read and the public-input ones deriving from the seeded statement and rm, so `lam_cl` already depends on all of them. Disjoint power ranges, as for the zc_xi-powers above: the ring-switch claim takes lam_cl^0, the pool lam_cl^1 onward (bar the KECCAK virtual columns' claims, which the Keccak reduction consumed), and the OOD claim the power after the pool's last.
  let (lamSp, lamCl) ← squeeze sp rate 0
  let mut lamPow := lamCl
  for j in [0:N_CLAIMS] do
    if arrInt CLAIM_POINT_BUF j ≠ POINT_BUF_KECCAK_OUT then
      if j / N_BUS_CLAIMS = 0 then
        target ← val (target + lamPow * claimPool[GEN ^ j])
      else if (j - N_BUS_CLAIMS) / N_COL_EVALS = 0 then
        target ← val (target + lamPow * colEvalWords[GEN ^ (j - N_BUS_CLAIMS)])
      else
        target ← val (target + lamPow * claimPool[GEN ^ j])
      lamPow ← val (lamPow * lamCl)
  -- The OOD sample's claim closes the batch.
  target ← val (target + lamPow * oodValue)
  -- One arm per size, the rate passed on. Both are transcript-bound and range-checked above, so a single compiled guest dispatches independently for every inner proof in a mixed-rate batch.
  let fsOut : Ex := Ex.act (Sponge.ptrVal (.state lamSp))
  vm_dispatch log sizeSel into opened = [_, _, _, _, _] with
    mIdx < LIG_N_LOG_SIZES => openStacked mIdx (rateSel, fsOut, target, commitRoot0, commitRoot1, gTotal, cursor, tabs, gSquares)
  let sumcheckTarget := opened[0]
  let point := opened[1]
  let point1 := opened[2]
  let innerTotal := opened[3]
  let yrAtTail := opened[4]
  -- `stream` is a fixed-capacity witness transport. The shape fixes the exact consumed prefix, whose every word is transcript-bound; the unused suffix is outside the recursively verified proof and intentionally unconstrained.
  -- ---- generalized eval_b terminal (runtime claim shapes) ----
  checkOpeningTerminal.call gSquares zeta chi rm gBusMu gZcN gLogMem tauKeccakG kappaBase lamCl colOffsets zVals cTable point point1 innerTotal yrAtTail sumcheckTarget oodZ gmv
  -- ---- export this sub-proof's deferred-claim data to the caller (FRESH_*) ----
  for k in [0:BYTECODE_LOG] do
    deferOut[GEN ^ k] := zeta[GEN ^ k]
  for k in [0:LOG2_BYTECODE_COLS] do
    deferOut[GEN ^ (BYTECODE_LOG + k)] := bcPoint[GEN ^ k]
  deferOut[GEN ^ FRESH_BC_VALUE] := bcValue

end
end LeanVM.Guest.Program
