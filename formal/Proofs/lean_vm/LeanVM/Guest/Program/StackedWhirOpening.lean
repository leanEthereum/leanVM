/-
  LeanVM.Guest.Program.StackedWhirOpening

  The guest's section "the stacked WHIR opening".
-/

module

public import LeanVM.Guest.Program.MerklePaths

/-!
# The stacked WHIR opening

Each of a level's fold rounds is a plain degree-2 sumcheck round, its challenge alpha folding the next lane variable of the oracle and of the weight, so the alphas are the weight's point (verifier::whir::verify_whir). A non-final level then commits the folded polynomial and glues its OOD claim and its queries, each opened row folded as the lanes were: lanes 2m and 2m + 1 to (1 + alpha) v_2m + alpha v_(2m+1). The final level sends the folded polynomial, checks its queries against it, and closes with a sumcheck over it.
-/

namespace LeanVM.Guest.Program

open LeanVM.Parameters LeanVM.Core LeanVM.Dsl

@[expose] public section

/-- n stream words into out, then, with `nonce`, a grinding nonce, then the permutation the next challenge comes from. Returns that challenge, the permutation's fourth lane (where the proof of work is), its pointer (`fs_ptr`) and the cursor. -/
guest_fn openingMessage (sp : Word) (cursor : Shifted) (out : Word) (n nonce : Nat) : Word × Word × Ex × Ex := do
  let mut cursor := cursor
  let mut sp : Sponge := .ptr sp
  let mut rate ← B.stackBuf 8
  for pos in [0:n] do
    if pos % 4 = 0 then
      if pos ≠ 0 then
        sp := .state (← fsPerm sp rate 4)
        rate ← B.stackBuf 8
    let (value, next) ← fsNext rate (pos % 4) cursor
    cursor := next
    out[GEN ^ pos] := value
  -- the permutation the challenge comes from
  let mut state : List V := []
  if nonce = 1 then
    if n % 4 = 0 then
      if n ≠ 0 then
        sp := .state (← fsPerm sp rate 4)
        rate ← B.stackBuf 8
    state ← fsAbsorbNonce sp rate (n % 4) (← val cursor[GEN ^ 0])
    cursor := ⟨cursor.base, cursor.exp + 1⟩
  else if n = 0 then
    state ← fsPerm sp rate 0
  else
    state ← fsPerm sp rate ((n + 3) % 4 + 1)
  let (challenge, powLane) ← challengeLanes state
  return (challenge, powLane, Ex.act (Sponge.ptrVal (.state state)), cursor)

/-- n challenges whose first, `first`, a permutation already drew, the sponge its state: the other n - 1 are fresh squeezes. Returns the sponge. -/
guest_fn squeezePointFrom (sp first point : Word) (n : Nat) : Word := do
  point[GEN ^ 0] := first
  if n / 2 = 0 then
    return sp
  let noRate ← B.stackBuf 8
  let mut s : Sponge := .ptr sp
  for x in [1:n] do
    let (nxt, r) ← squeeze s noRate 0
    s := .state nxt
    point[GEN ^ x] := r
  s.ptrVal

/-- One plain degree-2 sumcheck round: h(0) + h(1) == claim fixes h's linear coefficient, so c0 and c2 are sent and h(r) = c0 + r (claim + (1 + r) c2). Returns the sponge, the cursor, h(r) and r. -/
guest_fn plainRound (sp : Word) (cursor : Shifted) (claim : Word) : Word × Ex × Ex × Word := do
  let rate ← B.stackBuf 8
  let (c0, cursor) ← fsNext rate 0 cursor
  let (c2, cursor) ← fsNext rate 1 cursor
  let (sp, r) ← squeeze sp rate 2
  return (← Sponge.ptrVal (.state sp), cursor, c0 + r * (claim + (1 + r) * c2), r)

/-- A path's run, of path_depth / QW windows: level l's node at cells 4l, 4l + 1 and its sibling at 4l + 2, 4l + 3, from the leaf up, then the cap leaf's node, then the position's windows (`decode_query_windows`), its path's and the cap leaf's index, then its query's fold. -/
inline_fn walkRun (pathDepth : Nat) : List V := do
  if pathDepth = QW then B.stackBuf (4 * QW + 5)
  else if pathDepth = 2 * QW then B.stackBuf (8 * QW + 6)
  else if pathDepth = 3 * QW then B.stackBuf (12 * QW + 7)
  else B.stackBuf (16 * QW + 8)

/-- Window i of a Merkle path, QW levels whose order bits are k's: each hashes its node with the node's sibling, on the side the bit names, into the node above. Returns the last one, a `match` taking a result. -/
inline_fn walkWindow (walk : List V) (i k : Nat) : Word := do
  for r in [0:QW] do
    let at_ := 4 * (QW * i + r)
    if (k / 2 ^ r) % 2 = 0 then
      keccak walk[at_:at_ + 2] walk[at_ + 2:at_ + 4] walk[at_ + 4:at_ + 6]
    else
      keccak walk[at_ + 2:at_ + 4] walk[at_:at_ + 2] walk[at_ + 4:at_ + 6]
  return walk[4 * QW * i + 4 * QW]

/-- Ties a hashed path to the one before it in position order, whose run is at `prev`, where they part: c = 1 at two cap leaves, 2 + t at level t, each putting this position after that one; or c = path_depth + 2 at the same position. c = 0 is the first position, with 0 for `prev`. Every cell it stores into is written, by the hints or the hashes, so each store is an equality. Returns the cap leaf's index window read through `run`, the walk's own address: the load makes the pointer the next path takes as `prev` a readable address, so not the first path's `0`. -/
inline_fn walkLink (walk : List V) (run prev tabs cap flags : Word) (pathDepth c : Nat) : Ex := do
  let win := 4 * pathDepth + 2
  let index := win + pathDepth / QW
  if c / 2 = 0 then
    -- A cap leaf no earlier position reached, at node 2^cap_depth + its index: its flag at cell node, which the cap check carries to the root, and its digest at cells 2 node, 2 node + 1, which the walk must hash to. `level_queries` folds the constant parts into `cap` and `flags`, so one copy serves every cap depth.
    if c = 0 then
      assert prev == 0
    else
      -- log prev[index] < log walk[index]: the bound's g⁻¹ multiple first, then the value
      let k ← val (walk[index] * INV_GEN)
      discard <| B.rangeCheckK (← val prev[GEN ^ index]) k
    let flag ← val (flags * walk[index])
    flag[GEN ^ 0] := 1
    let leaf ← val (cap * walk[index] * walk[index])
    walk[4 * pathDepth] := leaf[GEN ^ 0]
    walk[4 * pathDepth + 1] := leaf[GEN ^ 1]
  else if c = pathDepth + 2 then
    -- The same position: its windows, its fold, its row's digest and its siblings are the other's, so its path is the other's, its fold is that of the other's row, and its run is the other's to a later path.
    for j in [0:pathDepth / QW + 2] do
      walk[win + j] := prev[GEN ^ (win + j)]
    for half in [0:2] do
      walk[half] := prev[GEN ^ half]
      for lvl in [0:pathDepth] do
        walk[4 * lvl + 2 + half] := prev[GEN ^ (4 * lvl + 2 + half)]
  else
    -- The same bits above bit t, bit b of window i, which is 0 there and 1 here. So at level t each one's node is the other's sibling, and from there up the two paths are one: this one's siblings are the other's, and so is its cap leaf.
    let t := c - 2
    let i := t / QW
    let b := t % QW
    for j in [i + 1:pathDepth / QW + 1] do
      walk[win + j] := prev[GEN ^ (win + j)]
    let there ← val (tabs * prev[GEN ^ (win + i)])
    let here ← val (tabs * walk[win + i])
    here[GEN ^ (SPLIT_TAB + SPLIT_TAB_LEN + 2 ^ QW * b)] := there[GEN ^ (SPLIT_TAB + 2 ^ QW * b)]
    for half in [0:2] do
      walk[4 * t + 2 + half] := prev[GEN ^ (4 * t + half)]
      walk[4 * t + half] := prev[GEN ^ (4 * t + 2 + half)]
      for lvl in [t + 1:pathDepth] do
        walk[4 * lvl + 2 + half] := prev[GEN ^ (4 * lvl + 2 + half)]
  return run[GEN ^ index]

/-- A Merkle path from its leaf's digest, in walk[0:2], into the cap, with its query's windows and fold: its siblings hinted, a window of QW levels a dispatch, each arm knowing its levels' order bits. Then `walk_link` ties it to the path before it, where the hinted g^tie says they part. The windows' dispatches are one after the other, so each arm ends in the next one's. Their ranges are literals: 2^QW windows, path_depth + 3 ties. -/
inline_fn walkPath (walk : List V) (run wins fold prev tie tabs cap flags : Word) (pathDepth : Nat) : Unit := do
  let win := 4 * pathDepth + 2
  for i in [0:pathDepth / QW + 1] do
    walk[win + i] := wins[GEN ^ i]
  walk[win + pathDepth / QW + 1] := fold
  for lvl in [0:pathDepth] do
    hint_witness walk[4 * lvl + 2:4 * lvl + 4] "merkle_children"
  let nWin := pathDepth / QW
  assert log tie < pathDepth + 3
  for i in [0:nWin] do
    let w := walk[win + i]
    vm_match log w into top = [_] for k < 2 ^ QW =>
      top[0] := (← walkWindow walk i k)
  -- Its scrutinee is no frame cell, so the dispatch is not chained from the windows': its arms, all inlined, get the Keccak constants set above them, as every such `match` does.
  B.keccakConsts true
  vm_match log tie into tied = [_] for c < pathDepth + 3 =>
    tied[0] := (← walkLink walk run prev tabs cap flags pathDepth c)

/-- sum_(c < n) coefs[c] prod_(i: c_i = 1) ws[i], the novel basis at a point whose What_i normalizers the coefficients already carry: folded the lowest bit first, out[m] = in[2m] + ws[i] in[2m + 1], level i of `buf` at 2^(nbits+1) - 2^(nbits+1-i). -/
inline_fn novelEval (coefs : Word) (ws : List V) (n nbits : Nat) : Word := do
  let buf ← if nbits / 4 = 0 then B.stackBuf 16
    else if nbits = 4 then B.stackBuf 32
    else if nbits = 5 then B.stackBuf 64
    else B.stackBuf 128
  if nbits = 0 then
    return ← val coefs[GEN ^ 0]
  for i in [0:nbits] do
    let nIn := (n + 2 ^ i - 1) / 2 ^ i
    let at_ := 2 ^ (nbits + 1) - 2 ^ (nbits + 1 - i)
    for m in [0:(nIn + 1) / 2] do
      let (lo, hi) ← if i = 0 then do
          let lo ← val coefs[GEN ^ (2 * m)]
          let hi ← if (2 * m + 1) / nIn = 0 then val coefs[GEN ^ (2 * m + 1)] else pure lo
          pure (lo, hi)
        else
          let src := 2 ^ (nbits + 1) - 2 ^ (nbits + 2 - i)
          pure (buf[src + 2 * m], buf[src + 2 * m + 1])
      if (2 * m + 1) / nIn = 0 then
        buf[at_ + m] := lo + ws[i] * hi
      else
        buf[at_ + m] := lo
  return buf[2 ^ (nbits + 1) - 4]

/-- The leaf digest of a level-0 row, its cells p_j = w_2j + Y w_(2j+1) hinted: the KECCAK hashing a cell pins its top limb to zero, so it is two words of K. The first z words are the compile-time zeros of the lanes the commitment leaves out: the cells of zeros alone are set, and an odd z's cell of one zero is Y times a word proved in K. -/
inline_fn level0Leaf (cells digest : List V) (interleave z : Nat) : Unit := do
  hint_witness cells[z / 2:interleave / 2] "merkle_leaf_rows"
  for j in [0:z / 2] do
    cells[j] := 0
  if z % 2 = 1 then
    let word ← val (cells[z / 2] * Y_INV)
    assert_in_k word word
  keccak_cells cells[0:interleave / 2] digest

/-- sum_n inner[n % 8] outer[n / 8] cells[31 - n] over a level-0 row's cells but the z / 2 of zeros, which come first: a dot product with 8 weights for each 8 cells, then one of those with 4. -/
inline_fn level0Dot (cells inner outer : List V) (z : Nat) : Word := do
  let live := LANES_0 / 2 - z / 2
  let mut total : FW := 0
  for g in [0:(live + 7) / 8] do
    let mut acc : FW := 0
    for i in [0:min 8 (live - 8 * g)] do
      acc ← fold (acc + inner[i] * cells[LANES_0 / 2 - 1 - (8 * g + i)])
    total ← fold (total + outer[g] * acc)
  total.val

/-- A level-0 row folded at the level's challenges, u + s(v) for its two dot products with the level's weights (`level0Weights`), s the conjugation of E over K with s(Y) = Y^2. -/
inline_fn level0Fold (cells weights : List V) (z : Nat) : Word := do
  let u ← level0Dot cells weights[0:8] weights[8:12] z
  let v ← level0Dot cells weights[12:20] weights[20:24] z
  val (u + (← conjugate v Y_SQ))

/-- The level's weights, read once for the rows of a call. -/
inline_fn level0LoadWeights (eqw : Word) : List V := do
  let weights ← B.stackBuf EQW_0
  for k in [0:EQW_0] do
    weights[k] := eqw[GEN ^ k]
  return weights

/-- A level-0 row: 2^folds K lanes, its leaf image listing them from the top down, its first z words the lanes the commitment leaves out (`open_stacked`). Those are the compile-time zeros the native verifier puts there: only the rest is hinted, hashed and folded. Returns the leaf's digest, and leaves in the query's fold cell the row folded at the level's challenges, whose weights are at eqw (`level0Fold`). -/
guest_fn level0Row (eqw query : Word) (folds z : Nat) : Word × Word := do
  let interleave := 2 ^ folds
  let weights ← level0LoadWeights eqw
  let cells ← B.stackBuf (LANES_0 / 2)
  let digest ← B.stackBuf 2
  level0Leaf cells digest interleave z
  query[GEN ^ Q_FOLD] := (← level0Fold cells weights z)
  return (digest[0], digest[1])

/-- `level0_row` for two queries. -/
guest_fn level0Rows (eqw query0 query1 : Word) (folds z : Nat) : Word × Word × Word × Word := do
  let interleave := 2 ^ folds
  let weights ← level0LoadWeights eqw
  let cells0 ← B.stackBuf (LANES_0 / 2)
  let cells1 ← B.stackBuf (LANES_0 / 2)
  let digest0 ← B.stackBuf 2
  let digest1 ← B.stackBuf 2
  level0Leaf cells0 digest0 interleave z
  level0Leaf cells1 digest1 interleave z
  query0[GEN ^ Q_FOLD] := (← level0Fold cells0 weights z)
  query1[GEN ^ Q_FOLD] := (← level0Fold cells1 weights z)
  return (digest0[0], digest0[1], digest1[0], digest1[1])

/-- seed times the eq tensor of the points, the first point's coordinate the lowest bit of the index. -/
inline_fn eqWeights (seed : FW) (point : List Word) : List FW := do
  let mut weights := [seed]
  for r in point do
    let hi ← weights.mapM fun w => fold (w * r)
    let lo ← (weights.zip hi).mapM fun (w, h) => fold (w + h)
    weights := lo ++ hi
  return weights

/-- The weights a level-0 row's cells fold by. Cell 31 - n of a row is p = v_(2n+1) + Y v_(2n), and lanes 2n and 2n + 1 fold by (1 + a_0) e_n and a_0 e_n, e the eq tensor of the challenges a_1 to a_5. With s the conjugation of E over K, s(Y) = Y^2, a_0 v_(2n+1) + (1 + a_0) v_(2n) = A p + B s(p) for A = Y^3 + Y^2 a_0 and B = Y^3 + Y^6 a_0. So the fold is u + s(v), u the cells' dot product with A e, and v with t(B) t(e), t = s^2 the inverse of s. Each tensor is written as its first 8 weights, with the factor A or t(B), then the 4 of the last two challenges. -/
inline_fn level0Weights (alphas : Shifted) (out : Word) : Unit := do
  let point ← (List.range 6).mapM fun i => val alphas[GEN ^ i]
  let conjugates ← point.mapM fun a => conjugate a Y_CONJ
  let seed ← fold (Y_CUBE + Y_SQ * point.headD default)
  let conjugateSeed ← fold (Y_FIFTH + Y_CUBE * conjugates.headD default)
  for (at_, seed, point) in [(0, seed, point), (12, conjugateSeed, conjugates)] do
    let inner ← eqWeights seed (point.extract 1 4)
    let outer ← eqWeights 1 (point.drop 4)
    for (w, i) in (inner ++ outer).zipIdx do
      out[GEN ^ (at_ + i)] := w

/-- The next query to open: g^its index hinted, below n_last * g. Marks it with `mark`, which no other opening of the level writes, so no query is opened twice; returns its cells and the tie of its path (`walk_link`). -/
inline_fn openQuery (queries nLast : Word) (mark : Ex) : Word × Word := do
  let slot ← B.stackBuf 2
  hint_witness slot "merkle_slots"
  assert log slot[0] ≤ log nLast  -- below n_last * g
  let query ← val (queries * slot[0])
  query[GEN ^ Q_MARK] := mark
  return (query, slot[1])

/-- The `lanes` E lanes of a row from its leaf's cells, three for every two lanes, (c0, c1) (c2, c0') (c1', c2'): the middle one's limbs exposed (`split_limbs`), they are the lanes again. Returns the row folded as the prover folded the lanes, a dot product with the level's eq table `eqw`. -/
inline_fn extRowFold (cells : List V) (eqw : Word) (lanes : Nat) : Word := do
  let row ← B.stackBuf lanes
  for p in [0:lanes / 2] do
    let (lo, hi) ← splitLimbs cells[3 * p + 1]
    row[2 * p] := cells[3 * p] + Y_SQ * lo
    row[2 * p + 1] := hi + Y_TOWER * cells[3 * p + 2]
  let acc ← B.stackBuf lanes
  acc[0] := eqw[GEN ^ 0] * row[0]
  for l in [1:lanes] do
    acc[l] := acc[l - 1] + eqw[GEN ^ l] * row[l]
  return acc[lanes - 1]

/-- One opened query: the hinted row hashed up its Merkle path, tied to the path whose run is at link[0], and folded as the prover folded the lanes, into the query's fold cell, a dot product with the level's eq table eqw. A level-0 row is folded from its leaf's cells, two lanes each (`level0Fold`), eqw its weights. A deeper row is its leaf's hinted cells, three for every two E lanes, (c0, c1) (c2, c0') (c1', c2'): the middle one's limbs exposed (`split_limbs`), they are the lanes again. Stores the path's run at link[1], before the walk reads through it. Marks the query with `mark`. -/
inline_fn openingQuery (cap flags eqw queries link : Word) (mark : Ex) (tabs nLast : Word) (zeros : Ex) (base folds leafCells pathDepth : Nat) : Unit := do
  let (query, tie) ← openQuery queries nLast mark
  let walk ← walkRun pathDepth
  if base = 1 then
    -- The row's shape depends on its zero lanes, one arm each.
    let z ← val zeros
    vm_dispatch log z into _t = [walk[0], walk[1]] with zl < ZERO_LANES_CAP => level0Row folds zl (eqw, query)
  else
    let cells ← B.stackBuf (3 * LIG_ROW_CAP / 2)
    hint_witness cells[0:leafCells] "merkle_leaf_rows"
    keccak_cells cells[0:leafCells] walk[0:2]
    query[GEN ^ Q_FOLD] := (← extRowFold cells eqw (2 ^ folds))
  let run ← B.shifted (← B.addr walk) 0
  link[GEN ^ 1] := run
  let wins ← val query[GEN ^ Q_WINS]
  let fold ← val query[GEN ^ Q_FOLD]
  let prev ← val link[GEN ^ 0]
  walkPath walk run wins fold prev tie tabs cap flags pathDepth

/-- A level-0 opening's odd first query, the first of all, marked 0: tied to nothing, its run stored for the path after it (`opening_query`). A function of its own, where its path's dispatches chain. -/
guest_fn openingFirst (cap flags eqw queries links tabs nLast zeros : Word) (folds leafCells pathDepth : Nat) : Unit := do
  openingQuery cap flags eqw queries links 0 tabs nLast zeros 1 folds leafCells pathDepth

/-- A level's queries, each opened, in the order of their positions, its path tied to the one before it: two an iteration at level 0, in one call for their rows, after one alone when odd_g = g; one an iteration deeper, odd_g = 1. A query at another's position is opened again, tied to it, so two children of one shape pop and allocate alike. Specialized by row and path shape, so opening configurations share the code. links holds each path's run, in position order, after 0 for the first of all: a path stores its own after the run before it, which it reads. Each opening marks its query with a value no other writes: at level 0 iteration xi's two xi^2 and xi^2 * g, the first of all 0; deeper iteration xi's xi. -/
guest_fn openingQueries (cap flags eqw queries tabs nItersG oddG nLast zeros : Word) (base folds leafCells pathDepth : Nat) : Unit := do
  let loopLinks ← if base = 1 then do
      let links ← B.heapBufDyn (← val (nItersG * nItersG * GEN * GEN))
      links[GEN ^ 0] := 0
      vm_if oddG != 1 then
        assert oddG == GEN
        openingFirst.call folds leafCells pathDepth cap flags eqw queries links tabs nLast zeros
      val (links * oddG)
    else do
      let links ← B.heapBufDyn (← val (nItersG * GEN * GEN))
      links[GEN ^ 0] := 0
      pure links
  for xi in mul_range 1 nItersG carrying loopLinks, queries, nLast, zeros, eqw, tabs, cap, flags do
    if base = 1 then
      let link ← val (loopLinks * xi * xi)
      let mark ← val (xi * xi)
      let (queryA, tieA) ← openQuery queries nLast mark
      let (queryB, tieB) ← openQuery queries nLast (mark * GEN)
      let walkA ← walkRun pathDepth
      let walkB ← walkRun pathDepth
      vm_dispatch log zeros into _t = [walkA[0], walkA[1], walkB[0], walkB[1]] with zl < ZERO_LANES_CAP => level0Rows folds zl (eqw, queryA, queryB)
      let runA ← B.shifted (← B.addr walkA) 0
      link[GEN ^ 1] := runA
      let winsA ← val queryA[GEN ^ Q_WINS]
      let foldA ← val queryA[GEN ^ Q_FOLD]
      let prevA ← val link[GEN ^ 0]
      walkPath walkA runA winsA foldA prevA tieA tabs cap flags pathDepth
      let runB ← B.shifted (← B.addr walkB) 0
      link[GEN ^ 2] := runB
      let winsB ← val queryB[GEN ^ Q_WINS]
      let foldB ← val queryB[GEN ^ Q_FOLD]
      walkPath walkB runB winsB foldB runA tieB tabs cap flags pathDepth
    else
      let link ← val (loopLinks * xi)
      openingQuery cap flags eqw queries link xi tabs nLast 0 base folds leafCells pathDepth

/-- The final level's queries are checks: each one's fold is P_final at its point x, hs its 2^mu coefficients scaled by their basis elements' normalizers (`open_stacked`). -/
guest_fn finalFolds (queries hs nG : Word) (mu : Nat) : Unit := do
  for xq in mul_range 1 nG carrying queries, hs do
    let query ← val (queries * xq)
    -- The unnormalized W_i(x) for i < mu, W_(i+1) = W_i (W_i + W_i(beta_i)).
    let ws ← B.stackBuf YR_LOG_CAP
    ws[0] := query[GEN ^ 0]
    for i in [1:mu] do
      ws[i] := ws[i - 1] * (ws[i - 1] + arrWord VANISH_BY_COLS (mu * (mu + 1) / 2 + i - 1))
    let fold ← val query[GEN ^ Q_FOLD]
    let expected ← novelEval hs ws (2 ^ mu) mu
    assert fold == expected

/-- prod_t (d_t + chain_t) over one query's message-column coordinates, chain_t = W_t(x), x the query position. -/
inline_fn residualQuery (basisChain rowD : Word) (nCols : Nat) : Word := do
  let mut basisChain := basisChain
  let mut prefixEq ← val (rowD[GEN ^ 0] + basisChain)
  for t in [1:nCols] do
    -- subspace-vanishing recurrence for the novel-basis point, a function of n_cols alone
    basisChain ← val (basisChain * (basisChain + arrWord VANISH_BY_COLS (nCols * (nCols + 1) / 2 + t - 1)))
    prefixEq ← val (prefixEq * (rowD[GEN ^ t] + basisChain))
  return prefixEq

/-- A non-final level's residual chains at the terminal point, over n = RES_BATCH b + r queries, batches_g = g^b and rest_g = g^r: RES_BATCH queries an iteration sharing the row's reads and constants, then the r left one at a time. The counts are runtime, so levels of one column shape share this code. Query q is weighted lam^q: each chain runs h <- (h + term_q) * lam_inv, ending at lam^-n * sum_q lam^q term_q. The second chain's term is the query's value, its row's fold, from its cell. -/
guest_fn levelResidual (queries rowD lamInv batchesG restG : Word) (nCols : Nat) : Ex × Ex := do
  let chain ← B.heapBufDyn (← val ((batchesG * restG * GEN) ^ 2))
  chain[GEN ^ 0] := 0
  chain[GEN ^ 1] := 0
  for xr in mul_range 1 batchesG carrying queries, chain, rowD, lamInv do
    let batch ← val (queries * xr ^ RES_BATCH)
    let rec_ ← val (chain * xr * xr)
    let mut h ← val rec_[GEN ^ 0]
    let mut hFold ← val rec_[GEN ^ 1]
    for k in [0:RES_BATCH] do
      h ← val ((h + Ex.act (do residualQuery (← val batch[GEN ^ k]) rowD nCols)) * lamInv)
      hFold ← val ((hFold + batch[GEN ^ (Q_FOLD + k)]) * lamInv)
    rec_[GEN ^ 2] := h
    rec_[GEN ^ 3] := hFold
  let rest ← val (chain * batchesG ^ 2)
  let tail ← val (queries * batchesG ^ RES_BATCH)
  for xq in mul_range 1 restG carrying rest, tail, rowD, lamInv do
    let rq ← val (rest * xq * xq)
    let query ← val (tail * xq)
    rq[GEN ^ 2] := (rq[GEN ^ 0] + Ex.act (do residualQuery (← val query[GEN ^ 0]) rowD nCols)) * lamInv
    rq[GEN ^ 3] := (rq[GEN ^ 1] + query[GEN ^ Q_FOLD]) * lamInv
  let end_ ← val (rest * restG ^ 2)
  return (end_[GEN ^ 0], end_[GEN ^ 1])

/-- prod_t (a_t + b_t chain_t) at the query position x, unfactored, the challenges read at runtime: residual_query's weight for a level with a zero challenge. -/
guest_fn residualQuerySlow (x foldCs tailCs : Word) (prefixLen yrLog vanish : Nat) : Word := do
  let mut chain := x
  let mut prod : FW := 1
  for t in [0:prefixLen] do
    let c ← val foldCs[GEN ^ t]
    prod ← fold (prod * (1 + c + c * arrWord VANISH_INVS_BY_COLS (vanish + t) * chain))
    chain ← val (chain * (chain + arrWord VANISH_BY_COLS (vanish + t)))
  for j in [0:yrLog] do
    let c ← val tailCs[GEN ^ j]
    prod ← fold (prod * (1 + c + c * arrWord VANISH_INVS_BY_COLS (vanish + prefixLen + j) * chain))
    chain ← val (chain * (chain + arrWord VANISH_BY_COLS (vanish + prefixLen + j)))
  prod.val

/-- lam^2 sum_q lam^q (the query's unfactored weight) over the n = RES_BATCH b + r queries, in level_residual's order: RES_BATCH an iteration, then the r left one at a time. Each step carries the sum and lam^(2 + q) in two cells. -/
guest_fn levelResidualSum (queries foldCs tailCs lam batchesG restG : Word) (prefixLen yrLog vanish : Nat) : Ex := do
  let st ← B.heapBufDyn (← val ((batchesG * restG * GEN) ^ 2))
  st[GEN ^ 0] := 0
  st[GEN ^ 1] := lam * lam
  for xr in mul_range 1 batchesG carrying queries, st, foldCs, tailCs, lam do
    let batch ← val (queries * xr ^ RES_BATCH)
    let rec_ ← val (st * xr * xr)
    let mut acc ← val rec_[GEN ^ 0]
    let mut pw ← val rec_[GEN ^ 1]
    for k in [0:RES_BATCH] do
      acc ← val (acc + pw * Ex.act (residualQuerySlow.call prefixLen yrLog vanish batch[GEN ^ k] foldCs tailCs))
      pw ← val (pw * lam)
    rec_[GEN ^ 2] := acc
    rec_[GEN ^ 3] := pw
  let rest ← val (st * batchesG ^ 2)
  let tail ← val (queries * batchesG ^ RES_BATCH)
  for xq in mul_range 1 restG carrying rest, tail, foldCs, tailCs, lam do
    let rq ← val (rest * xq * xq)
    let w ← residualQuerySlow.call prefixLen yrLog vanish tail[xq] foldCs tailCs
    rq[GEN ^ 2] := rq[GEN ^ 0] + rq[GEN ^ 1] * w
    rq[GEN ^ 3] := rq[GEN ^ 1] * lam
  let end_ ← val (rest * restG ^ 2)
  return end_[GEN ^ 0]

/-- On a level with a zero challenge (zero = 1), where b_t = 0 leaves the factored chains nothing to divide by: lam^2 sum_q lam^q (the query's unfactored weight); 0 otherwise. The query count, RES_BATCH b + r with batches_g = g^b and rest_g = g^r, is runtime, so levels of one column shape share this code. -/
guest_fn levelResidualSlow (queries foldCs tailCs lam zero batchesG restG : Word) (prefixLen yrLog vanish : Nat) : Word := do
  let out ← B.stackBuf 1
  vm_if zero == 0 then
    out[0] := zero
  else
    call_into (levelResidualSum prefixLen yrLog vanish) [queries, foldCs, tailCs, lam, batchesG, restG] out[0:1]
  return out[0]

/-- A level's query positions, FIELD_BITS / depth a word: the first word, word0, drawn by the query nonce's permutation, the rest one squeeze each. Row k of sqz is the sponge of the permutation that drew word k - 1; returns the last one. The count of squeezes, squeezes_g = g^count, is runtime, so levels of one path shape share this code. -/
guest_fn levelPositions (word0 fs0 queries tabs squeezesG : Word) (depth capDepth : Nat) : Ex := do
  let sqz ← B.heapBufDyn (← val (squeezesG * GEN))
  sqz[GEN] := fs0
  decodeQueryWindows.call depth capDepth word0 queries tabs
  for xs in mul_range GEN squeezesG carrying sqz, queries, tabs do
    let row ← val (sqz * xs)
    let rowCap ← val row[GEN ^ 0]
    let noRate ← B.stackBuf 8
    let (rowSp, packedWord) ← squeeze rowCap noRate 0
    fsStore ⟨row, 1⟩ 0 1 rowSp
    let queryPtr ← val (xs ^ (FIELD_BITS / depth))
    decodeQueryWindows.call depth capDepth packedWord (queries * queryPtr) tabs
  let last ← val (sqz * squeezesG)
  return last[GEN ^ 0]

/-- A level's Merkle cap, hinted and checked up to its root, and its queries opened and walked into it (`opening_queries`), which leaves every query's fold in its cell: for `level_residual`, or at the final level for `final_folds`. Returns the root and lam^n_queries. At level 0 a leaf image lists its lanes from the top down: the lanes a padding-free commitment leaves out are its LEADING words, whose whole blocks the committer hashes once for all leaves. The flip is a compile-time index. Every opened row folds by the eq table of the level's challenges, at level 0 by the weights `level0Weights` makes of it. -/
guest_fn levelQueries (lam alphas hs queries zeros tabs : Word) (nQueries base folds leafCells depth capDepth mu final : Nat) : Word × Word × Ex := do
  let eqw : Shifted ← if base = 1 then do
      let weights ← B.heapBufDyn (← val (GEN ^ EQW_0))
      level0Weights (Shifted.of alphas) weights
      pure (Shifted.of weights)
    else do
      let eqs ← B.heapBufDyn (← val (GEN ^ (2 ^ (folds + 1) - 2)))
      eqtree (Shifted.of alphas) eqs folds
      pure ⟨eqs, 2 ^ folds - 2⟩
  let cap ← B.heapBufDyn (← val (GEN ^ (4 * 2 ^ capDepth)))
  hint_witness cap[0:4 * 2 ^ capDepth] "merkle_caps"
  let flags ← B.heapBufDyn (← val (GEN ^ (2 ^ (capDepth + 1))))
  hint_witness flags[0:2 ^ (capDepth + 1)] "merkle_cap_active"
  let (root0, root1) ← verifyMerkleCap.call capDepth cap flags
  -- At level 0, two queries an iteration, g when one more leads.
  let (nItersG, oddG) : Ex × Ex := if base = 1 then (GEN ^ (nQueries / 2), GEN ^ (nQueries % 2))
    else (GEN ^ nQueries, 1)
  -- A cap leaf's cells and flag, offset past the levels above it.
  openingQueries.call base folds leafCells (depth - capDepth) (cap * GEN ^ (2 ^ (capDepth + 1)))
    (flags * GEN ^ (2 ^ capDepth)) eqw queries tabs nItersG oddG (GEN ^ (nQueries - 1)) zeros
  if final = 1 then
    finalFolds.call mu queries hs (GEN ^ nQueries)
  return (root0, root1, (lam : Ex) ^ nQueries)

/-- A level's values that its rate sets, as g-powers: where its query positions start, its squeezes, its queries in residual batches and the rest. Bound once, they leave the level's rate dispatches the same runtime arguments in every arm, which fuses them. -/
inline_fn levelRate (ml r : Nat) : Ex × Ex × Ex × Ex := do
  let q := arrInt LIG_QUERIES (ml + r * LIG_RATE_STRIDE)
  return (GEN ^ arrInt LIG_POS_OFF (ml + r * LIG_RATE_STRIDE), GEN ^ arrInt LIG_SQUEEZES (ml + r * LIG_RATE_STRIDE),
    GEN ^ (q / RES_BATCH), GEN ^ (q % RES_BATCH))

/-- Every level's query positions at rate r, as the g-power a HeapBuf takes. -/
inline_fn positionsTotal (mIdx r : Nat) : Ex := do
  return GEN ^ arrInt LIG_POS_TOTAL (mIdx + r * LIG_N_LOG_SIZES)

/-! Both openings scale their final polynomial with `scale_final_msg`: the stacked one in `open_stacked`, a leanPCS one in `lean_pcs_final_folds`. -/
/-- The final polynomial's 2^yr values at `msg` scaled into `hs` by the What_i normalizers of their basis elements, from `vanish` in their table, so that a query evaluates the polynomial at the unnormalized W_i(x). -/
inline_fn scaleFinalMsg (msg hs : Word) (yr vanish : Nat) : Unit := do
  for c in [0:2 ^ yr] do
    let mut sc : FW := 1
    for i in [0:yr] do
      if (c / 2 ^ i) % 2 = 1 then
        sc ← fold (sc * arrWord VANISH_INVS_BY_COLS (vanish + i))
    hs[GEN ^ c] := msg[GEN ^ c] * sc

set_option maxHeartbeats 10000000 in
/-- The stacked WHIR opening, one specialization per committed log-size m_idx, the rate g^rate_sel dispatched per level by a `match` into `level_rate` (query positions' offsets, squeezes, query counts), `level_positions` and `level_queries` (tree and cap depths, query counts), which read the tables a rate changes at `ml + r * LIG_RATE_STRIDE`, and once into `positions_total` (LIG_POS_TOTAL). Every other LIG_* table is read at the size's first-rate row `ml`, which `opening_placeholders` checks does not vary by rate. Only the executed arm pops the opening's hint streams. The opening's scalars (the rounds' coefficients, level roots, OOD values, nonces, the final polynomial, the closing rounds) ride the SHARED stream, walked on in protocol order. A Merkle root is its two halves, exactly the root's two cells.

Returns the closing claim, the point in witness order (and 1 + it), the glued claims' weights at it, and the final polynomial at the closing point. -/
guest_fn openStacked (mIdx : Nat) (rateSel fs0 target commitRoot0 commitRoot1 gTotal cursor tabs gSquares : Word) : Ex × Word × Word × Ex × Word := do
  let nLevels := arrInt LIG_N_LEVELS mIdx
  let last := arrInt LIG_YR_LEVEL mIdx  -- the final level, n_levels - 1
  -- Level 0 commits the lanes holding the g_total = g^placed placed words, n = ceil(placed / L) of the 2^lane_folds, each L = 2^lane_log words, and its leaves lead with the others' zeros (verifier::layout::committed_lanes). n is advice, lanes[0] = g^n, pinned by 0 <= placed + L - 1 - n L and 0 <= n L - placed, each a small g-power. Those two pin only spread = lanes[0]^L, to g^(placed + a) for some 0 <= a < L: g has odd order, so each such power has an L-th root. The range check on the zero lanes, 2^lane_folds - n, is what makes that root g^n, so n L = placed + a. 2^(m - 1) < placed <= 2^m puts the honest zero lanes under ZERO_LANES_CAP.
  let laneFolds := arrInt LIG_FOLDS (mIdx * LIG_MAX_LEVELS)
  let laneLog := LIG_MIN_LOG_SIZE + mIdx - laneFolds
  let laneLen := 2 ^ laneLog
  let gRounded : Shifted := ⟨gTotal, laneLen - 1⟩
  let lanes ← B.stackBuf 1
  B.hintDigitsExp lanes (← B.shifted gTotal (laneLen - 1)) SIZE_BITS 1 (laneFolds + 1) laneLog
  let mut spread := lanes[0]
  for _ in [0:laneLog] do
    spread ← val (spread * spread)
  let rest ← val (gRounded / spread)
  let zeros ← val (GEN ^ LANES_0 / lanes[0])
  assert log zeros < ZERO_LANES_CAP
  let yrLog := arrInt LIG_YR_LOG_LEN mIdx
  let yrLen := arrInt LIG_YR_LEN mIdx
  let nFolds := arrInt LIG_TOTAL_FOLDS mIdx
  -- The final polynomial, read from the stream.
  let finalMsg ← B.heapBufDyn (← val (GEN ^ yrLen))
  -- Each cap root is checked against its transcript-bound level root.
  let levelRoots ← B.heapBufDyn (← val (GEN ^ (2 * nLevels)))
  levelRoots[GEN ^ 0] := commitRoot0
  levelRoots[GEN ^ 1] := commitRoot1
  -- The alphas in round order: the point's fold coordinates, and what the row folds read.
  let foldChallenges ← B.heapBufDyn (← val (GEN ^ nFolds))
  -- Per non-final level: its glued query batch's scalar lam^2 times lam^n (the inverse chains' correction), 1/lam, and its OOD claim's point and scalar lam, at row lvl + 1.
  let levelScales ← B.heapBufDyn (← val (GEN ^ nLevels))
  let levelLamInvs ← B.heapBufDyn (← val (GEN ^ nLevels))
  let oodZ ← B.heapBufDyn (← val (GEN ^ (nLevels * LIG_LOG_MSG_COLS_CAP)))
  let oodScalars ← B.heapBufDyn (← val (GEN ^ nLevels))
  -- A level's query positions, as many as its rate squeezes, start at LIG_POS_OFF. Read from a table, not a `match`: no branch before a `HeapBuf`.
  let posTotals ← B.heapBuf LIG_N_RATES
  for r in [0:LIG_N_RATES] do
    posTotals[GEN ^ r] := (← positionsTotal mIdx r)
  let posTotal ← val posTotals[rateSel]
  let queries ← B.heapBufDyn (← val (posTotal * GEN ^ Q_FOLD))
  -- n's pin, each side a small g-power: a range check's cells would scale with the child.
  assertSmallGPower.call rest gSquares
  assertSmallGPower.call (spread / gTotal) gSquares
  let mut claim := target
  let mut fs : Sponge := .ptr fs0
  let mut cursor : Shifted := Shifted.of cursor
  let rates ← B.stackBuf (4 * LIG_MAX_LEVELS)  -- each level's `level_rate`
  for lvl in [0:nLevels] do
    let ml := mIdx * LIG_MAX_LEVELS + lvl
    let folds := arrInt LIG_FOLDS ml
    let mu := arrInt LIG_LOG_MSG_COLS ml
    let foldsOff := arrInt LIG_FOLDS_OFF ml
    let vanish := mu * (mu + 1) / 2
    -- Arms that are all inlined calls: the Keccak constants are set above them, and each returned value is made, then copied into its target.
    B.keccakConsts true
    vm_match log rateSel into _t = [rates[4 * lvl], rates[4 * lvl + 1], rates[4 * lvl + 2], rates[4 * lvl + 3]] for r < LIG_N_RATES =>
      let (a, b, c, d) ← levelRate ml r
      _t[0] := Ex.act (val a)
      _t[1] := Ex.act (val b)
      _t[2] := Ex.act (val c)
      _t[3] := Ex.act (val d)
    let squeezesG := rates[4 * lvl + 1]
    let lvlQueries ← val (queries * rates[4 * lvl])
    for j in [0:folds] do
      let (fsNext_, cursorNext, claimNext, alpha) ← plainRound.call (Ex.act fs.ptrVal) cursor claim
      fs := .ptr fsNext_
      cursor := Shifted.of cursorNext
      claim := claimNext
      foldChallenges[GEN ^ (foldsOff + j)] := alpha
    let mut word0 : Word := default
    let mut pow0 : Word := default
    let mut oodY : Word := default
    if lvl = last then
      let (w, p, f, c) ← openingMessage.call yrLen 1 (Ex.act fs.ptrVal) cursor finalMsg
      word0 := w
      pow0 := p
      fs := .ptr f
      cursor := Shifted.of c
    else
      -- The next level's root, whose two halves the OOD point's first permutation takes, then the OOD value and the query nonce.
      let rate ← B.stackBuf 8
      let (rootA, c) ← fsNextCell rate 0 cursor
      let (rootB, c) ← fsNextCell rate 1 c
      cursor := c
      levelRoots[GEN ^ (2 * lvl + 2)] := rootA
      levelRoots[GEN ^ (2 * lvl + 3)] := rootB
      let (sp, zFirst) ← squeeze fs rate 2
      let oodRow : Shifted := ⟨oodZ, (lvl + 1) * LIG_LOG_MSG_COLS_CAP⟩
      let sp ← squeezePointFrom.call mu (Ex.act (Sponge.ptrVal (.state sp))) zFirst oodRow
      let rate ← B.stackBuf 8
      let (y, c) ← fsNext rate 0 cursor
      oodY := y
      let sp ← fsAbsorbNonce sp rate 1 (← val c[GEN ^ 0])
      cursor := ⟨c.base, c.exp + 1⟩
      let (w, p) ← challengeLanes sp
      word0 := w
      pow0 := p
      fs := .state sp
    -- The nonce, a raw transport word, is bound by its DS_POW_NONCE absorb above; its permutation draws the first query word, word0.
    grindCheck pow0 (Shifted.of tabs) QUERY_GRIND_BITS
    let nextFs ← vm_dispatch log rateSel with r < LIG_N_RATES => levelPositions (arrInt LIG_TREE_DEPTH (ml + r * LIG_RATE_STRIDE)) (arrInt LIG_CAP_DEPTH (ml + r * LIG_RATE_STRIDE)) (word0, Ex.act fs.ptrVal, lvlQueries, tabs, squeezesG)
    fs := .ptr nextFs
    let mut lam : Ex := 0
    let mut lamInv : Ex := 0
    let mut hs : Ex := 0
    if lvl ≠ last then
      -- The level's batching challenge, the query message's last squeeze.
      let noRate ← B.stackBuf 8
      let (sp, l) ← squeeze fs noRate 0
      lam := l
      lamInv := .w (← val (1 / (l + Ex.act (isZero.call l))))  -- any value at lam = 0, which scales every use
      fs := .state sp
    else
      let h ← B.heapBufDyn (← val (GEN ^ yrLen))
      scaleFinalMsg finalMsg h yrLog vanish
      hs := h
    let fin := (lvl + 1) / (last + 1)  -- 1 at the final level, whose queries are checks
    let (root0, root1, lamPow) ← vm_dispatch log rateSel with r < LIG_N_RATES => levelQueries (arrInt LIG_QUERIES (ml + r * LIG_RATE_STRIDE)) (1 / (lvl + 1)) folds (arrInt LIG_LEAF_CELLS ml) (arrInt LIG_TREE_DEPTH (ml + r * LIG_RATE_STRIDE)) (arrInt LIG_CAP_DEPTH (ml + r * LIG_RATE_STRIDE)) (mu * fin) fin (lam, foldChallenges * GEN ^ foldsOff, hs, lvlQueries, zeros, tabs)
    levelRoots[GEN ^ (2 * lvl)] := root0
    levelRoots[GEN ^ (2 * lvl + 1)] := root1
    if lvl ≠ last then
      -- The OOD claim takes lam, the query batch lam^2 times its own powers of lam. A query's value, its row's fold, enters the claim linearly: the residual pass adds it, scaled by every alpha and tail challenge drawn after this level, the claim's factor from here on.
      oodScalars[GEN ^ (lvl + 1)] := lam
      claim ← val (claim + lam * oodY)
      levelScales[GEN ^ lvl] := lam * lam * lamPow
      levelLamInvs[GEN ^ lvl] := lamInv

  -- ---- the closing sumcheck over the final polynomial ----
  let tailChallenges ← B.heapBufDyn (← val (GEN ^ YR_LOG_CAP))
  for j in [0:yrLog] do
    let (fsNext_, cursorNext, claimNext, tailC) ← plainRound.call (Ex.act fs.ptrVal) cursor claim
    fs := .ptr fsNext_
    cursor := Shifted.of cursorNext
    claim := claimNext
    tailChallenges[GEN ^ j] := tailC
  for j in [yrLog:YR_LOG_CAP] do
    tailChallenges[GEN ^ j] := 0
  let yrAtTail ← foldFinalMsg.call yrLog finalMsg tailChallenges

  -- ---- the same point, indexed by committed-witness coordinate ----
  -- The alphas bind coordinates in ROUND order, and level 0's are the lane fold, binding the witness's TOP k coordinates: lane l of the commitment is the stack block q[l * 2^(mu-k) ...], which is what makes the witness's zero padding whole lanes for the committer to leave out of the encode. Every transparent weight downstream is written in witness coordinates, so rotate the point left by those k rounds here, while the level shape is still compile-time. Padding is zero so shared prefix chains may compute unused entries above m without reading uninitialized cells.
  let foldHead := nFolds - laneFolds
  -- point1 = 1 + point, the form every eq factor reads.
  let point ← B.heapBuf (SIZE_BITS + QKECCAK_SLOT_LOG)
  let point1 ← B.heapBuf (SIZE_BITS + QKECCAK_SLOT_LOG)
  for j in [0:foldHead] do
    point[GEN ^ j] := foldChallenges[GEN ^ (laneFolds + j)]
    point1[GEN ^ j] := 1 + foldChallenges[GEN ^ (laneFolds + j)]
  for j in [0:yrLog] do
    point[GEN ^ (foldHead + j)] := tailChallenges[GEN ^ j]
    point1[GEN ^ (foldHead + j)] := 1 + tailChallenges[GEN ^ j]
  for j in [0:laneFolds] do
    point[GEN ^ (foldHead + yrLog + j)] := foldChallenges[GEN ^ j]
    point1[GEN ^ (foldHead + yrLog + j)] := 1 + foldChallenges[GEN ^ j]
  for j in [nFolds + yrLog:SIZE_BITS + QKECCAK_SLOT_LOG] do
    point[GEN ^ j] := 0
    point1[GEN ^ j] := 1

  -- ---- each non-final level's glued query batch, at the terminal point ----
  -- Every query of a level runs the SAME product shape over its message-column coordinates, the column weight prod_t (1 + c_t (1 + What_t(x))); only the novel-basis chain (the query position's subspace-vanishing walk) differs. Since 1 + c_t * (1 + chain_t * inv_t) == (1 + c_t) + (c_t * inv_t) * chain_t, a coordinate's two coefficients depend on the challenge and the baked vanishing inverse alone, so they hoist out of the query loop (one row a level, alphas then tail coords). Factoring b_t = c_t * inv_t out of every coordinate leaves (a_t / b_t) + chain_t per query, so a query is one add and one multiply a coordinate, and the level's product of the b_t scales its sum once.
  let basisD ← B.heapBufDyn (← val (GEN ^ (nLevels * LIG_LOG_MSG_COLS_CAP)))
  let levelScale ← B.heapBufDyn (← val (GEN ^ nLevels))
  let levelAfter ← B.heapBufDyn (← val (GEN ^ nLevels))  -- the product of the challenges after the level
  for lvl in [0:last] do
    let ml := mIdx * LIG_MAX_LEVELS + lvl
    let prefixLen := arrInt LIG_RESIDUAL_PREFIX_LEN ml
    let foldOff := arrInt LIG_RESIDUAL_FOLD_OFF ml
    let vanish := arrInt LIG_LOG_MSG_COLS ml * (arrInt LIG_LOG_MSG_COLS ml + 1) / 2
    let mut scale ← val levelScales[GEN ^ lvl]
    let mut after : FW := 1
    for t in [0:prefixLen] do
      after ← fold (after * foldChallenges[GEN ^ (foldOff + t)])
    for j in [0:yrLog] do
      after ← fold (after * tailChallenges[GEN ^ j])
    -- On a level with a zero challenge every division takes 1, and the scale, from the true coef_b, is zero: level_residual_slow sums that level.
    let zero ← isZero.call after
    let nonzero ← val (1 + zero)
    for t in [0:prefixLen] do
      let foldC ← val foldChallenges[GEN ^ (foldOff + t)]
      let coefB ← val (foldC * arrWord VANISH_INVS_BY_COLS (vanish + t))
      basisD[GEN ^ (lvl * LIG_LOG_MSG_COLS_CAP + t)] := (1 + foldC) * (1 / (coefB * nonzero + zero))
      scale ← val (scale * coefB)
    for j in [0:yrLog] do
      let tailC ← val tailChallenges[GEN ^ j]
      let coefB ← val (tailC * arrWord VANISH_INVS_BY_COLS (vanish + prefixLen + j))
      basisD[GEN ^ (lvl * LIG_LOG_MSG_COLS_CAP + prefixLen + j)] := (1 + tailC) * (1 / (coefB * nonzero + zero))
      scale ← val (scale * coefB)
    levelScale[GEN ^ lvl] := scale
    levelAfter[GEN ^ lvl] := after
  -- Per level: the glued weights' sum, then the claim's correction.
  let innerChain ← B.heapBufDyn (← val (GEN ^ (2 * nLevels)))
  innerChain[GEN ^ 0] := 0
  innerChain[GEN ^ 1] := claim
  for lvl in [0:last] do
    let ml := mIdx * LIG_MAX_LEVELS + lvl
    let nCols := arrInt LIG_LOG_MSG_COLS ml
    -- level_scales carries the lam^(n + 2) that the chains' 1/lam steps leave out.
    let lvlQueries ← val (queries * rates[4 * lvl])
    let (h, hFold) ← levelResidual.call nCols lvlQueries (basisD * GEN ^ (lvl * LIG_LOG_MSG_COLS_CAP))
      levelLamInvs[GEN ^ lvl] rates[4 * lvl + 2] rates[4 * lvl + 3]
    -- accumulate lam^(n+2) * prod_t b_t * (the level's residual chain), or on a level with a zero challenge its slow sum, into the total, and lam^(n+2) * (the challenges after the level) * (its chain of row folds) into the claim
    let zero ← isZero.call levelAfter[GEN ^ lvl]
    let slow ← levelResidualSlow.call (arrInt LIG_RESIDUAL_PREFIX_LEN ml) yrLog (nCols * (nCols + 1) / 2)
      lvlQueries (foldChallenges * GEN ^ arrInt LIG_RESIDUAL_FOLD_OFF ml) tailChallenges
      oodScalars[GEN ^ (lvl + 1)] zero rates[4 * lvl + 2] rates[4 * lvl + 3]
    let acc : Shifted := ⟨innerChain, 2 * lvl⟩
    acc[GEN ^ 2] := acc[GEN ^ 0] + levelScale[GEN ^ lvl] * h + slow
    acc[GEN ^ 3] := acc[GEN ^ 1] + levelScales[GEN ^ lvl] * levelAfter[GEN ^ lvl] * hFold

  -- The OOD claims' eq weights at the same terminal point, each glued with its level's lam.
  let mut oodInner : FW := 0
  for oodLvl in [1:nLevels] do
    let ml := mIdx * LIG_MAX_LEVELS + oodLvl
    let zFolded := arrInt LIG_LOG_MSG_COLS (ml - 1) - yrLog
    let risStart := arrInt LIG_FOLDS_OFF ml
    let oz : Shifted := ⟨oodZ, oodLvl * LIG_LOG_MSG_COLS_CAP⟩
    let mut scalar ← val oodScalars[GEN ^ oodLvl]
    for t in [0:zFolded] do
      scalar ← val (scalar * (1 + oz[GEN ^ t] + foldChallenges[GEN ^ (risStart + t)]))
    for t in [0:yrLog] do
      scalar ← val (scalar * (1 + oz[GEN ^ (zFolded + t)] + tailChallenges[GEN ^ t]))
    oodInner ← fold (oodInner + scalar)
  let total : Shifted := ⟨innerChain, 2 * last⟩
  return (total[GEN ^ 1], point, point1, total[GEN ^ 0] + oodInner, yrAtTail)

end
end LeanVM.Guest.Program
