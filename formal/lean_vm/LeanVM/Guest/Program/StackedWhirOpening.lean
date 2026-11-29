/-
  LeanVM.Guest.Program.StackedWhirOpening

  The guest's section "the stacked WHIR opening".
-/

module

public import LeanVM.Guest.Program.MerklePaths

/-!
# The stacked WHIR opening

A level's rounds fold its lanes by the affine combiner G + (alpha + beta X) F of [CWYZ26], the claim carried by four scalars a round and the weight folded at alpha, so the alphas are the weight's point (verifier::whir::verify_whir). A non-final level then commits the folded lane's low part, sends its high part, and glues its OOD claim and its queries, each opened row folded as the lanes were and corrected by the high part. The final level sends the whole folded lane, checks the queries against it, and closes with a sumcheck over the low part.
-/

namespace LeanVM.Guest.Program

open LeanVM.Parameters LeanVM.Core LeanVM.Dsl

@[expose] public section

/-- One fold round: the four scalars [u0, w, c0, c1], grind, then alpha, beta. The row folds read alpha, beta at coefs[0..2]; alpha is also the point's coordinate. Takes the sponge's capacity fs0..fs4 and the claim; returns the sponge, the cursor and the folded claim. -/
inline_fn openingRound (fs0 fs1 fs2 fs3 fs4 : Word) (cursor : Shifted) (claim tabs : Word) (alphas coefs : Shifted) : List V × Shifted × Word := do
  let sp ← fsCap fs0 fs1 fs2 fs3 fs4
  let msg ← B.stackBuf 8
  let (u0, cursor) ← fsNext msg 0 cursor
  let (w, cursor) ← fsNext msg 1 cursor
  let (c0, cursor) ← fsNext msg 2 cursor
  let (c1, cursor) ← fsNext msg 3 cursor
  let (sp, alpha, cursor) ← fsGrindSqueeze sp msg 4 cursor (Shifted.of tabs) FOLD_GRIND_BITS
  let rate ← B.stackBuf 8
  let (sp, beta) ← squeeze sp rate 0
  alphas[GEN ^ 0] := alpha
  coefs[GEN ^ 0] := alpha
  coefs[GEN ^ 1] := beta
  -- u0 + alpha (u0 + claim) + alpha^2 w + beta c0 + alpha beta (c0 + c1)
  let out ← val (u0 + beta * c0 + alpha * (u0 + claim + alpha * w + beta * (c0 + c1)))
  return (sp, cursor, out)

/-- n stream words into out, then, with `nonce`, a grinding nonce, then the permutation the next challenge comes from. Returns that output's first cell (the challenge), its second (where the proof of work is), its capacity and the cursor. -/
guest_fn openingMessage (n nonce : Nat) (fs0 fs1 fs2 fs3 fs4 : Word) (cursor : Shifted) (out : Word) : Word × Word × Word × Word × Word × Word × Word × Ex := do
  let mut cursor := cursor
  let mut sp ← fsCap fs0 fs1 fs2 fs3 fs4
  let mut rate ← B.stackBuf 8
  for pos in [0:n] do
    -- Four scalars fill the rate: a permutation takes them before the next one.
    if pos % 4 = 0 ∧ pos ≠ 0 then
      sp ← fsPerm sp rate 4
      rate ← B.stackBuf 8
    let (value, next) ← fsNext rate (pos % 4) cursor
    cursor := next
    out[GEN ^ pos] := value
  if nonce = 1 then
    if n % 4 = 0 ∧ n ≠ 0 then
      sp ← fsPerm sp rate 4
      rate ← B.stackBuf 8
    sp ← fsAbsorbNonce sp rate (n % 4) (← val cursor[GEN ^ 0])
    cursor := ⟨cursor.base, cursor.exp + 1⟩
  else if n = 0 then
    sp ← fsPerm sp rate 0
  else
    sp ← fsPerm sp rate ((n + 3) % 4 + 1)
  return (sp[0], sp[1], sp[8], sp[9], sp[10], sp[11], sp[12], cursor)

/-- n challenges whose first, `first`, a permutation already drew, the sponge its capacity fs0..fs4: the other n - 1 are fresh squeezes, written to `point`. Returns the capacity after them. -/
guest_fn squeezePointFrom (n : Nat) (fs0 fs1 fs2 fs3 fs4 first point : Word) : Word × Word × Word × Word × Word := do
  point[GEN ^ 0] := first
  let sp ← fsCap fs0 fs1 fs2 fs3 fs4
  let out ← if n < 2 then pure sp else do
    let noRate ← B.stackBuf 8
    let mut sp := sp
    for x in [1:n] do
      let (next, r) ← squeeze sp noRate 0
      sp := next
      point[GEN ^ x] := r
    let cap ← B.stackBuf 5
    for i in [0:5] do
      cap[i] := sp[8 + i]
    pure cap
  return (out[0], out[1], out[2], out[3], out[4])

/-- One round of the closing sumcheck: h(0) + h(1) == claim fixes h's linear coefficient, so c0 and c2 are sent and h(r) = c0 + r (claim + (1 + r) c2). Then the round's grind. Returns the sponge's capacity, the cursor, the next claim h(r) and the challenge r. -/
guest_fn openingTailRound (fs0 fs1 fs2 fs3 fs4 : Word) (cursor : Shifted) (claim tabs : Word) : Word × Word × Word × Word × Word × Ex × Ex × Word := do
  let sp ← fsCap fs0 fs1 fs2 fs3 fs4
  let rate ← B.stackBuf 8
  let (c0, cursor) ← fsNext rate 0 cursor
  let (c2, cursor) ← fsNext rate 1 cursor
  let (sp, r, cursor) ← fsGrindSqueeze sp rate 2 cursor (Shifted.of tabs) ROUND2_GRIND_BITS
  return (sp[8], sp[9], sp[10], sp[11], sp[12], cursor, c0 + r * (claim + (1 + r) * c2), r)

/-- Levels lvl0..lvl0+width of a Merkle path, whose order bits are k's: each hashes the running node with its hinted sibling, on the side the bit names. The top node goes to `dsts`. -/
inline_fn walkWindow (n0 n1 : Word) (path : List V) (lvl0 width k : Nat) (dsts : List V) : Unit := do
  let mut n0 := n0
  let mut n1 := n1
  for r in [0:width] do
    let lvl := lvl0 + r
    let nxt ← B.stackBuf 2
    if k / 2 ^ r % 2 = 0 then
      keccak [n0, n1] path[2 * lvl:2 * lvl + 2] nxt
    else
      keccak path[2 * lvl:2 * lvl + 2] [n0, n1] nxt
    n0 := nxt[0]
    n1 := nxt[1]
  dsts[0] := n0
  dsts[1] := n1

/-- The path, a window of QW levels a dispatch (`decode_query_windows`): each arm knows its levels' order bits, so it hashes the running node against its hinted sibling. Sized to the depth, a multiple of QW but where the depth caps the cap. The reached cap leaf is written where the hinted cap already is, which asserts it, and its parent flagged. -/
inline_fn walkPath (n0 n1 wins cap flags : Word) (pathDepth : Nat) : Unit := do
  let mut n0 := n0
  let mut n1 := n1
  -- Advice: the siblings, two cells a level; a depth other than 6, 12, 18, 24 takes the cap's run.
  let path ← B.stackBuf (if pathDepth ∈ [6, 12, 18, 24] then 2 * pathDepth else LIG_PATH_CAP)
  hint_witness path[0:2 * pathDepth] "merkle_children"
  let nWins := (pathDepth + QW - 1) / QW
  for i in [0:nWins] do
    let width := if i + 1 = nWins then pathDepth - QW * i else QW  -- the last window takes what is left
    let w ← val wins[GEN ^ i]
    vm_match log w into node = [_, _] for bits < 2 ^ width =>
      walkWindow n0 n1 path (QW * i) width bits node
    n0 := node[0]
    n1 := node[1]
  -- The reached cap leaf is node 2*parent + bit at cells 2*node, 2*node + 1, where parent = 2^(cap_depth-1) + q: the child bit and q are the last two windows, g^bit and g^q, the constant parts folded into `cap` and `flags` by `level_queries`, so one copy serves every cap depth. Every cap is at least two levels deep (`decode_query_windows` gives q cap_depth - 1 bits).
  let wb ← val wins[GEN ^ nWins]
  let q ← val wins[GEN ^ (nWins + 1)]
  let flagsQ ← val (flags * q)
  flagsQ[GEN ^ 0] := 1  -- the cap check propagates this obligation to the root
  let q2 ← val (q * q)
  let leaf ← val (cap * q2 * q2 * (wb * wb))
  leaf[GEN ^ 0] := n0
  leaf[GEN ^ 1] := n1

/-- sum_(c < n) coefs[c] prod_(i: c_i = 1) ws[i], the novel basis at a point whose What_i normalizers the coefficients already carry: folded the lowest bit first, out[m] = in[2m] + ws[i] in[2m + 1], level i of `buf` at 2^(nbits+1) - 2^(nbits+1-i). -/
inline_fn novelEval (coefs : Word) (ws : List V) (n nbits : Nat) : Word := do
  -- The levels take 2^(nbits+1) - 2 cells: 16 up to 3 bits, 128 from 6 on.
  let buf ← B.stackBuf (2 ^ (min (max nbits 3) 6 + 1))
  if nbits = 0 then
    return ← val coefs[GEN ^ 0]
  for i in [0:nbits] do
    let nIn := (n + 2 ^ i - 1) / 2 ^ i  -- level i's inputs
    let here := 2 ^ (nbits + 1) - 2 ^ (nbits + 1 - i)
    let src := 2 ^ (nbits + 1) - 2 ^ (nbits + 2 - i)  -- level i - 1, read from level 1 on
    for m in [0:(nIn + 1) / 2] do
      let lo ← if i = 0 then val coefs[GEN ^ (2 * m)] else pure buf[src + 2 * m]
      if 2 * m + 1 < nIn then
        let hi ← if i = 0 then val coefs[GEN ^ (2 * m + 1)] else pure buf[src + 2 * m + 1]
        buf[here + m] := lo + ws[i] * hi
      else
        buf[here + m] := lo
  return buf[2 ^ (nbits + 1) - 4]

/-- One query: hash the hinted row up its Merkle path into the shared cap, then fold it at its point x round by round as the prover folded the lanes. A row is one hinted word a lane: a K lane at level 0, whose leaf image lists the lanes from the top down, an E word deeper, which is already the leaf's cell. At a non-final level the fold is returned (its high part's share is taken out in open_stacked's residual pass); at the final level it must be P_final(x), and 0 is returned. -/
inline_fn openingQuery (cap flags coefs hs x wins : Word) (base folds leafCells pathDepth mu vanish nHs hsBits final : Nat) : FW := do
  let interleave := 2 ^ folds
  -- 16 cells up to 4 folds, else the cap
  let rowCells := if folds < 5 then 16 else LIG_ROW_CAP
  let row ← B.stackBuf rowCells
  let acc ← B.stackBuf rowCells
  hint_witness row[0:interleave] "merkle_leaf_rows"
  let leafHashState ← B.stackBuf 2
  if base = 1 then
    -- Packing proves each hinted lane is in K before hashing or folding it.
    let packedRow ← B.stackBuf LIG_PACKED_ROW_CAP
    for jb in [0:interleave / 2] do
      pack64x2 row[2 * jb] row[2 * jb + 1] packedRow[jb:jb + 1]
    keccak_cells packedRow[0:leafCells] leafHashState
  else
    keccak_cells row[0:leafCells] leafHashState
  walkPath leafHashState[0] leafHashState[1] wins cap flags pathDepth
  -- Round j takes the lane pairs (F, G) to G + t F, t = alpha + beta x.
  for j in [0:folds] do
    let t ← val (coefs[GEN ^ (2 * j)] + coefs[GEN ^ (2 * j + 1)] * x)
    let nOut := 2 ^ (folds - 1 - j)
    let src := interleave - 4 * nOut  -- round j - 1's output, from round 1 on
    for m in [0:nOut] do
      if j = 0 then
        if base = 1 then
          acc[m] := row[interleave - 2 - 2 * m] + t * row[interleave - 1 - 2 * m]
        else
          acc[m] := row[2 * m + 1] + t * row[2 * m]
      else
        acc[interleave - 2 * nOut + m] := acc[src + 2 * m + 1] + t * acc[src + 2 * m]
  let value := acc[interleave - 2]
  if final = 1 then
    -- The unnormalized W_i(x) for i <= mu, W_(i+1) = W_i (W_i + W_i(beta_i)).
    let ws ← B.stackBuf 6
    ws[0] := x
    for i in [1:mu + 1] do
      ws[i] := ws[i - 1] * (ws[i - 1] + arrWord VANISH_BY_COLS (vanish + i - 1))
    let expected ← novelEval hs ws nHs hsBits
    assert value == expected
    return 0
  return value

/-- Specialize by row and path shape so opening configurations share query code. Base-field rows (level 0) run two queries an iteration, sharing the loop overhead and the challenge reads; an odd count, odd_g = g, runs its first query alone, ahead of the pairs, the parity runtime so both share this code. Extension rows run one query an iteration, odd_g = 1. Query k is weighted lam^k: the chain runs h <- (h + v_k) / lam, ending at sum_k lam^(k - n) v_k, which the caller scales by lam^n. The final level's queries are checks, with nothing to sum. -/
guest_fn openingQueries (base folds leafCells pathDepth mu vanish nHs hsBits final : Nat) (cap flags lamInv coefs hs positions queryWinPtrs nItersG oddG : Word) : Ex := do
  let chain ← B.heapBufDyn (← val (nItersG * GEN))
  -- The loop's positions and window pointers, past a base row's odd first query: one pair, so an iteration carries no pointer it does not read.
  let (loopPos, loopWins) ← if base = 1 then
      vm_if oddG == 1 then
        chain[GEN ^ 0] := 0
      else
        let first ← openingQuery cap flags coefs hs (← val positions[GEN ^ 0]) (← val queryWinPtrs[GEN ^ 0]) base folds leafCells pathDepth mu vanish nHs hsBits final
        chain[GEN ^ 0] := first * lamInv
      pure (← val (positions * oddG), ← val (queryWinPtrs * oddG))
    else
      chain[GEN ^ 0] := 0
      pure (positions, queryWinPtrs)
  for xi in mul_range 1 nItersG carrying loopPos, loopWins, cap, flags, coefs, hs, chain, lamInv do
    if base = 1 then
      let sq ← val (xi * xi)
      let pairPos ← val (loopPos * sq)
      let pairWins ← val (loopWins * sq)
      let d0 ← openingQuery cap flags coefs hs (← val pairPos[GEN ^ 0]) (← val pairWins[GEN ^ 0]) base folds leafCells pathDepth mu vanish nHs hsBits final
      let d1 ← openingQuery cap flags coefs hs (← val pairPos[GEN ^ 1]) (← val pairWins[GEN ^ 1]) base folds leafCells pathDepth mu vanish nHs hsBits final
      if final = 0 then
        let h ← val (((chain[xi] + d0) * lamInv + d1) * lamInv)
        chain[GEN * xi] := h
    else
      let d ← openingQuery cap flags coefs hs (← val loopPos[xi]) (← val loopWins[xi]) base folds leafCells pathDepth mu vanish nHs hsBits final
      if final = 0 then
        let h ← val ((chain[xi] + d) * lamInv)
        chain[GEN * xi] := h
  if final = 0 then
    return (← val chain[nItersG])
  return 0

/-- prod_t (d_t + chain_t) over one query's message-column coordinates, chain_t = W_t(x), x the query position; then the high part's share of the query's fold, What_mu(x) sum_j p_(2^mu + j) X_j(x), its normalizers in hs. Returns both. -/
inline_fn residualQuery (basisChain rowD hs : Word) (nCols nHs hsBits : Nat) : Word × Word := do
  let ws ← B.stackBuf HIGH_BITS_CAP
  ws[0] := basisChain
  let mut prefixEq ← val (rowD[GEN ^ 0] + basisChain)
  let mut basisChain := basisChain
  for t in [1:nCols + 1] do
    -- subspace-vanishing recurrence for the novel-basis point, a function of n_cols alone
    let vanishing := arrWord VANISH_BY_COLS (nCols * (nCols + 1) / 2 + t - 1)
    if t < HIGH_BITS_CAP then
      ws[t] := basisChain * (basisChain + vanishing)
      basisChain := ws[t]
    else
      basisChain ← val (basisChain * (basisChain + vanishing))
    if t ≠ nCols then
      prefixEq ← val (prefixEq * (rowD[GEN ^ t] + basisChain))
  let high ← novelEval hs ws nHs hsBits
  return (prefixEq, ← val (basisChain * high))

/-- A non-final level's residual chains at the terminal point, over n = RES_BATCH b + r queries, batches_g = g^b and rest_g = g^r: RES_BATCH queries an iteration sharing the row's reads and constants, then the r left one at a time. The counts are runtime, so levels of one column shape share this code. Query q is weighted lam^q: each chain runs h <- (h + term_q) * lam_inv, ending at lam^-n * sum_q lam^q term_q. Returns the eq chain and the high chain. -/
guest_fn levelResidual (nCols nHs hsBits : Nat) (positions rowD hs lamInv batchesG restG : Word) : Ex × Ex := do
  -- Record k of the chain holds both chains after k steps.
  let chain ← B.heapBufDyn (← val ((batchesG * restG * GEN) ^ 2))
  chain[GEN ^ 0] := 0
  chain[GEN ^ 1] := 0
  for xr in mul_range 1 batchesG carrying positions, chain, rowD, hs, lamInv do
    let batch ← val (positions * xr ^ RES_BATCH)
    let record ← val (chain * xr * xr)
    let mut h ← val record[GEN ^ 0]
    let mut hHigh ← val record[GEN ^ 1]
    for k in [0:RES_BATCH] do
      let (eqQ, highQ) ← residualQuery (← val batch[GEN ^ k]) rowD hs nCols nHs hsBits
      h ← val ((h + eqQ) * lamInv)
      hHigh ← val ((hHigh + highQ) * lamInv)
    record[GEN ^ 2] := h
    record[GEN ^ 3] := hHigh
  let rest ← val (chain * batchesG ^ 2)
  let tail ← val (positions * batchesG ^ RES_BATCH)
  for xq in mul_range 1 restG carrying rest, tail, rowD, hs, lamInv do
    let rq ← val (rest * xq * xq)
    let (eqQ, highQ) ← residualQuery (← val tail[xq]) rowD hs nCols nHs hsBits
    rq[GEN ^ 2] := (rq[GEN ^ 0] + eqQ) * lamInv
    rq[GEN ^ 3] := (rq[GEN ^ 1] + highQ) * lamInv
  let last ← val (rest * restG ^ 2)
  return (last[GEN ^ 0], last[GEN ^ 1])

/-- prod_t (a_t + b_t chain_t) at the query position x, unfactored, the challenges read at runtime: residual_query's weight for a level with a zero challenge. -/
guest_fn residualQuerySlow (prefixLen yrLog vanish : Nat) (x foldCs tailCs : Word) : Ex := do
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
  return prod

/-- lam^2 sum_q lam^q (the query's unfactored weight), over g^n_queries queries. -/
guest_fn levelResidualSum (nQueries prefixLen yrLog vanish : Nat) (positions foldCs tailCs lam : Word) : Ex := do
  -- sums[q] and powers[q] = lam^(q + 2) after q queries.
  let sums ← B.heapBufDyn (← val (GEN ^ (nQueries + 1)))
  let powers ← B.heapBufDyn (← val (GEN ^ (nQueries + 1)))
  sums[GEN ^ 0] := 0
  powers[GEN ^ 0] := lam * lam
  for xq in mul_range 1 (val (GEN ^ nQueries)) carrying sums, powers, positions, foldCs, tailCs, lam do
    let sum ← val (sums[xq] + powers[xq] * residualQuerySlow.call prefixLen yrLog vanish positions[xq] foldCs tailCs)
    sums[xq * GEN] := sum
    let power ← val (powers[xq] * lam)
    powers[xq * GEN] := power
  return sums[GEN ^ nQueries]

/-- On a level with a zero challenge (zero = 1), where b_t = 0 leaves the factored chains nothing to divide by: lam^2 sum_q lam^q (the query's unfactored weight); 0 otherwise. -/
guest_fn levelResidualSlow (nQueries prefixLen yrLog vanish : Nat) (positions foldCs tailCs lam zero : Word) : Word := do
  let out ← B.stackBuf 1
  vm_if zero == 0 then
    out[0] := zero
  else
    call_into (levelResidualSum nQueries prefixLen yrLog vanish) [positions, foldCs, tailCs, lam] out
  return out[0]

/-- A level's query positions, FIELD_BITS // depth a word: the first word, word0, drawn by the query nonce's permutation, the rest one squeeze each. Row k of sqz is the capacity of the permutation that drew word k - 1, row 1 the capacity fs0..fs4 the caller hands in; returns the last one. The count of squeezes, squeezes_g = g^count, is runtime, so levels of one path shape share this code. -/
guest_fn levelPositions (depth capDepth : Nat) (word0 fs0 fs1 fs2 fs3 fs4 positions winPtrs tabs squeezesG : Word) : Word × Word × Word × Word × Word := do
  let sqz ← B.heapBufDyn (← val ((squeezesG * GEN) ^ FS_CELLS))
  for (f, j) in [fs0, fs1, fs2, fs3, fs4].zipIdx do
    sqz[GEN ^ (FS_CELLS + j)] := f
  call (decodeQueryWindows depth capDepth) [word0, positions, winPtrs, tabs]
  for xs in mul_range GEN squeezesG carrying sqz, positions, winPtrs, tabs do
    let row ← val (sqz * xs ^ FS_CELLS)
    let rowCap ← fsLoad row 0 1
    let noRate ← B.stackBuf 8
    let (rowSp, packedWord) ← squeeze rowCap noRate 0
    fsStore ⟨row, FS_CELLS⟩ 0 1 rowSp
    let queryPtr ← val (xs ^ (FIELD_BITS / depth))
    call (decodeQueryWindows depth capDepth) [packedWord, positions * queryPtr, winPtrs * queryPtr, tabs]
  let sp ← fsLoad (← val (sqz * squeezesG ^ FS_CELLS)) 0 1
  return (sp[0], sp[1], sp[2], sp[3], sp[4])

/-- A level's Merkle cap, hinted and checked up to its root, and the level's query batch walked into it. Returns the root, the batch's sum, and lam^n_queries. At level 0 a leaf image lists its lanes from the top down: the lanes a padding-free commitment leaves out are its LEADING words, whose whole blocks the committer hashes once for all leaves. The flip is a compile-time index. -/
guest_fn levelQueries (nQueries base folds leafCells depth capDepth mu nHs hsBits final : Nat) (lam lamInv coefs hs positions winPtrs : Word) : Word × Word × Word × Ex := do
  -- Advice: the cap's nodes and its active flags, checked by `verify_merkle_cap` and by the queries that reach them.
  let cap ← B.heapBufDyn (← val (GEN ^ (4 * 2 ^ capDepth)))
  hint_witness cap[0:4 * 2 ^ capDepth] "merkle_caps"
  let flags ← B.heapBufDyn (← val (GEN ^ (2 ^ capDepth)))
  hint_witness flags[0:2 ^ capDepth] "merkle_cap_active"
  let (root0, root1) ← verifyMerkleCap.call capDepth cap flags
  -- Base rows run their queries in pairs, an odd one first.
  let (pairs, odd) := if base = 1 then (nQueries / 2, nQueries % 2) else (nQueries, 0)
  -- The cap leaf and flag a query reaches, offset past the levels above it.
  let batched ← openingQueries.call base folds leafCells (depth - capDepth) mu (mu * (mu + 1) / 2) nHs hsBits final (cap * GEN ^ (2 ^ (capDepth + 1))) (flags * GEN ^ (2 ^ (capDepth - 1))) lamInv coefs hs positions winPtrs (GEN ^ pairs) (GEN ^ odd)
  return (root0, root1, batched, lam ^ nQueries)

/-- A level's values that its rate sets, as g-powers: where its query positions start, its squeezes, its queries in residual batches and the rest, into `dsts`. Bound once, they leave the level's rate dispatches the same runtime arguments in every arm, which fuses them. -/
inline_fn levelRate (ml r : Nat) (dsts : List V) : Unit := do
  let row := ml + r * LIG_RATE_STRIDE
  let q := arrInt LIG_QUERIES row
  let posOff ← val (GEN ^ (arrInt LIG_POS_OFF row))
  dsts[0] := posOff
  let squeezes ← val (GEN ^ (arrInt LIG_SQUEEZES row))
  dsts[1] := squeezes
  let batches ← val (GEN ^ (q / RES_BATCH))
  dsts[2] := batches
  let rest ← val (GEN ^ (q % RES_BATCH))
  dsts[3] := rest

/-- Every level's query positions at rate r, as the g-power a HeapBuf takes. -/
inline_fn positionsTotal (mIdx r : Nat) : Ex := do
  return GEN ^ (arrInt LIG_POS_TOTAL (mIdx + r * LIG_N_LOG_SIZES))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- The stacked WHIR opening, one specialization per committed log-size m_idx, the rate g^rate_sel dispatched per level by a `match` into `level_rate` (query positions' offsets, squeezes, query counts), `level_positions` and `level_queries` (tree and cap depths, query counts), which read the tables a rate changes at `ml + r * LIG_RATE_STRIDE`, and once into `positions_total` (LIG_POS_TOTAL). Every other LIG_* table is read at the size's first-rate row `ml`, which `opening_placeholders` checks does not vary by rate. Only the executed arm pops the opening's hint streams. The opening's scalars (round tables, level roots, high parts, OOD values, nonces, the final lane, the closing rounds) ride the SHARED stream, walked on in protocol order. A Merkle root is its two F128 scalars, exactly the root's two cells.

Takes the rate selector, the sponge's capacity fs0..fs4, the claim to open (`target`), the commitment's root and the stream cursor. Returns the closing claim, the point in witness order (and 1 + it), the glued claims' weights at it, and the final lane's low part at the closing point.
-/
guest_fn openStacked (mIdx : Nat) (rateSel fs0 fs1 fs2 fs3 fs4 target commitRoot0 commitRoot1 : Word) (cursor : Shifted) (tabs : Word) : Ex × Word × Word × Ex × Word := do
  let mut fs0 := fs0
  let mut fs1 := fs1
  let mut fs2 := fs2
  let mut fs3 := fs3
  let mut fs4 := fs4
  let mut cursor := cursor
  let nLevels := arrInt LIG_N_LEVELS mIdx
  let last := arrInt LIG_YR_LEVEL mIdx  -- the final level, n_levels - 1
  let yrLog := arrInt LIG_YR_LOG_LEN mIdx
  let yrLen := arrInt LIG_YR_LEN mIdx
  let nFolds := arrInt LIG_TOTAL_FOLDS mIdx
  -- The final lane, its low part then its high part, read from the stream.
  let finalMsg ← B.heapBufDyn (← val (GEN ^ (yrLen + arrInt LIG_FOLDS (mIdx * LIG_MAX_LEVELS + last))))
  -- Each cap root is checked against its transcript-bound level root.
  let levelRoots ← B.heapBufDyn (← val (GEN ^ (2 * nLevels)))
  levelRoots[GEN ^ 0] := commitRoot0
  levelRoots[GEN ^ 1] := commitRoot1
  -- The alphas in round order, the point's fold coordinates, and each round's alpha, beta for the row folds.
  let foldChallenges ← B.heapBufDyn (← val (GEN ^ nFolds))
  let roundCoefs ← B.heapBufDyn (← val (GEN ^ (2 * nFolds)))
  -- Per non-final level: its glued query batch's scalar lam^2 times lam^n (the inverse chains' correction), 1/lam, and its OOD claim's point and scalar lam, at row lvl + 1.
  let levelScales ← B.heapBufDyn (← val (GEN ^ nLevels))
  let levelLamInvs ← B.heapBufDyn (← val (GEN ^ nLevels))
  let levelHs ← B.heapBufDyn (← val (GEN ^ (nLevels * 2 ^ HIGH_BITS_CAP)))  -- each high part, normalizers in
  let oodZ ← B.heapBufDyn (← val (GEN ^ (nLevels * LIG_LOG_MSG_COLS_CAP)))
  let oodScalars ← B.heapBufDyn (← val (GEN ^ nLevels))
  -- A level's query positions, as many as its rate squeezes, start at LIG_POS_OFF. Read from a table, not a `match`: no branch before a `HeapBuf`.
  let posTotals ← B.heapBuf LIG_N_RATES
  for r in [0:LIG_N_RATES] do
    posTotals[GEN ^ r] := (← positionsTotal mIdx r)
  let posTotal ← val posTotals[rateSel]
  let queryPositions ← B.heapBufDyn posTotal
  let queryWinPtrs ← B.heapBufDyn posTotal
  let mut claim := target
  let rates ← B.stackBuf (4 * LIG_MAX_LEVELS)  -- each level's `level_rate`
  for lvl in [0:nLevels] do
    let ml := mIdx * LIG_MAX_LEVELS + lvl
    let atRate := fun r => ml + r * LIG_RATE_STRIDE  -- the row of a table the rate changes
    let folds := arrInt LIG_FOLDS ml
    let mu := arrInt LIG_LOG_MSG_COLS ml
    let foldsOff := arrInt LIG_FOLDS_OFF ml
    let vanish := mu * (mu + 1) / 2
    -- The level's rate values (`level_rate`) into its four cells of `rates`. The Keccak constants are set before the arms, which do not hash: `vm_match` sets them only before arms that hash, so this `match` is written with the builder.
    let levelRates ← B.targets ((rates[4 * lvl:4 * lvl + 4]).map some)
    Keccak.inlineArms
    discard <| B.matchArms rateSel ((List.range LIG_N_RATES).map fun r => levelRate ml r levelRates)
    let squeezesG := levelRates[1]
    let levelPos ← val (queryPositions * levelRates[0])
    let levelWins ← val (queryWinPtrs * levelRates[0])
    for j in [0:folds] do
      let (sp, next, nextClaim) ← openingRound fs0 fs1 fs2 fs3 fs4 cursor claim tabs ⟨foldChallenges, foldsOff + j⟩ ⟨roundCoefs, 2 * (foldsOff + j)⟩
      (fs0, fs1, fs2, fs3, fs4) := (sp[8], sp[9], sp[10], sp[11], sp[12])
      cursor := next
      claim := nextClaim
    -- The level's message and its nonce, whose permutation draws the message's challenge: at the final level the whole folded lane, the challenge the first query word; else the next level's root and this level's high part, the challenge the OOD point's first coordinate.
    let msg ← if lvl = last then pure finalMsg else B.heapBufDyn (← val (GEN ^ (2 + folds)))
    let msgLen := if lvl = last then yrLen + folds else 2 + folds
    let (first, work, f0, f1, f2, f3, f4, next) ← openingMessage.call msgLen 1 fs0 fs1 fs2 fs3 fs4 cursor msg
    (fs0, fs1, fs2, fs3, fs4) := (f0, f1, f2, f3, f4)
    cursor := Shifted.of next
    -- word0 is the first query word, pow0 the query nonce's proof of work.
    let (word0, pow0, oodY) ← if lvl = last then
        pure (first, work, (default : Word))  -- no OOD claim at the final level
      else
        grindCheck work (Shifted.of tabs) OOD_GRIND_BITS
        levelRoots[GEN ^ (2 * lvl + 2)] := msg[GEN ^ 0]
        levelRoots[GEN ^ (2 * lvl + 3)] := msg[GEN ^ 1]
        (fs0, fs1, fs2, fs3, fs4) ← squeezePointFrom.call mu fs0 fs1 fs2 fs3 fs4 first (⟨oodZ, (lvl + 1) * LIG_LOG_MSG_COLS_CAP⟩ : Shifted)
        -- The OOD value, then the query nonce.
        let sp ← fsCap fs0 fs1 fs2 fs3 fs4
        let rate ← B.stackBuf 8
        let (oodY, next) ← fsNext rate 0 cursor
        let sp ← fsAbsorbNonce sp rate 1 (← val next[GEN ^ 0])
        cursor := ⟨next.base, next.exp + 1⟩
        (fs0, fs1, fs2, fs3, fs4) := (sp[8], sp[9], sp[10], sp[11], sp[12])
        pure (sp[0], sp[1], oodY)
    -- The nonce, a raw transport word, is bound by its DS_POW_NONCE absorb above; its permutation draws the first query word, word0.
    grindCheck pow0 (Shifted.of tabs) QUERY_GRIND_BITS
    (fs0, fs1, fs2, fs3, fs4) ← vm_dispatch log rateSel with r < LIG_N_RATES =>
      levelPositions (arrInt LIG_TREE_DEPTH (atRate r)) (arrInt LIG_CAP_DEPTH (atRate r)) (word0, fs0, fs1, fs2, fs3, fs4, levelPos, levelWins, tabs, squeezesG)
    let (lam, lamInv) ← if lvl ≠ last then
        -- The level's batching challenge, the query message's last squeeze.
        let sp ← fsCap fs0 fs1 fs2 fs3 fs4
        let noRate ← B.stackBuf 8
        let (sp, lam) ← squeeze sp noRate 0
        let lamInv ← fold (1 / (lam + Ex.act (call1 isZero [lam])))  -- any value at lam = 0, which scales every use
        (fs0, fs1, fs2, fs3, fs4) := (sp[8], sp[9], sp[10], sp[11], sp[12])
        pure (FW.w lam, lamInv)
      else
        pure (0, 0)
    -- The sent coefficients scaled by the What_i normalizers of their basis elements, so a query evaluates them at the unnormalized W_i(x): at the final level the whole lane, its high part X_(2^mu + j) = What_mu X_j; deeper, the high part alone, What_mu folded in, for the residual pass.
    let (nHs, hsBits, hs) ← if lvl = last then
        let nHs := yrLen + folds
        let hsBits := yrLog + 1
        let hs ← B.heapBufDyn (← val (GEN ^ nHs))
        for c in [0:nHs] do
          let mut sc : FW := 1
          for i in [0:hsBits] do
            if c / 2 ^ i % 2 = 1 then
              sc ← fold (sc * arrWord VANISH_INVS_BY_COLS (vanish + i))
          hs[GEN ^ c] := finalMsg[GEN ^ c] * sc
        pure (nHs, hsBits, Shifted.of hs)
      else
        let hs : Shifted := ⟨levelHs, lvl * 2 ^ HIGH_BITS_CAP⟩
        for c in [0:folds] do
          let mut sc : FW := .c (arrWord VANISH_INVS_BY_COLS (vanish + mu))
          for i in [0:arrInt LIG_HIGH_BITS ml] do
            if c / 2 ^ i % 2 = 1 then
              sc ← fold (sc * arrWord VANISH_INVS_BY_COLS (vanish + i))
          hs[GEN ^ c] := msg[GEN ^ (2 + c)] * sc
        pure (0, 0, hs)  -- the queries take no high part here
    let fin := (lvl + 1) / (last + 1)  -- 1 at the final level, whose queries are checks
    let base := 1 / (lvl + 1)  -- 1 at level 0, whose rows are base-field lanes
    let (root0, root1, batched, lamPow) ← vm_dispatch log rateSel with r < LIG_N_RATES =>
      levelQueries (arrInt LIG_QUERIES (atRate r)) base folds (arrInt LIG_LEAF_CELLS ml) (arrInt LIG_TREE_DEPTH (atRate r)) (arrInt LIG_CAP_DEPTH (atRate r)) (mu * fin) nHs hsBits fin (lam, lamInv, roundCoefs * GEN ^ (2 * foldsOff), hs, levelPos, levelWins)
    levelRoots[GEN ^ (2 * lvl)] := root0
    levelRoots[GEN ^ (2 * lvl + 1)] := root1
    if lvl ≠ last then
      -- The OOD claim takes lam, the query batch lam^2 times its own powers of lam. A query's value is its fold plus the high part's share, which enters the claim linearly: the residual pass adds it, scaled by every alpha and tail challenge drawn after this level, the claim's factor from here on.
      oodScalars[GEN ^ (lvl + 1)] := lam
      claim ← val (claim + lam * oodY)
      let scale ← val (lam * lam * lamPow)
      claim ← val (claim + scale * batched)
      levelScales[GEN ^ lvl] := scale
      levelLamInvs[GEN ^ lvl] := lamInv
  -- ---- the closing sumcheck over the final lane's low part ----
  let tailChallenges ← B.heapBufDyn (← val (GEN ^ YR_LOG_CAP))
  for j in [0:yrLog] do
    let (f0, f1, f2, f3, f4, next, nextClaim, r) ← openingTailRound.call fs0 fs1 fs2 fs3 fs4 cursor claim tabs
    (fs0, fs1, fs2, fs3, fs4) := (f0, f1, f2, f3, f4)
    cursor := Shifted.of next
    claim := nextClaim
    tailChallenges[GEN ^ j] := r
  for j in [yrLog:YR_LOG_CAP] do
    tailChallenges[GEN ^ j] := 0
  let yrAtTail ← foldFinalMsg.call yrLog finalMsg tailChallenges
  -- ---- the same point, indexed by committed-witness coordinate ---- The alphas bind coordinates in ROUND order, and level 0's are the lane fold, binding the witness's TOP k coordinates: lane l of the commitment is the stack block q[l * 2^(mu-k) ...], which is what makes the witness's zero padding whole lanes for the committer to leave out of the encode. Every transparent weight downstream is written in witness coordinates, so rotate the point left by those k rounds here, while the level shape is still compile-time. Padding is zero so shared prefix chains may compute unused entries above m without reading uninitialized cells.
  let laneFolds := arrInt LIG_FOLDS (mIdx * LIG_MAX_LEVELS)
  let foldHead := nFolds - laneFolds
  -- point1 = 1 + point, the form every eq factor reads.
  let point ← B.heapBuf 40
  let point1 ← B.heapBuf 40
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
  -- ---- each non-final level's glued query batch, at the terminal point ---- Every query of a level runs the SAME product shape over its message-column coordinates, the column weight prod_t (1 + c_t (1 + What_t(x))); only the novel-basis chain (the query position's subspace-vanishing walk) differs. Since
  -- 1 + c_t * (1 + chain_t * inv_t) == (1 + c_t) + (c_t * inv_t) * chain_t a coordinate's two coefficients depend on the challenge and the baked vanishing inverse alone, so they hoist out of the query loop (one row a level, alphas then tail coords). Factoring b_t = c_t * inv_t out of every coordinate leaves (a_t / b_t) + chain_t per query, so a query is one add and one multiply a coordinate, and the level's product of the b_t scales its sum once.
  let basisD ← B.heapBufDyn (← val (GEN ^ (nLevels * LIG_LOG_MSG_COLS_CAP)))
  let levelScale ← B.heapBufDyn (← val (GEN ^ nLevels))
  let levelAfter ← B.heapBufDyn (← val (GEN ^ nLevels))  -- the product of the challenges after the level
  for lvl in [0:last] do
    let ml := mIdx * LIG_MAX_LEVELS + lvl
    let prefixLen := arrInt LIG_RESIDUAL_PREFIX_LEN ml
    let vanish := arrInt LIG_LOG_MSG_COLS ml * (arrInt LIG_LOG_MSG_COLS ml + 1) / 2
    let mut scale ← val levelScales[GEN ^ lvl]
    let mut after : FW := 1
    for t in [0:prefixLen] do
      after ← fold (after * foldChallenges[GEN ^ (arrInt LIG_RESIDUAL_FOLD_OFF ml + t)])
    for j in [0:yrLog] do
      after ← fold (after * tailChallenges[GEN ^ j])
    -- On a level with a zero challenge every division takes 1, and the scale, from the true coef_b, is zero: level_residual_slow sums that level.
    let zero ← call1 isZero [after]
    let nonzero ← val (1 + zero)
    for t in [0:prefixLen] do
      let foldC ← val foldChallenges[GEN ^ (arrInt LIG_RESIDUAL_FOLD_OFF ml + t)]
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
    let atRate := fun r => ml + r * LIG_RATE_STRIDE
    let mu := arrInt LIG_LOG_MSG_COLS ml
    -- level_scales carries the lam^(n + 2) that the chains' 1/lam steps leave out.
    let levelPos ← val (queryPositions * rates[4 * lvl])
    let (h, hHigh) ← levelResidual.call mu (arrInt LIG_FOLDS ml) (arrInt LIG_HIGH_BITS ml) levelPos (basisD * GEN ^ (lvl * LIG_LOG_MSG_COLS_CAP)) (levelHs * GEN ^ (lvl * 2 ^ HIGH_BITS_CAP)) levelLamInvs[GEN ^ lvl] rates[4 * lvl + 2] rates[4 * lvl + 3]
    -- accumulate lam^(n+2) * prod_t b_t * (the level's residual chain), or on a level with a zero challenge its slow sum, into the total, and lam^(n+2) * (the challenges after the level) * (its high chain) into the claim
    let zero ← call1 isZero [levelAfter[GEN ^ lvl]]
    let slow ← vm_dispatch log rateSel with r < LIG_N_RATES =>
      levelResidualSlow (arrInt LIG_QUERIES (atRate r)) (arrInt LIG_RESIDUAL_PREFIX_LEN ml) yrLog (mu * (mu + 1) / 2) (levelPos, foldChallenges * GEN ^ (arrInt LIG_RESIDUAL_FOLD_OFF ml), tailChallenges, oodScalars[GEN ^ (lvl + 1)], zero)
    let acc : Shifted := ⟨innerChain, 2 * lvl⟩
    acc[GEN ^ 2] := acc[GEN ^ 0] + levelScale[GEN ^ lvl] * h + slow
    acc[GEN ^ 3] := acc[GEN ^ 1] + levelScales[GEN ^ lvl] * levelAfter[GEN ^ lvl] * hHigh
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
