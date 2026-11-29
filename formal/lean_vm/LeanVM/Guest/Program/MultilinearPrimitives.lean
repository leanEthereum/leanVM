/-
  LeanVM.Guest.Program.MultilinearPrimitives

  The guest's section "multilinear primitives".
-/

module

public import LeanVM.Guest.Program.FiatShamir

/-!
# Multilinear primitives
-/

namespace LeanVM.Guest.Program

open LeanVM.Parameters LeanVM.Core LeanVM.Dsl

@[expose] public section

/-- The eq tensor of the n_coords challenges at point_ptr[0..n_coords), built by doubling into out (size 2^(n_coords+1) - 2); the final 2^n_coords values start at offset 2^n_coords - 2. Level t + 1 takes each entry of level t times 1 + r_t (its first half) and times r_t (its second half). -/
inline_fn eqtree (pointPtr : Shifted) (out : Word) (nCoords : Nat) : Unit := do
  let r0 ← val pointPtr[GEN ^ 0]
  out[GEN ^ 0] := 1 + r0
  out[GEN ^ 1] := r0
  for t in [1:nCoords] do
    let rt ← val pointPtr[GEN ^ t]
    let onePlusRt ← val (1 + rt)
    for i in [0:2 ^ t] do
      let pw ← val out[GEN ^ (2 ^ t - 2 + i)]
      out[GEN ^ (2 ^ (t + 1) - 2 + i)] := pw * onePlusRt
      out[GEN ^ (2 ^ (t + 1) - 2 + 2 ^ t + i)] := pw * rt

/-- eqtree into frame cells, in the same layout, the last level cut at `count` (which must exceed half of it): its entries from `count` on are not written. -/
inline_fn eqtreeFrame (pointPtr : Shifted) (out : List V) (nCoords count : Nat) : Unit := do
  let r0 ← val pointPtr[GEN ^ 0]
  out[0] := 1 + r0
  out[1] := r0
  for t in [1:nCoords] do
    let rt ← val pointPtr[GEN ^ t]
    let onePlusRt ← val (1 + rt)
    for i in [0:2 ^ t] do
      let pw := out[2 ^ t - 2 + i]
      out[2 ^ (t + 1) - 2 + i] := pw * onePlusRt
      if t + 1 < nCoords ∨ 2 ^ t + i < count then
        out[2 ^ (t + 1) - 2 + 2 ^ t + i] := pw * rt

/-- One arm of `eq_prefix_chain`, n entries: chain[0] = seed, chain[k + 1] = chain[k] (a[k] + b1[k]). Returns a dummy 0, the target its dispatch needs. -/
guest_fn eqPrefixRun (n : Nat) (chain seed a b1 : Word) : Ex := do
  chain[GEN ^ 0] := seed
  let mut v := seed
  for k in [0:n] do
    v ← val (v * (a[GEN ^ k] + b1[GEN ^ k]))
    chain[GEN ^ (k + 1)] := v
  return 0

/-- Prefix products of eq(a_k, b_k) = a_k + b1_k, b1 = 1 + b, from `seed`, so a reader picks the partial product up at its own certified length. Entry t is written from inputs with index < t only, so a garbage tail past a buffer's written extent cannot corrupt any shorter prefix. The length n, count_g = g^n, is range checked and dispatched on (`eq_prefix_run`). -/
guest_fn eqPrefixChain (chain seed a b1 countG : Word) : Unit := do
  assert log countG < EQ_CHAIN_ARMS
  let _done ← vm_dispatch log countG with n < EQ_CHAIN_ARMS => eqPrefixRun n (chain, seed, a, b1)

/-- One arm of `eq_prefix_chain_rev`, n entries: out[k] = src[n - 1 - k], and the chain from 1 over them. Returns a dummy 0, the target its dispatch needs. -/
guest_fn eqPrefixRunRev (n : Nat) (chain out src b1 : Word) : Ex := do
  chain[GEN ^ 0] := 1
  let mut v : FW := 1
  for k in [0:n] do
    let a ← val src[GEN ^ (n - 1 - k)]
    out[GEN ^ k] := a
    v ← fold (v * (a + b1[GEN ^ k]))
    chain[GEN ^ (k + 1)] := v
  return 0

/-- eq_prefix_chain from 1 over a = src reversed, n = log(count_g) entries, which it also writes out in order: out[k] = src[n - 1 - k]. The length is range checked and dispatched on (`eq_prefix_run_rev`). -/
guest_fn eqPrefixChainRev (chain out src b1 countG : Word) : Unit := do
  assert log countG < COUNT_BITS
  let _done ← vm_dispatch log countG with n < COUNT_BITS => eqPrefixRunRev n (chain, out, src, b1)

/-- out[k] = 1 + src[k] for k < n. Returns a dummy 0, the target its dispatch needs. -/
guest_fn plusOneRun (n : Nat) (out src : Word) : Ex := do
  for k in [0:n] do
    out[GEN ^ k] := 1 + src[GEN ^ k]
  return 0

/-- Coordinates 0..n of zs/pts multiply rows 0..64 of `row` into the next row, row k by prod_i (zs_i^(2^k) + pts_i), the Frobenius powers walked inside. Returns the next row (`row` itself when n = 0). -/
guest_fn rsEqRows (n : Nat) (row zs pts : Word) : Ex := do
  let nxt : Shifted := if n = 0 then Shifted.of row else ⟨row, BASE_FIELD_BITS⟩
  if n ≠ 0 then
    let zv ← B.stackBuf 512  -- zv[64 i + k] = zs_i^(2^k)
    let a ← B.stackBuf RS_CHUNK
    for i in [0:n] do
      zv[BASE_FIELD_BITS * i] := zs[GEN ^ i]
      a[i] := pts[GEN ^ i]
    for k in [0:BASE_FIELD_BITS] do
      let mut acc ← val row[GEN ^ k]
      for i in [0:n] do
        acc ← val (acc * (zv[BASE_FIELD_BITS * i + k] + a[i]))
        if k ≠ BASE_FIELD_BITS - 1 then
          zv[BASE_FIELD_BITS * i + k + 1] := zv[BASE_FIELD_BITS * i + k] * zv[BASE_FIELD_BITS * i + k]
      nxt[GEN ^ k] := acc
  return nxt

/-- One run of the telescoped ring-switch product E = sum_k c_k * prod_j (z_j^(2^k) + 1 + ris_j): coordinate x multiplies row k by (z^(2^k) + 1 + point_x), z evolving by squaring per row. The runtime coordinates walk OUTSIDE and the fixed Frobenius powers inside, so nothing stores a z-power table. Coordinates go RS_CHUNK an iteration, so a row is read and written once per chunk; count = RS_CHUNK q + r is pinned from advice bits, and the r left over run after the loop, on q + 2 rows from the first, all ones. Returns the final row. -/
guest_fn rsEqRun (zVals point1 countG : Word) : Word := do
  -- Advice: the bits of log(count_g), each pinned to 0 or 1 by writing b * b where b already is, and all of them to count_g by the product check: the low RS_CHUNK_BITS spell r (r_g = g^r), the others q (q_g = g^q).
  let bits ← B.stackBuf RS_COUNT_BITS
  hint_bits_exp bits countG RS_COUNT_BITS
  let mut rG : FW := 1
  let mut qG : FW := 1
  for k in [0:RS_COUNT_BITS] do
    let b := bits[k]
    bits[k] := b * b
    if k < RS_CHUNK_BITS then
      rG ← fold (rG * (1 + b * (1 + GEN ^ (2 ^ k))))
    else
      qG ← fold (qG * (1 + b * (1 + GEN ^ (2 ^ (k - RS_CHUNK_BITS)))))
  assert qG ^ RS_CHUNK * rG == countG
  let chain ← B.heapBufDyn (← val ((qG * GEN ^ 2) ^ BASE_FIELD_BITS))
  for k in [0:BASE_FIELD_BITS] do
    chain[GEN ^ k] := 1
  for xq in mul_range 1 qG carrying chain, zVals, point1 do
    let base ← val (xq ^ RS_CHUNK)
    discard <| rsEqRows.call RS_CHUNK (chain * xq ^ BASE_FIELD_BITS) (zVals * base) (point1 * base)
  -- The r coordinates left over: one dispatch on r_g.
  let base ← val (qG ^ RS_CHUNK)
  let row ← val (chain * qG ^ BASE_FIELD_BITS)
  let last ← vm_dispatch log (← val rG) with r < RS_CHUNK => rsEqRows r (row, zVals * base, point1 * base)
  return last

/-- The final_msg multilinear over 2^log_len values at `msg`, folded at the point at `point`: coordinate j weights the pair (2t, 2t + 1) by (1 + point_j, point_j). Returns the folded value. -/
guest_fn foldFinalMsg (logLen : Nat) (msg point : Word) : Word := do
  let weights ← B.stackBuf 10
  for j in [0:logLen] do
    weights[2 * j] := 1 + point[GEN ^ j]
    weights[2 * j + 1] := point[GEN ^ j]
  -- Weighted fold of the final_msg multilinear over 2^log_len values (log_len is the candidate's yr_log_n; the frame buffers use the global max size).
  let l0 ← B.stackBuf 32
  for t in [0:2 ^ logLen / 2] do
    l0[t] := weights[0] * msg[GEN ^ (2 * t)] + weights[1] * msg[GEN ^ (2 * t + 1)]
  let mut cursor := l0
  let mut n := 2 ^ logLen / 2
  for j in [1:logLen] do
    let nxt ← B.stackBuf 32
    for t in [0:n / 2] do
      nxt[t] := weights[2 * j] * cursor[2 * t] + weights[2 * j + 1] * cursor[2 * t + 1]
    cursor := nxt
    n := n / 2
  return cursor[0]

/-- One PLAIN sumcheck round, from the sponge of round record `rd` into the next record's. The prover sends the round polynomial's coefficients bar the one the split h(0) + h(1) == claim fixes, so the verifier derives that one and reads h at the challenge by Horner. Nothing is reapplied: no eq factor, no separate term for the tables still waiting, and the eq point is not read here at all. Returns the cursor, the next claim and the challenge. -/
inline_fn sumcheckRound4 (rd : Word) (msgCursor : Shifted) (claim tabs : Word) : Shifted × Word × Word := do
  let sp ← fsLoad rd ROUND_FS 1
  let rate ← B.stackBuf 8
  let (c0, msgCursor) ← fsNext rate 0 msgCursor
  let (c2, msgCursor) ← fsNext rate 1 msgCursor
  let (c3, msgCursor) ← fsNext rate 2 msgCursor
  -- The split identity fixes c1 = claim + c2 + c3, so it is neither sent nor bound, and h(y) = c0 + y (claim + (1 + y) (c2 + (1 + y) c3)). Then the round's grind.
  let (sp, y, msgCursor) ← fsGrindSqueeze sp rate 3 msgCursor (Shifted.of tabs) ROUND3_GRIND_BITS
  fsStore ⟨rd, ROUND_SLOTS⟩ ROUND_FS 1 sp
  let y1 ← val (1 + y)
  let nclaim ← val (c0 + y * (claim + y1 * (c2 + y1 * c3)))
  return (msgCursor, nclaim, y)

/-- The rounds of a claim-batching sumcheck: two hinted values per round (g(1) and g(inf)) and the degree-two round's nonce, if any, the split fixing the third against the running claim, and the challenges collected into `point`. Takes the sponge's capacity fs0..fs4, the round messages at `msgs` and the claim; returns the capacity after the last round and the final claim. -/
guest_fn batchSumcheck (nRounds : Nat) (fs0 fs1 fs2 fs3 fs4 msgs running point tabs : Word) : Word × Word × Word × Word × Word × Word := do
  let mut running := running
  let mut sp ← fsCap fs0 fs1 fs2 fs3 fs4
  for rd in [0:nRounds] do
    let rate ← B.stackBuf 8
    let (msgG1, c) ← fsNext rate 0 ⟨msgs, BC_ROUND_WORDS * rd⟩
    let (msgGinf, c) ← fsNext rate 1 c
    let (spNext, rv, _) ← fsGrindSqueeze sp rate 2 c (Shifted.of tabs) ROUND2_GRIND_BITS
    sp := spNext
    point[GEN ^ rd] := rv
    let gZero ← val (running + msgG1)
    let cOne ← val (gZero + msgG1 + msgGinf)
    running ← val ((msgGinf * rv + cOne) * rv + gZero)  -- fold the degree-2 round at rv
  return (sp[8], sp[9], sp[10], sp[11], sp[12], running)

end
end LeanVM.Guest.Program
