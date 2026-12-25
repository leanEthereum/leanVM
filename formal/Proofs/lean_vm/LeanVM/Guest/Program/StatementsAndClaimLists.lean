/-
  LeanVM.Guest.Program.StatementsAndClaimLists

  The guest's section "statements and the claim lists".
-/

module

public import LeanVM.Guest.Program.FiatShamir

/-!
# Statements and the claim lists
-/

namespace LeanVM.Guest.Program

open LeanVM.Parameters LeanVM.Core LeanVM.Dsl

@[expose] public section

/-- Two words as the three cells their 48 bytes fill, (s0, s1) (s2, t0) (t1, t2), from `out[off]`. s's top limb (as `top_limb` hints it) and t's low one are hinted in K; the first cell is s less its top limb, the last t less its low limb over Y, each a KECCAK cell, whose zero top limb binds the hint. -/
inline_fn packPair (out : List V) (off : Nat) (s t : Word) : Unit := do
  let sTop ← B.stackBuf 1
  hint_limbs (← val (s * Y_TOWER)) sTop
  let tLo ← B.stackBuf 1
  hint_limbs t tLo
  out[off] := s + Y_SQ * sTop[0]
  pack64x2 sTop[0] tLo[0] out[off + 1:off + 2]
  out[off + 2] := (t + tLo[0]) * Y_INV

/-- One word as the two cells its 24 bytes fill, then zeros, (s0, s1) (s2, 0), from `out[off]`. -/
inline_fn packLast (out : List V) (off : Nat) (s : Word) : Unit := do
  let sTop ← topLimb s
  out[off] := s + Y_SQ * sTop
  out[off + 1] := sTop

/-- A node's statement, hashed to the two words the VM publishes, over the proving environment's Fiat-Shamir IV (the proof system's version and this bytecode), the leanXMSS, leanSPHINCS and leanPCS list digests, its DA digest (zeros without a root), and the DEFER_STMT_CELLS deferred-claim cells. A parent rebuilds a child's statement with this same call, over list digests it re-absorbed itself, which forces the child to be a proof of THIS bytecode over claims read out of the parent's own tables.

The preimage is fixed-length, so a plain hash beats the Fiat-Shamir chain. A header value is a digest half, one cell. A deferred word is a full field element, its 24 bytes: two fill three cells (`pack_pair`).
-/
guest_fn statementDigest (iv0 iv1 xd0 xd1 sd0 sd1 pd0 pd1 da0 da1 defer : Word) : Word × Word := do
  let cells ← B.stackBuf STMT_CELLS
  cells[0] := iv0  -- the STMT_HEADER header cells
  cells[1] := iv1
  cells[2] := xd0
  cells[3] := xd1
  cells[4] := sd0
  cells[5] := sd1
  cells[6] := pd0
  cells[7] := pd1
  cells[8] := da0
  cells[9] := da1
  for p in [0:STMT_PAIRS] do
    packPair cells (STMT_DEFER_OFF + 3 * p) (← val defer[GEN ^ (2 * p)]) (← val defer[GEN ^ (2 * p + 1)])
  if DEFER_STMT_CELLS % 2 = 1 then
    packLast cells (STMT_DEFER_OFF + 3 * STMT_PAIRS) (← val defer[GEN ^ (DEFER_STMT_CELLS - 1)])
  let st ← B.stackBuf 2
  keccak_cells cells st
  return (st[0], st[1])

/-- A list of `n` claims split as `(g^bigs, g^groups, g^rest)`, `n = CLAIM_BIG * bigs + CLAIM_GROUP * groups + rest` with `groups < BIG_GROUPS`; `nG = g^n`. The split is advice; the range checks and the product identity leave it the only solution. -/
guest_fn listSplit (nG : Word) : Word × Word × Word := do
  let split ← B.stackBuf 3
  hint_witness split "signers_split"
  let bigs := split[0]
  let groups := split[1]
  let rest := split[2]
  assert log rest < CLAIM_GROUP
  assert log groups < BIG_GROUPS
  assert_gpow bigs
  -- Every exponent is small and nonnegative, so this is an identity over the integers: CLAIM_BIG * bigs + CLAIM_GROUP * groups + rest == n.
  assert bigs ^ CLAIM_BIG * groups ^ CLAIM_GROUP * rest == nG
  return (bigs, groups, rest)

/-- The KECCAK_STATE heap words from `chain`, zeroed: the state an unpadded absorb starts from. A declared claim list is hashed CLAIM_GROUP claims a loop frame: a claim is 80 bytes in five cells, so a group is 85 cells, five block pairs. The sponge state is carried between frames through a heap chain, KECCAK_STATE cells a record, from the zero state: record j holds the state frame j - 1 left. Only the claims after the last whole group depend on the length: a `match` on their count. -/
inline_fn zeroState (chain : Word) : Unit := do
  for k in [0:KECCAK_STATE] do
    chain[GEN ^ k] := 0

/-- n entries of `cells` cells hinted into the heap block `blk`, hashed on from the state at `st` into the next record. -/
inline_fn claimFrame (blk : Word) (n : Nat) (st : Word) (cells : Nat) : Unit := do
  for j in [0:n] do
    hint_witness blk[cells * j : cells * j + cells] "claims"
  let nxt : Shifted := ⟨st, KECCAK_STATE⟩
  keccak_cells blk[0 : cells * n] nxt[0:KECCAK_STATE] (state := st[0:KECCAK_STATE]) (final := false)

/-- The last `k < CLAIM_GROUP` entries of a list, `cells` cells each, hinted at `blk`, absorbed into the Keccak state at `state` and padded: returns the list's digest. -/
guest_fn claimListLast (k cells : Nat) (state blk : Word) : Word × Word := do
  let digest ← B.stackBuf 2
  if k = 0 then
    keccak_cells [0] digest (state := state[0:KECCAK_STATE]) (len := 0)
  else
    for j in [0:k] do
      hint_witness blk[cells * j : cells * j + cells] "claims"
    keccak_cells blk[0 : cells * k] digest (state := state[0:KECCAK_STATE])
  return (digest[0], digest[1])

/-- The last block's hash: the dispatch on the rest, at the top of a body. -/
guest_fn claimListTail (cells : Nat) (state blk rest : Word) : Word × Word := do
  let (d0, d1) ← vm_dispatch log rest with
    k < CLAIM_GROUP => claimListLast k cells (state, blk)
  return (d0, d1)

/-- A non-empty list's hash, in a function of its own so that its buffer precedes its first call. -/
guest_fn claimListChain (cells : Nat) (entriesPtr nG bigs groups rest : Word) : Word × Word := do
  let chain ← B.heapBufDyn (← val ((bigs * groups * GEN) ^ KECCAK_STATE))
  zeroState chain
  for xq in mul_range 1 bigs carrying entriesPtr, chain do
    claimFrame (← val (entriesPtr * xq ^ (cells * CLAIM_BIG))) CLAIM_BIG (← val (chain * xq ^ KECCAK_STATE)) cells
  let mid ← val (chain * bigs ^ KECCAK_STATE)
  let midEntries ← val (entriesPtr * bigs ^ (cells * CLAIM_BIG))
  for xq in mul_range 1 groups carrying midEntries, mid do
    claimFrame (← val (midEntries * xq ^ (cells * CLAIM_GROUP))) CLAIM_GROUP (← val (mid * xq ^ KECCAK_STATE)) cells
  let (d0, d1) ← claimListTail.call cells (mid * groups ^ KECCAK_STATE) (midEntries * groups ^ (cells * CLAIM_GROUP)) rest
  -- list_split's split checked again here, where the claims' cells are written: bigs, groups and rest g-powers below the memory size, and its identity, so those cells tile [0, n).
  assert_gpow bigs
  assert_gpow groups
  assert_gpow rest
  assert bigs ^ CLAIM_BIG * groups ^ CLAIM_GROUP * rest == nG
  -- n_g a g-power below the memory size: the bound of the claims' cells written above.
  assert_gpow nG
  return (d0, d1)

/-- The hash of one list's declared entries, `g^n` of them at `entriesPtr`, `cells` cells an entry. An empty list hashes the empty string, and the padding binds the length. -/
guest_fn claimListDigest (cells : Nat) (entriesPtr nG : Word) : Word × Word := do
  let digest ← B.stackBuf 2
  vm_if nG == 1 then
    keccak [0, 0] [0, 0] digest (len := 0)
  else
    let (bigs, groups, rest) ← listSplit.call nG
    let (d0, d1) ← claimListChain.call cells entriesPtr nG bigs groups rest
    digest[0] := d0
    digest[1] := d1
  -- n_g a g-power below the memory size: the bound of the claims' cells written above. claim_list_chain checks it too, for its own contract; this one bounds this function's, which the core route checks on its body alone.
  assert_gpow nG
  return (digest[0], digest[1])

/-- n of a child's claims, each read at a hinted index into THIS node's table and marked in the coverage table. The index is an offset into the scheme's region (`region`, the coverage table from the scheme's origin) and bounded by that region's size, whose last index is log last_g, so a child's claim can only ever land on a slot of its own scheme. Claim j's slot gets the mark `marks · g^j` and its cells are copied into `blk[cells j ..]`. -/
inline_fn childClaims (entriesPtr region marks lastG : Word) (blk : List V) (n cells : Nat) : Unit := do
  for j in [0:n] do
    let offHint ← hint_witness "child_claim_index"
    assert log offHint ≤ log lastG  -- precondition as in the raw loops
    let mark ← val (marks * GEN ^ j)
    region[offHint] := mark
    let entry ← val (entriesPtr * offHint ^ cells)
    for c in [0:cells] do
      blk[cells * j + c] := entry[GEN ^ c]
    if cells = PCS_CELLS then
      -- A leanPCS statement is 40 bytes: its last cell holds its fifth lane and nothing above it.
      let padded := blk[cells * j + cells - 1]
      assert_in_k padded padded

/-- The last `k < CLAIM_GROUP` claims of a child's list (`child_claims`), absorbed into the Keccak state at `state` and padded: returns the list's digest. -/
guest_fn childClaimListLast (k cells : Nat) (state entriesPtr region marks lastG : Word) : Word × Word := do
  let digest ← B.stackBuf 2
  if k = 0 then
    keccak_cells [0] digest (state := state[0:KECCAK_STATE]) (len := 0)
  else
    let blk ← B.stackBuf (CLAIM_CELLS * CLAIM_GROUP)
    childClaims entriesPtr region marks lastG blk k cells
    keccak_cells blk[0 : cells * k] digest (state := state[0:KECCAK_STATE])
  return (digest[0], digest[1])

/-- n of a child's claims into `blk` (`child_claims`), hashed on from the state at `st` into the next record. -/
inline_fn anyFrame (entriesPtr region marks lastG : Word) (blk : List V) (n : Nat) (st : Word) (cells : Nat) : Unit := do
  childClaims entriesPtr region marks lastG blk n cells
  let nxt : Shifted := ⟨st, KECCAK_STATE⟩
  keccak_cells blk[0 : cells * n] nxt[0:KECCAK_STATE] (state := st[0:KECCAK_STATE]) (final := false)

/-- A child's list read at hinted indices into the region (`child_claims`), each claim marked with its running count from `base`, and hashed as `claim_list_chain` hashes a declared list. Returns the list's digest. -/
guest_fn childClaimListAny (cells : Nat) (entriesPtr region base limitG bigs groups rest : Word) : Word × Word := do
  let lastG ← val (limitG / GEN)
  let chain ← B.heapBufDyn (← val ((bigs * groups * GEN) ^ KECCAK_STATE))
  zeroState chain
  for xq in mul_range 1 bigs carrying entriesPtr, region, base, lastG, chain do
    let blk ← B.stackBuf (CLAIM_CELLS * CLAIM_BIG)
    anyFrame entriesPtr region (← val (base * xq ^ CLAIM_BIG)) lastG blk CLAIM_BIG (← val (chain * xq ^ KECCAK_STATE)) cells
  let mid ← val (chain * bigs ^ KECCAK_STATE)
  let midBase ← val (base * bigs ^ CLAIM_BIG)
  for xq in mul_range 1 groups carrying entriesPtr, region, midBase, lastG, mid do
    let blk ← B.stackBuf (CLAIM_CELLS * CLAIM_GROUP)
    anyFrame entriesPtr region (← val (midBase * xq ^ CLAIM_GROUP)) lastG blk CLAIM_GROUP (← val (mid * xq ^ KECCAK_STATE)) cells
  let last ← val (mid * groups ^ KECCAK_STATE)
  let (d0, d1) ← vm_dispatch log rest with
    k < CLAIM_GROUP => childClaimListLast k cells (last, entriesPtr, region, midBase * groups ^ CLAIM_GROUP, lastG)
  -- list_split's bounds on bigs and groups, checked again here, where their exponents are formed.
  assert_gpow bigs
  assert_gpow groups
  return (d0, d1)

/-- n of a child's claims at strictly increasing offsets into THIS node's table: each hinted gap g^e, e >= 0 by the DEREF through it, moves the offset on by e + 1. cov and ent are the coverage slot and the table entry the next claim takes at gap zero; out receives them for the claim after the last. Every claim of the list writes the same mark, its first count: the walk cannot revisit a slot, and any other writer's value differs, so a slot written twice still conflicts. -/
inline_fn childClaimsMono (cov ent mark : Word) (blk out : List V) (n cells : Nat) : Unit := do
  let mut cov := cov
  let mut ent := ent
  for j in [0:n] do
    let gap ← hint_witness "child_claim_gap"
    assert_gpow gap
    cov ← val (cov * gap)
    ent ← val (ent * gap ^ cells)
    cov[GEN ^ j] := mark
    for c in [0:cells] do
      blk[cells * j + c] := ent[GEN ^ (cells * j + c)]
    if cells = PCS_CELLS then
      -- As in `child_claims`: a leanPCS statement's last cell holds its fifth lane and nothing above it.
      let fifth := blk[cells * j + cells - 1]
      assert_in_k fifth fifth
  out[0] := cov * GEN ^ n
  out[1] := ent * GEN ^ (cells * n)

/-- The claims after the last frame, the walk from the record `rec`'s slot and entry. Returns the list's digest. -/
guest_fn childClaimListMonoLast (k cells : Nat) (rec region mark limitG : Word) : Word × Word := do
  let digest ← B.stackBuf 2
  let covEnd ← if k = 0 then do
      keccak_cells [0] digest (state := rec[0:KECCAK_STATE]) (len := 0)
      val rec[GEN ^ KECCAK_STATE]
    else do
      let blk ← B.stackBuf (CLAIM_CELLS * CLAIM_GROUP)
      let walk ← B.stackBuf 2
      childClaimsMono (← val rec[GEN ^ KECCAK_STATE]) (← val rec[GEN ^ (KECCAK_STATE + 1)]) mark blk walk k cells
      keccak_cells blk[0 : cells * k] digest (state := rec[0:KECCAK_STATE])
      pure walk[0]
  -- The offset after the last claim is at most the region's size.
  assert log (covEnd / region) ≤ log limitG
  return (digest[0], digest[1])

/-- n claims of the walk from the record `rec`'s slot and entry into `blk` (`child_claims_mono`), hashed on from rec's state into the next record, which takes the walk's next slot and entry. -/
inline_fn monoFrame (rec mark : Word) (blk : List V) (n cells : Nat) : Unit := do
  let walk ← B.stackBuf 2
  childClaimsMono (← val rec[GEN ^ KECCAK_STATE]) (← val rec[GEN ^ (KECCAK_STATE + 1)]) mark blk walk n cells
  let nxt : Shifted := ⟨rec, MONO_REC⟩
  nxt[GEN ^ KECCAK_STATE] := walk[0]
  nxt[GEN ^ (KECCAK_STATE + 1)] := walk[1]
  keccak_cells blk[0 : cells * n] nxt[0:KECCAK_STATE] (state := rec[0:KECCAK_STATE]) (final := false)

/-- The walk of a list at strictly increasing offsets o_j = e_0 + ... + e_j + j, every e_j in [0, 2^h): its first offset is at least zero, and the count of claims, a memory address (`assert_gpow`, below 2^30), keeps the sum below 2^60, short of wrapping, so bounding its last offset below the region's size (child_claim_list_mono_last) bounds them all. A record carries the sponge state, then the walk's coverage slot and table entry. Returns the list's digest. -/
guest_fn childClaimListMono (cells : Nat) (entriesPtr region base limitG bigs groups rest : Word) : Word × Word := do
  let chain ← B.heapBufDyn (← val ((bigs * groups * GEN) ^ MONO_REC))
  zeroState chain
  chain[GEN ^ KECCAK_STATE] := region
  chain[GEN ^ (KECCAK_STATE + 1)] := entriesPtr
  for xq in mul_range 1 bigs carrying chain, base do
    let blk ← B.stackBuf (CLAIM_CELLS * CLAIM_BIG)
    monoFrame (← val (chain * xq ^ MONO_REC)) base blk CLAIM_BIG cells
  let mid ← val (chain * bigs ^ MONO_REC)
  for xq in mul_range 1 groups carrying mid, base do
    let blk ← B.stackBuf (CLAIM_CELLS * CLAIM_GROUP)
    monoFrame (← val (mid * xq ^ MONO_REC)) base blk CLAIM_GROUP cells
  let last ← val (mid * groups ^ MONO_REC)
  let (d0, d1) ← vm_dispatch log rest with
    k < CLAIM_GROUP => childClaimListMonoLast k cells (last, region, base, limitG)
  -- list_split's bounds on bigs and groups, checked again here, where their exponents are formed.
  assert_gpow bigs
  assert_gpow groups
  return (d0, d1)

/-- The hash of one of a child's declared claim lists, over the same cells the child hashed (`claim_list_digest`), so the digest it rebuilds is the one the child's statement carries. The coverage marks lie in [base, base + n): the claims' running count, or `base` alone along a strictly increasing gap walk. A list whose slots strictly increase (no duplicate slot among them) takes the cheaper walk; either walk is sound on its own, so the choice is the prover's. Returns the list's digest. -/
guest_fn childClaimListDigest (cells : Nat) (entriesPtr region base limitG nG : Word) : Word × Word := do
  let digest ← B.stackBuf 2
  vm_if nG == 1 then
    keccak [0, 0] [0, 0] digest (len := 0)
  else
    let (bigs, groups, rest) ← listSplit.call nG
    let mono ← hint_witness "child_mono"
    vm_if mono == GEN then
      let (d0, d1) ← childClaimListMono.call cells entriesPtr region base limitG bigs groups rest
      digest[0] := d0
      digest[1] := d1
    else
      let (d0, d1) ← childClaimListAny.call cells entriesPtr region base limitG bigs groups rest
      digest[0] := d0
      digest[1] := d1
  return (digest[0], digest[1])

end
end LeanVM.Guest.Program
