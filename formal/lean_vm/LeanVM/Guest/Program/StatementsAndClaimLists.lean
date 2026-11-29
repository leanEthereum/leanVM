/-
  LeanVM.Guest.Program.StatementsAndClaimLists

  The guest's section "statements and the claim lists".
-/

module

public import LeanVM.Guest.Program.LeanSphincs

/-!
# Statements and the claim lists
-/

namespace LeanVM.Guest.Program

open LeanVM.Parameters LeanVM.Core LeanVM.Dsl

@[expose] public section

/-- A node's statement, hashed to the two words the VM publishes, over the proving environment's Fiat-Shamir seed (the proof system's version and this bytecode), the leanXMSS and leanSPHINCS claim-list digests, its DA digest (zeros without a root), and the DEFER_STMT_CELLS deferred-claim cells. A parent rebuilds a child's statement with this same call, over list digests it re-absorbed itself, which forces the child to be a proof of THIS bytecode over claims read out of the parent's own tables.

The preimage is fixed-length, so a plain hash beats the Fiat-Shamir chain. Every value is one cell, hashed as its two lanes.
-/
guest_fn statementDigest (seed0 seed1 xd0 xd1 sd0 sd1 da0 da1 defer : Word) : Word × Word := do
  let cells ← B.stackBuf STMT_CELLS
  cells[0] := seed0  -- the STMT_HEADER header cells
  cells[1] := seed1
  cells[2] := xd0
  cells[3] := xd1
  cells[4] := sd0
  cells[5] := sd1
  cells[6] := da0
  cells[7] := da1
  for i in [0:DEFER_STMT_CELLS] do
    cells[STMT_DEFER_OFF + i] := defer[GEN ^ i]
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

/-- The KECCAK_STATE heap words from `chain`, zeroed: the state an unpadded absorb starts from. -/
inline_fn zeroState (chain : Word) : Unit := do
  for k in [0:KECCAK_STATE] do
    chain[GEN ^ k] := 0

/-- The last `k < CLAIM_GROUP` claims of a list, hinted at `blk`, absorbed into the Keccak state at `state` and padded: returns the list's digest. -/
guest_fn claimListLast (k : Nat) (state blk : Word) : Word × Word := do
  let digest ← B.stackBuf 2
  if k = 0 then
    keccak_cells [0] digest (state := state[0:KECCAK_STATE]) (len := 0)
  else
    for j in [0:k] do
      hint_witness blk[4 * j : 4 * j + 4] "claims"
    keccak_cells blk[0 : 4 * k] digest (state := state[0:KECCAK_STATE])
  return (digest[0], digest[1])

/-- The last block's hash: the dispatch on the rest, at the top of a body. -/
guest_fn claimListTail (state blk rest : Word) : Word × Word := do
  let (d0, d1) ← vm_dispatch log rest with
    arm < CLAIM_GROUP => claimListLast arm (state, blk)
  return (d0, d1)

/-- A non-empty list's hash, in a function of its own so that its buffer precedes its first call. -/
guest_fn claimListChain (entriesPtr nG bigs groups rest : Word) : Word × Word := do
  let chain ← B.heapBufDyn (← val ((bigs * groups * GEN) ^ KECCAK_STATE))
  zeroState chain
  -- CLAIM_BIG claims a step, absorbed unpadded, each step's state after the one before.
  for xq in mul_range 1 bigs carrying chain, entriesPtr do
    let st ← val (chain * xq ^ KECCAK_STATE)
    let blk ← val (entriesPtr * xq ^ (4 * CLAIM_BIG))
    for j in [0:CLAIM_BIG] do
      hint_witness blk[4 * j : 4 * j + 4] "claims"
    keccak_cells blk[0 : 4 * CLAIM_BIG] st[KECCAK_STATE : 2 * KECCAK_STATE] (state := st[0:KECCAK_STATE]) (final := false)
  let mid ← val (chain * bigs ^ KECCAK_STATE)
  let midEntries ← val (entriesPtr * bigs ^ (4 * CLAIM_BIG))
  -- Then CLAIM_GROUP claims a step.
  for xq in mul_range 1 groups carrying mid, midEntries do
    let st ← val (mid * xq ^ KECCAK_STATE)
    let blk ← val (midEntries * xq ^ (4 * CLAIM_GROUP))
    for j in [0:CLAIM_GROUP] do
      hint_witness blk[4 * j : 4 * j + 4] "claims"
    keccak_cells blk[0 : 4 * CLAIM_GROUP] st[KECCAK_STATE : 2 * KECCAK_STATE] (state := st[0:KECCAK_STATE]) (final := false)
  let last ← val (mid * groups ^ KECCAK_STATE)
  -- The rest, fewer than CLAIM_GROUP, and the padding.
  let (d0, d1) ← claimListTail.call last (midEntries * groups ^ (4 * CLAIM_GROUP)) rest
  -- list_split's split checked again here, where the claims' cells are written: bigs, groups and rest g-powers below the memory size, and its identity, so those cells tile [0, n).
  assert_gpow bigs
  assert_gpow groups
  assert_gpow rest
  assert bigs ^ CLAIM_BIG * groups ^ CLAIM_GROUP * rest == nG
  -- n_g a g-power below the memory size: the bound of the claims' cells written above.
  assert_gpow nG
  return (d0, d1)

/-- The hash of one scheme's declared claims, `g^n` of them at `entriesPtr`: 64 bytes a claim, the claimed pubkey then the message it signed. An empty list hashes the empty string, and the padding binds the length. -/
guest_fn claimListDigest (entriesPtr nG : Word) : Word × Word := do
  let digest ← B.stackBuf 2
  vm_if nG == 1 then
    keccak [0, 0] [0, 0] digest (len := 0)
  else
    let (bigs, groups, rest) ← listSplit.call nG
    let (d0, d1) ← claimListChain.call entriesPtr nG bigs groups rest
    digest[0] := d0
    digest[1] := d1
  -- n_g a g-power below the memory size: the bound of the claims' cells written above. claim_list_chain checks it too, for its own contract; this one bounds this function's, which the core route checks on its body alone.
  assert_gpow nG
  return (digest[0], digest[1])

/-- n of a child's claims, each read at a hinted index into THIS node's table and marked in the coverage table. The index is an offset into the scheme's region (`region`, the coverage table from the scheme's origin) and bounded by that region's size, last_g * GEN, so a child's claim can only ever land on a slot of its own scheme. The bound so written is its own range-check target, last_g. Claim j's slot gets the mark `marks · g^j` and its four cells are copied into `blk[4j ..< 4j + 4]`. -/
inline_fn childClaims (entriesPtr region marks lastG : Word) (blk : List V) (n : Nat) : Unit := do
  for j in [0:n] do
    let offHint ← hint_witness "child_claim_index"
    -- The bound read as the raw loops read it, the pointer last_g (`Shifted.of`).
    assert log offHint ≤ log (Shifted.of lastG)
    let mark ← val (marks * GEN ^ j)
    region[offHint] := mark  -- write-once: a slot some other claim marked conflicts
    let entry ← val (entriesPtr * offHint ^ 4)
    for c in [0:4] do
      blk[4 * j + c] := entry[GEN ^ c]

/-- The last `k < CLAIM_GROUP` claims of a child's list (`child_claims`, read at hinted indices into the region at `region`, marked from `marks`, below `lastG`), absorbed into the Keccak state at `state` and padded: returns the list's digest. -/
guest_fn childClaimListLast (k : Nat) (state entriesPtr region marks lastG : Word) : Word × Word := do
  let digest ← B.stackBuf 2
  if k = 0 then
    keccak_cells [0] digest (state := state[0:KECCAK_STATE]) (len := 0)
  else
    let blk ← B.stackBuf (4 * CLAIM_GROUP)
    childClaims entriesPtr region marks lastG blk k
    keccak_cells blk[0 : 4 * k] digest (state := state[0:KECCAK_STATE])
  return (digest[0], digest[1])

/-- A child's list of `bigs · groups · rest` claims (`list_split`'s split) read at hinted indices into the region at `region`, each bounded by the region's size `limitG` and marked with its running count from `base`, and hashed as `claim_list_chain` hashes a declared list: CLAIM_BIG claims a step, then CLAIM_GROUP, then the rest and the padding. Returns the list's digest. -/
guest_fn childClaimListAny (entriesPtr region base limitG bigs groups rest : Word) : Word × Word := do
  let lastG ← val (limitG / GEN)
  let chain ← B.heapBufDyn (← val ((bigs * groups * GEN) ^ KECCAK_STATE))
  zeroState chain
  for xq in mul_range 1 bigs carrying chain, entriesPtr, region, base, lastG do
    let st ← val (chain * xq ^ KECCAK_STATE)
    let blk ← B.stackBuf (4 * CLAIM_BIG)
    childClaims entriesPtr region (← val (base * xq ^ CLAIM_BIG)) lastG blk CLAIM_BIG
    keccak_cells blk st[KECCAK_STATE : 2 * KECCAK_STATE] (state := st[0:KECCAK_STATE]) (final := false)
  let mid ← val (chain * bigs ^ KECCAK_STATE)
  let midBase ← val (base * bigs ^ CLAIM_BIG)
  for xq in mul_range 1 groups carrying mid, entriesPtr, region, midBase, lastG do
    let st ← val (mid * xq ^ KECCAK_STATE)
    let blk ← B.stackBuf (4 * CLAIM_GROUP)
    childClaims entriesPtr region (← val (midBase * xq ^ CLAIM_GROUP)) lastG blk CLAIM_GROUP
    keccak_cells blk st[KECCAK_STATE : 2 * KECCAK_STATE] (state := st[0:KECCAK_STATE]) (final := false)
  let last ← val (mid * groups ^ KECCAK_STATE)
  let (d0, d1) ← vm_dispatch log rest with
    arm < CLAIM_GROUP => childClaimListLast arm (last, entriesPtr, region, midBase * groups ^ CLAIM_GROUP, lastG)
  -- list_split's bounds on bigs and groups, checked again here, where their exponents are formed.
  assert_gpow bigs
  assert_gpow groups
  return (d0, d1)

/-- n of a child's claims at strictly increasing offsets into THIS node's table: each hinted gap g^e, e >= 0 by the DEREF through it, moves the offset on by e + 1. cov and ent are the coverage slot and the table entry the next claim takes at gap zero; out receives them for the claim after the last. Every claim of the list writes the same mark, its first count: the walk cannot revisit a slot, and any other writer's value differs, so a slot written twice still conflicts. The claims' cells go to `blk`. -/
inline_fn childClaimsMono (cov ent mark : Word) (blk out : List V) (n : Nat) : Unit := do
  let mut cov := cov
  let mut ent := ent
  for j in [0:n] do
    let gap ← hint_witness "child_claim_gap"
    assert_gpow gap
    cov ← val (cov * gap)
    let gap2 ← val (gap * gap)
    ent ← val (ent * (gap2 * gap2))
    cov[GEN ^ j] := mark
    for c in [0:4] do
      blk[4 * j + c] := ent[GEN ^ (4 * j + c)]
  out[0] := cov * GEN ^ n
  out[1] := ent * GEN ^ (4 * n)

/-- The last `k < CLAIM_GROUP` claims of a gap-walked list (`child_claims_mono`), from the record at `record` (the sponge state, then the walk's coverage slot and table entry), marked `mark`, absorbed and padded; then the walk's end checked against the region's size `limitG`. Returns the list's digest. -/
guest_fn childClaimListMonoLast (k : Nat) (record region mark limitG : Word) : Word × Word := do
  let digest ← B.stackBuf 2
  let covEnd ← if k = 0 then do
      keccak_cells [0] digest (state := record[0:KECCAK_STATE]) (len := 0)
      val record[GEN ^ KECCAK_STATE]
    else do
      let blk ← B.stackBuf (4 * CLAIM_GROUP)
      let walk ← B.stackBuf 2
      childClaimsMono (← val record[GEN ^ KECCAK_STATE]) (← val record[GEN ^ (KECCAK_STATE + 1)]) mark blk walk k
      keccak_cells blk[0 : 4 * k] digest (state := record[0:KECCAK_STATE])
      pure walk[0]
  -- The offset after the last claim is at most the region's size.
  assert log (covEnd / region) ≤ log (Shifted.of limitG)
  return (digest[0], digest[1])

/-- The walk of a list at strictly increasing offsets o_j = e_0 + ... + e_j + j, every e_j in [0, 2^h): its first offset is at least zero, and the count of claims, a memory address (`assert_gpow`, below 2^30), keeps the sum below 2^60, short of wrapping, so bounding its last offset below the region's size (child_claim_list_mono_last) bounds them all. A record carries the sponge state, then the walk's coverage slot and table entry. Takes the list as `child_claim_list_any` does, `base` the mark every claim writes; returns the list's digest. -/
guest_fn childClaimListMono (entriesPtr region base limitG bigs groups rest : Word) : Word × Word := do
  let chain ← B.heapBufDyn (← val ((bigs * groups * GEN) ^ MONO_REC))
  zeroState chain
  chain[GEN ^ KECCAK_STATE] := region  -- the walk starts at the region's first slot and the table's first entry
  chain[GEN ^ (KECCAK_STATE + 1)] := entriesPtr
  for xq in mul_range 1 bigs carrying chain, base do
    let record ← val (chain * xq ^ MONO_REC)
    let nxt : Shifted := ⟨record, MONO_REC⟩
    let blk ← B.stackBuf (4 * CLAIM_BIG)
    let walk ← B.stackBuf 2
    childClaimsMono (← val record[GEN ^ KECCAK_STATE]) (← val record[GEN ^ (KECCAK_STATE + 1)]) base blk walk CLAIM_BIG
    nxt[GEN ^ KECCAK_STATE] := walk[0]
    nxt[GEN ^ (KECCAK_STATE + 1)] := walk[1]
    keccak_cells blk nxt[0:KECCAK_STATE] (state := record[0:KECCAK_STATE]) (final := false)
  let mid ← val (chain * bigs ^ MONO_REC)
  for xq in mul_range 1 groups carrying mid, base do
    let record ← val (mid * xq ^ MONO_REC)
    let nxt : Shifted := ⟨record, MONO_REC⟩
    let blk ← B.stackBuf (4 * CLAIM_GROUP)
    let walk ← B.stackBuf 2
    childClaimsMono (← val record[GEN ^ KECCAK_STATE]) (← val record[GEN ^ (KECCAK_STATE + 1)]) base blk walk CLAIM_GROUP
    nxt[GEN ^ KECCAK_STATE] := walk[0]
    nxt[GEN ^ (KECCAK_STATE + 1)] := walk[1]
    keccak_cells blk nxt[0:KECCAK_STATE] (state := record[0:KECCAK_STATE]) (final := false)
  let last ← val (mid * groups ^ MONO_REC)
  let (d0, d1) ← vm_dispatch log rest with
    arm < CLAIM_GROUP => childClaimListMonoLast arm (last, region, base, limitG)
  -- list_split's bounds on bigs and groups, checked again here, where their exponents are formed.
  assert_gpow bigs
  assert_gpow groups
  return (d0, d1)

/-- The hash of one of a child's declared claim lists, over the same 64n bytes the child hashed (`claim_list_digest`), so the digest it rebuilds is the one the child's statement carries. The coverage marks lie in [base, base + n): the claims' running count, or `base` alone along a strictly increasing gap walk. A list whose slots strictly increase (no duplicate slot among them) takes the cheaper walk; either walk is sound on its own, so the choice is the prover's. Takes the table `entriesPtr`, the scheme's coverage region `region` and its size `limitG`, the first mark `base` and `nG = g^n`; returns the list's digest. -/
guest_fn childClaimListDigest (entriesPtr region base limitG nG : Word) : Word × Word := do
  let digest ← B.stackBuf 2
  vm_if nG == 1 then
    keccak [0, 0] [0, 0] digest (len := 0)
  else
    let (bigs, groups, rest) ← listSplit.call nG
    let mono ← hint_witness "child_mono"  -- the prover's choice of walk, g for the gap walk
    vm_if mono == GEN then
      let (d0, d1) ← childClaimListMono.call entriesPtr region base limitG bigs groups rest
      digest[0] := d0
      digest[1] := d1
    else
      let (d0, d1) ← childClaimListAny.call entriesPtr region base limitG bigs groups rest
      digest[0] := d0
      digest[1] := d1
  return (digest[0], digest[1])

end
end LeanVM.Guest.Program
