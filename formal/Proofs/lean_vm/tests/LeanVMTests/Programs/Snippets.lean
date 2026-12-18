import LeanVMTests.Programs.Support
import LeanVM.Guest.Program

/-!
# The aggregation tests' snippets

Each a `main` over the guest's functions, compiled with what it reaches of the guest's program
list at the guest's placeholders (`lake exe guest-backend export snippets`), proved by
`crates/aggregation/src/tests.rs` (`guest_snippet`) on the streams and public input it gives.
-/

namespace LeanVMTests.Programs.Snippets

open LeanVM.Parameters LeanVM.Core LeanVM.Dsl LeanVMTests.Programs LeanVM.Guest.Program

/-- A snippet: `body` as `main`, over the guest's functions and the instances `extra` of them, which the guest does not
reach. -/
def snippet (name : String) (body : B Unit) (extra : List GFn := []) : TestProgram where
  name := name
  program := ("main", mainOf body :: extra) :: LeanVM.Guest.Program.program.filter (·.1 != "main")
  entry := some "main"

/-- Assert that the public words are `a` and `b`. -/
def assertPublic {σ τ : Ty} (a : Var σ) (b : Var τ) : B Unit := do
  let p ← publicPtr
  B.assertEq (← B.load p 0) a
  B.assertEq (← B.load p 1) b

/-- The window table, `exponent_tables` at `WIN_TAB_AT`. -/
def windowTable : B Word := do
  let t ← call1 exponentTables []
  val (t * GEN ^ WIN_TAB_AT)

/-- `child_claim_list_digest` over a hinted table of two claims, its marks from `g^3`, its walk bounded by `g^2`, and
a hinted count. -/
def childWalk : TestProgram := snippet "child_walk" do
  let n ← hint_witness "n"
  let table ← B.heapBuf 16
  hint_witness table[0:2 * CLAIM_CELLS] "claims"
  let cover ← B.heapBuf 2
  let g3 ← val (GEN ^ 3)
  let g2 ← val (GEN ^ 2)
  let d ← callN childClaimListDigest [table, cover, g3, g2, n] 2
  assertPublic d[0]! d[1]!

/-- `claim_list_digest` of a hinted count over a table of `slots` claims, the table filled by the list's hints. -/
def claimListOwn (slots : Nat) : TestProgram := snippet "claim_list_own" do
  let n ← hint_witness "n"
  let table ← B.heapBuf (CLAIM_CELLS * slots)
  let d ← claimListDigest.call table n
  assertPublic d.1 d.2

/-- `child_claim_list_digest` of a hinted count over a hinted table of `slots` claims, its marks from `g^3`, its walk
bounded by the count. -/
def childList (name : String) (slots : Nat) : TestProgram := snippet name do
  let n ← hint_witness "n"
  let table ← B.heapBuf (CLAIM_CELLS * slots)
  hint_witness table[0:CLAIM_CELLS * slots] "claims"
  let cover ← B.heapBuf slots
  let g3 ← val (GEN ^ 3)
  let d ← callN childClaimListDigest [table, cover, g3, n, n] 2
  assertPublic d[0]! d[1]!

/-- `column_selector` at a hinted column log, over the selector tables of a hinted point, its nibbles past the stack zero. -/
def columnSelectors : TestProgram := snippet "column_selectors" do
  let point ← B.heap (4 * SEL_NIBBLES)
  hint_witness point[0:MAX_STACK_LOG] "point"
  for j in [MAX_STACK_LOG:4 * SEL_NIBBLES] do
    point[GEN ^ j] := 0
  let point1 ← B.heap (4 * SEL_NIBBLES)
  for j in [0:4 * SEL_NIBBLES] do
    point1[GEN ^ j] := 1 + point[GEN ^ j]
  let selEq ← call1 selectorTables [point, point1]
  let gSquares ← call1 exponentTables []
  let offset ← hint_witness "offset"
  let kappa ← hint_witness "kappa"
  let selG ← val (gSquares * GEN ^ SIZE_BITS)
  vm_dispatch log kappa into w = [_] with j < N_COLUMN_LOGS => columnSelector j (offset, selEq, selG)
  let p ← publicPtr
  assert p[GEN ^ 0] == w[0]

/-- `da_verify` over the byte table, its commitment hashed with the challenge's three limbs and a zero lane, as `main`
publishes it. -/
def daMembership : TestProgram := snippet "da_membership" do
  let byteBits ← B.heap BYTE_VALUES
  for v in [0:BYTE_VALUES] do
    byteBits[GEN ^ v] := v
  let (r0, r1, z) ← daVerify.call byteBits
  let zTop ← topLimb z
  let zLow ← val (z + Y_SQ * zTop)
  let digest ← B.stackBuf 2
  keccak [r0, r1] [zLow, zTop] digest
  assertPublic digest[0] digest[1]

/-- `grind_check` of a hinted word at 3 bits. -/
def grindCheck : TestProgram := snippet "grind_check" do
  let w ← hint_witness "w"
  let t ← call1 exponentTables []
  LeanVM.Guest.Program.grindCheck w ⟨t, WIN_TAB_AT⟩ 3

/-- `list_split` of a hinted count. -/
def listSplit : TestProgram := snippet "list_split" do
  let n ← hint_witness "n"
  let (_, groups, rest) ← LeanVM.Guest.Program.listSplit.call n
  assertPublic groups rest

/-- A grind at 16 bits on the nonce after `k` hinted stream words, the sponge started from a hinted cap. -/
def grindNonce (k : Nat) : TestProgram := snippet s!"grind_nonce_{k}" do
  let tabs ← windowTable
  let cap ← B.stackBuf 2
  hint_witness cap "cap"
  let stream ← B.heapBuf (k + 1)
  hint_witness stream[0:k + 1] "stream"
  let sp ← B.stackBuf KECCAK_STATE
  keccak_cells [cap[0], cap[1], 0, 0] sp (final := false)
  let rate ← B.stackBuf 8
  let mut cursor := Shifted.of stream
  for j in [0:k] do
    let (_, next) ← fsNext rate j cursor
    cursor := next
  let nxt ← fsAbsorbNonce sp rate k (← val cursor[GEN ^ 0])
  let (_, powLane) ← challengeLanes nxt
  LeanVM.Guest.Program.grindCheck powLane (Shifted.of tabs) 16

/-- `level_residual_slow` on a level of five columns, three folded and two in the tail, with a zero challenge and
without, against `level_residual`'s factored sum: hinted challenges, query positions and counts. -/
def residualSums : TestProgram := snippet "level_residual_slow" (extra := [LeanVM.Guest.Program.levelResidual 5,
    LeanVM.Guest.Program.levelResidualSlow 3 2 15, levelResidualSum 3 2 15, residualQuerySlow 3 2 15]) do
  let lam ← hint_witness "lam"
  let lamN ← hint_witness "lam_n"
  let batchesG ← hint_witness "batches"
  let restG ← hint_witness "rest"
  let seed ← hint_witness "seed"
  let cs ← B.heapBuf 5
  hint_witness cs[0:5] "cs"
  let positions ← B.heapBuf (Q_FOLD + 64)
  for xq in mul_range 1 (← val (batchesG ^ RES_BATCH * restG)) carrying positions, seed do
    positions[xq] := seed * xq + xq
    positions[GEN ^ Q_FOLD * xq] := 0
  let rowD ← B.heapBuf 5
  let mut scale ← fold (lam * lam * lamN)
  for t in [0:5] do
    let b ← fold (cs[GEN ^ t] * arrWord VANISH_INVS_BY_COLS (15 + t))
    rowD[GEN ^ t] := (1 + cs[GEN ^ t]) * (1 / b)
    scale ← fold (scale * b)
  let (h, _) ← LeanVM.Guest.Program.levelResidual.call 5 positions rowD (1 / lam) batchesG restG
  let tail ← val (cs * GEN ^ 3)
  let slow ← LeanVM.Guest.Program.levelResidualSlow.call 3 2 15 positions cs tail lam 1 batchesG restG
  let off ← LeanVM.Guest.Program.levelResidualSlow.call 3 2 15 positions cs tail lam 0 batchesG restG
  let p ← publicPtr
  assert p[GEN ^ 0] == slow + scale * h
  assert p[GEN ^ 0] == off

/-- `level0_row` and `level0_rows` at a hinted count of zero lanes, against hinted digests and folds, over the eq table
of hinted challenges and hinted query points. -/
def levelZeroRows : TestProgram := snippet "level0_rows" do
  let folds := Nat.log2 LANES_0
  let zeros ← hint_witness "zeros"
  let alphas ← B.heapBuf folds
  hint_witness alphas[0:folds] "alphas"
  let eqs ← B.heapBuf (2 ^ (folds + 1) - 2)
  eqtree (Shifted.of alphas) eqs folds
  let eqw ← val (eqs * GEN ^ (2 ^ folds - 2))
  let want ← B.stackBuf 6
  hint_witness want[0:6] "want"
  let queries ← B.heapBuf (Q_FOLD + 3)
  hint_witness queries[0:3] "points"
  let (h0, h1) ← vm_dispatch log zeros with z < ZERO_LANES_CAP => level0Row folds z (eqw, queries)
  assert h0 == want[0]
  assert h1 == want[1]
  assert queries[GEN ^ Q_FOLD] == want[2]
  let first ← val (queries * GEN)
  let second ← val (queries * GEN ^ 2)
  let (a0, a1, b0, b1) ← vm_dispatch log zeros with z < ZERO_LANES_CAP => level0Rows folds z (eqw, first, second)
  assert a0 == want[0]
  assert a1 == want[1]
  assert first[GEN ^ Q_FOLD] == want[2]
  assert b0 == want[3]
  assert b1 == want[4]
  assert second[GEN ^ Q_FOLD] == want[5]

/-- Two paths of `nWin` windows, walked each into a cap of its own and tied by `walk_link`: their windows, ties, folds,
caps and leaves hinted. -/
def walkTie (nWin : Nat) : TestProgram := snippet s!"walk_link_{nWin}" do
  let depth := nWin * QW
  let windows := nWin + 1
  let tabs ← windowTable
  let wins ← B.heapBuf (2 * windows)
  hint_witness wins[0:2 * windows] "wins"
  let ties ← B.stackBuf 2
  hint_witness ties "ties"
  let folds ← B.stackBuf 2
  hint_witness folds "folds"
  let caps ← B.heapBuf 64
  hint_witness caps[0:64] "caps"
  let flags ← B.heapBuf 32
  let none ← B.stackBuf 1
  none[0] := 0
  let walkA ← walkRun depth
  hint_witness walkA[0:2] "leaves"
  let runA ← B.shifted (← B.addr walkA) 0
  walkPath walkA runA wins folds[0] none[0] ties[0] tabs caps flags depth
  let walkB ← walkRun depth
  hint_witness walkB[0:2] "leaves"
  let runB ← B.shifted (← B.addr walkB) 0
  walkPath walkB runB (← val (wins * GEN ^ windows)) folds[1] runA ties[1] tabs (← val (caps * GEN ^ 32))
    (← val (flags * GEN ^ 16)) depth

/-- Two openings of a level's queries below a hinted last one (`open_query`), marked `g^0` and `g^1`. -/
def openTwo : TestProgram := snippet "open_query" do
  let queries ← B.heapBuf (Q_FOLD + LIG_POS_CAP)
  let last ← B.stackBuf 1
  hint_witness last "last"
  for k in [0:2] do
    discard <| LeanVM.Guest.Program.openQuery queries last[0] (GEN ^ k)

/-- A final level's queries (`level_queries` with `final_folds`) at the shape of the final level of the smallest stack
at the lowest rate, which `a_final_query_off_the_lane_is_refused` pins: `folds` fold rounds, a tree of depth `depth`
walked into a cap `cap` deep, `n` queries and a final polynomial of `2^yr` coefficients. The positions, challenges and
coefficients are hinted. -/
def finalQuery (folds depth n yr cap : Nat) : TestProgram := snippet "final_query" do
  let perWord := FIELD_BITS / depth
  let words := (n + perWord - 1) / perWord
  let nHs := 2 ^ yr
  let vanish := yr * (yr + 1) / 2
  let tabs ← windowTable
  let queries ← B.heapBuf (Q_FOLD + LIG_POS_CAP)
  let ws ← B.heapBuf words
  hint_witness ws[0:words] "words"
  for k in [0:words] do
    decodeQueryWindows.call depth cap ws[GEN ^ k] (queries * GEN ^ (k * perWord)) tabs
  let alphas ← B.heapBuf folds
  hint_witness alphas[0:folds] "alphas"
  let lane ← B.heapBuf nHs
  hint_witness lane[0:nHs] "lane"
  let hs ← B.heapBuf nHs
  for c in [0:nHs] do
    let mut sc : Ex := 1
    for i in [0:yr] do
      if (c / 2 ^ i) % 2 = 1 then
        sc := sc * arrWord VANISH_INVS_BY_COLS (vanish + i)
    hs[GEN ^ c] := lane[GEN ^ c] * sc
  discard <| levelQueries.call n 0 folds (3 * 2 ^ folds / 2) depth cap yr 1 0 alphas hs queries 1 tabs

/-- The snippets. -/
def all : List TestProgram :=
  [childWalk, claimListOwn 320, childList "claim_list_child" 320, childList "child_top_limbs" (CLAIM_GROUP + 3),
    columnSelectors, daMembership, grindCheck, grindNonce 1, grindNonce 3, listSplit, residualSums, levelZeroRows,
    walkTie 1, walkTie 2, walkTie 3, walkTie 4, openTwo, finalQuery 4 12 22 2 6]

end LeanVMTests.Programs.Snippets
