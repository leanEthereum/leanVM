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

/-- A snippet: `body` as `main`, over the guest's functions. -/
def snippet (name : String) (body : B Unit) : TestProgram where
  name := name
  program := ("main", [mainOf body]) :: LeanVM.Guest.Program.program.filter (·.1 != "main")
  entry := some "main"

/-- Assert that the public words are `a` and `b`. -/
def assertPublic {σ τ : Ty} (a : Var σ) (b : Var τ) : B Unit := do
  let p ← publicPtr
  B.assertEq (← B.load p 0) a
  B.assertEq (← B.load p 1) b

/-- `child_claim_list_digest` over a hinted table of eight claims and a hinted count. -/
def childWalk : TestProgram := snippet "child_walk" do
  let n ← hint_witness "n"
  let table ← B.heap 8
  hint_witness (← table.slice 0 8) "claims"
  let cover ← B.heap 2
  let g3 ← val (GEN ^ 3)
  let g2 ← val (GEN ^ 2)
  let d ← callN childClaimListDigest [table, cover, g3, g2, n] 2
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

/-- `da_verify` over the byte table, its roots and challenge hashed. -/
def daMembership : TestProgram := snippet "da_membership" do
  let byteBits ← B.heap SP_BYTE_VALUES
  for v in [0:SP_BYTE_VALUES] do
    byteBits[GEN ^ v] := v
  let r ← callN daVerify [byteBits] 3
  let digest ← B.stackBuf 2
  keccak [r[0]!, r[1]!] [r[2]!, 0] digest
  assertPublic digest[0] digest[1]

/-- `grind_check` of a hinted word at 3 bits. -/
def grindCheck : TestProgram := snippet "grind_check" do
  let w ← hint_witness "w"
  let t ← call1 exponentTables []
  let tab ← val (t * GEN ^ WIN_TAB_AT)
  call (LeanVM.Guest.Program.grindCheck 3) [w, tab]

/-- `list_split` of a hinted count. -/
def listSplit : TestProgram := snippet "list_split" do
  let n ← hint_witness "n"
  let (_, groups, rest) ← LeanVM.Guest.Program.listSplit.call n
  assertPublic groups rest

/-- The snippets. -/
def all : List TestProgram := [childWalk, columnSelectors, daMembership, grindCheck, listSplit]

end LeanVMTests.Programs.Snippets
