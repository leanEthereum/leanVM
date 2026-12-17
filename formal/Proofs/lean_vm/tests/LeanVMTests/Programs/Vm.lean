import LeanVMTests.Programs.Support

/-!
# The programs of the VM's and the prover's tests

Each proved, run or refused by `crates/zkdsl/tests/suite/vm.rs` and `vm_proofs.rs`, which say
what each run computes and what it must report; the public input and streams are the tests' own.
-/

namespace LeanVMTests.Programs.Vm

open LeanVM.Parameters LeanVM.Core LeanVM.Dsl LeanVMTests.Programs

/-- A bare program: no public input or streams of its own (the tests give them). -/
def bare (name : String) (body : B Unit) (fns : List (String × List GFn) := []) : TestProgram :=
  { name, program := ("main", [mainOf body]) :: fns }

/-- One overwrite-mode duplex step of the guest's Fiat-Shamir transcript over the capacity `seed`: a scalar packed into the rate as `[x, 2^64·tag]`, then a step over nothing; the challenges are each output's first cell. -/
def duplexStep : TestProgram :=
  bare "duplex_step" do
    let seed ← B.stackBuf 5
    for (c, i) in [17195033418914725426, 428513430413020027537992053012892565,
        257116918944239717510212610026684884823, 22419017885407545356794260588114009968,
        296961243940228212369120540763663007988].zipIdx do
      seed[i] := c
    let rate ← B.stackBuf 2
    rate[0] := 110680464442257309701
    rate[1] := (2 ^ 64 : Nat)
    let sp ← B.stackBuf 13
    keccak_duplex rate [0, 0] sp (cap := seed)
    let nxt ← B.stackBuf 13
    keccak_duplex [0, 0] [0, 0] nxt (cap := sp)
    publish sp[0] nxt[0]

/-- An assertion that cannot hold, at source line 5. -/
def failedAssert : TestProgram :=
  bare "failed_assert" do
    let x ← val (GEN ^ 3)
    B.line 5
    assert x == GEN ^ 4

/-- `a / b` and `1 / b`, each one `MUL` whose quotient the prover solves for. -/
def fieldDiv : TestProgram :=
  bare "field_div" do
    let a ← val (GEN ^ 20)
    let b ← val (GEN ^ 7)
    let q ← val (a / b)
    let r ← val (1 / b)
    publish (q * b) (r * b)

/-- Constant `g`-powers as heap indices: `hb[g^2] = 7`, `hb[g^5] = 7 + 1 = 6`. -/
def gPowerArrayIndex : TestProgram :=
  bare "g_power_array_index" do
    let hb ← B.heap 8
    for (o, j) in [2, 5].zipIdx do
      hb[GEN ^ o] := (7 ^^^ j : Nat)
    assert hb[GEN ^ 2] == 7
    assert hb[GEN ^ 5] == 6

/-- A heap buffer sized by the first public word, written at the second. -/
def heapBufRuntimeSize : TestProgram :=
  bare "heap_buf_runtime_size" do
    let pub ← publicPtr
    let n ← val pub[GEN ^ 0]
    let i ← val pub[GEN]
    let buf ← B.heapBufDyn n
    buf[i] := 7

/-- A hinted `g`-power past every cell the run touches: `assert_gpow` on it, and a range check at it as a runtime bound. -/
def hintedGpowPastTheRun : TestProgram :=
  bare "hinted_gpow_past_the_run" do
    let nb ← B.stackBuf 1
    hint_witness nb "n"
    let n := nb[0]
    assert_gpow n
    let x ← val (GEN ^ 3)
    assert log x < log n
    publish x x

/-- The cells `1 ..< 1 + n`. -/
def counting (r : List V) : B Unit := do
  for i in [0:r.length] do
    r[i] := (i + 1 : Nat)

/-- `keccak_cells` of a 20-cell frame run (three blocks) and of a 16-word heap run (two), whose digest it asserts. -/
def keccakCellsRun : TestProgram :=
  bare "keccak_cells_run" do
    let run ← B.stackBuf 20
    counting run
    let out ← B.stackBuf 2
    keccak_cells run out
    let hb ← B.heap 16
    for i in [0:16] do
      hb[GEN ^ i] := (i + 1 : Nat)
    let heapOut ← B.stackBuf 2
    keccak_cells hb[0:16] heapOut
    assert heapOut[0] == 51840480322923128489450997007565169922
    assert heapOut[1] == 33612726202150371068450760312134188472
    publish out[0] out[1]

/-- Messages of 135 and 136 bytes, on either side of a block's end; the second's digest asserted. -/
def keccakFullFinalBlock : TestProgram :=
  bare "keccak_full_final_block" do
    let m ← B.stackBuf 9
    counting m
    let one ← B.stackBuf 2
    keccak_cells m one (len := 135)
    let two ← B.stackBuf 2
    keccak_cells m two (len := 136)
    assert two[0] == 130804811289604742947188209148972184226
    assert two[1] == 120867053423954764924108221573135705778
    publish one[0] one[1]

/-- A two-cell frame run hashed with itself. -/
def keccakSelfHash : TestProgram :=
  bare "keccak_self_hash" do
    let a ← B.stackBuf 2
    a[0] := 5
    a[1] := 7
    let c ← B.stackBuf 2
    keccak a a c
    publish c[0] c[1]

/-- A 17-cell block pair absorbed unpadded into a 13-cell state, then a final block continuing it: the state in the heap (`heap`) or in frame cells. -/
def keccakState (name : String) (heap : Bool) : TestProgram :=
  bare name do
    let pair ← B.stackBuf 17
    counting pair
    let st : Cells ← if heap then (do let h ← B.heap 13; pure h[0:13]) else (do let r ← B.stackBuf 13; pure r)
    keccak_cells pair st (final := false)
    let out ← B.stackBuf 2
    keccak_cells [18, 19] out (state := st)
    publish out[0] out[1]

/-- `n` chained self-hashes of the cells `[5, 7]`: a `KECCAK` table of `n` rows. -/
def keccakSteps (n : Nat) : TestProgram :=
  bare s!"keccak_steps{n}" do
    let h ← B.stackBuf (2 * n + 2)
    h[0] := 5
    h[1] := 7
    for i in [0:n] do
      keccak h[2 * i : 2 * i + 2] h[2 * i : 2 * i + 2] h[2 * i + 2 : 2 * i + 4]
    publish h[2 * n] h[2 * n + 1]

/-- `hint_log2_ceil` of 8 hinted bits at the floor `floor`. -/
def log2Ceil (name : String) (floor : Nat) : TestProgram :=
  bare name do
    let bits ← B.heap 8
    hint_witness (← bits.slice 0 8) "bits"
    let mu ← hint_log2_ceil (← bits.slice 0 8) 8 floor
    publish mu 1

/-- What a debug print computed, without the print (the embedded language has none): the product `5·g` and a heap word. -/
def print : TestProgram :=
  bare "print" do
    let y ← val (5 * GEN)
    let b ← B.heap 2
    b[GEN ^ 0] := 3
    publish y b[GEN ^ 0]

/-- A range check at the constant bound `2^16`, `x = g^0`: its complement read sizes the memory. -/
def rangeCheckComplement65536 : TestProgram :=
  bare "range_check_complement_65536" do
    let x ← val (GEN ^ 0)
    assert log x < 65536
    publish x x

/-- A range check of `x = g^x0` at a hinted runtime bound. -/
def rangeCheckRuntime (name : String) (x0 : Nat) (pub : Bool) : TestProgram :=
  bare name do
    let nb ← B.stackBuf 1
    hint_witness nb "n"
    let x ← val (GEN ^ x0)
    assert log x < log nb[0]
    if pub then publish x x

/-- A range check whose two touched cells nothing writes. -/
def rangeCheckUnwritten : TestProgram :=
  bare "range_check_unwritten" do
    let x ← val (GEN ^ 300)
    assert log x < 400
    publish x x

/-- A heap word nothing stores to, read and used. -/
def unwrittenHeapRead : TestProgram :=
  bare "unwritten_heap_read" do
    let h ← B.heap 2
    let x ← val h[GEN ^ 0]
    let pub ← publicPtr
    pub[GEN ^ 0] := x * GEN

/-- `one()`: a hinted value asserted to be `1`. -/
guest_fn one : Word := do
  let x ← hint_witness "x"
  assert x == 1
  return x

/-- `one() ** 0`: the base is evaluated, so its assertion runs. -/
def zeroPowerBase : TestProgram :=
  bare "zero_power_base" (do discard one.call) [("one", [one])]

/-- The step counts `keccak_steps` is compiled at. -/
def keccakStepCounts : List Nat := [0, 1, 3, 512, 513]

/-- The programs of the VM's and the prover's tests. -/
def all : List TestProgram :=
  [duplexStep, bare "empty" (pure ()), failedAssert, fieldDiv, gPowerArrayIndex, heapBufRuntimeSize,
    hintedGpowPastTheRun, keccakCellsRun, keccakFullFinalBlock, keccakSelfHash,
    keccakState "keccak_state_heap" true] ++
  keccakStepCounts.map keccakSteps ++
  [keccakState "keccak_two_blocks" false, log2Ceil "log2_ceil" 0, log2Ceil "log2_ceil_floor" 5,
    print, rangeCheckComplement65536, rangeCheckRuntime "range_check_complement_runtime" 0 true,
    rangeCheckRuntime "range_check_past_the_prover" 5 false, rangeCheckUnwritten,
    unwrittenHeapRead, zeroPowerBase]

end LeanVMTests.Programs.Vm
