module

public import ProverAsm.Witness.X64.Lanes.Tpl
public import ProverAsm.Heavy
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.RunClosure1Closure0
public import Bridge.ProverAsm.Statement.Keccak.Contracts
public meta import ProverAsm.Witness.X64.Lanes.Tpl
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.RunClosure1Closure0
public meta import Bridge.ProverAsm.Statement.Keccak.Contracts

/-!
# The walks of a round of `block`'s loop

A round (`RoundSpec`, directives `586` to `718` of `run`'s trampoline) on the executor, cut where a
loop's head or a call is:

- `wA` (`586` to the call of `linear`), on `aT`: region 0 the frame and the 8 bytes below it (the
  return address the call pushes), the frame's words `0` (the state, ghost 22) and `8` (`u`, ghost
  23); RSP the aligned frame;
- `wB` (`linear`'s return `callRet` to χ's lane loop `chiAt`), on `bT`: the capacity word `-1` (no
  extent: the copy into the extent skipped), the frame's word `64` (the state plus 32, ghost 24);
- `headWalk` (`chiAt` to χ's word loop `chiInner`, for each lane `L < 25`), on `hT L`: region 0 `u`,
  R12 `u + 32`, RDX `L`; RSI and RDI the lanes `L + 1` and `L + 2` along the row (`alongLane`), as
  the code computes them with `mulx` and `imul`;
- `wI` (one iteration of χ's word loop), on `iT`: the 64 bytes the iteration writes in the state
  (region 0) and the 64 bytes of `u` it reads at lane `L`, `L + 1` and `L + 2` along the row (regions
  1 to 3), addressed from RAX, RCX, RSI, RDI (ghosts 30 to 33) and the offset R8 (ghost 34); back to
  the word loop, to the lane loop, or out to ι (`iotaEntry`);
- `wR0` (`iotaEntry` to ι's loop `iotaAt`), on `r0T`: the round R13 (ghost 41) below 25;
- `wRL` (one iteration of ι's loop), on `rlT`: the 64 bytes of the state's position RAX (ghost 40,
  region 0), the round constant `RC[r - 1]` (region 1) and the frame's word `0` (region 2, the
  state's address, ghost 50); YMM1 the environment's (the code sets it to all ones).

The facts the proofs read off the walks' leaves (`wI_bytes`, `wRL_regs`, ...) are checked here, by
the kernel on the literal states: a module that imports this one sees the states' names only.
-/

namespace ProverAsm.Witness.X64.Tramp.Round

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Witness.X64.Lanes
open ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0
open ProverAsm.Statement.Keccak (rcLabel)

@[expose] public section

/-- The frame and the 8 bytes below it. -/
def frameSize : Nat := 1320

/-- `linear`'s return. -/
def callRet : Nat := 592

/-- χ's lane loop's head, `.LBB213_66`. -/
def chiAt : Nat := 645

/-- χ's word loop's head, `.LBB213_67`. -/
def chiInner : Nat := 673

/-- After χ: the check of the round against 25, then ι. -/
def iotaEntry : Nat := 690

/-- ι's loop's head, `.LBB213_71`. -/
def iotaAt : Nat := 695

/-- The round's end, `.LBB213_75`. -/
def roundEnd : Nat := 718

/-- The lane `k` along the row from lane `L`. -/
def alongLane (L k : Nat) : Nat := (L % 5 + k) % 5 + 5 * (L / 5)

def aT : Tpl where
  sizes := [frameSize]
  regs := [(.rsp, .ptr 0 8)]
  known := [⟨0, 8, 8, .var 22⟩, ⟨0, 16, 8, .var 23⟩]

def bT : Tpl where
  sizes := [frameSize]
  ro := [0]
  regs := [(.rsp, .ptr 0 8)]
  known := [⟨0, 48, 8, .lit 18446744073709551615⟩, ⟨0, 72, 8, .var 24⟩]

def hT (L : Nat) : Tpl where
  sizes := [102400]
  ro := [0]
  regs := [(.rdx, .lit L), (.r12, .ptr 0 32), (.r14, .lit 0)]

def iT : Tpl where
  sizes := [64, 64, 64, 64]
  ro := [1, 2, 3]
  regs := [(.rax, .var 30), (.rcx, .var 31), (.rsi, .var 32), (.rdi, .var 33), (.r8, .var 34),
    (.rdx, .var 35)]
  aliases := [(.bin .add .W64 (.var 30) (.var 34), 0, 32), (.bin .add .W64 (.var 31) (.var 34), 1, 32),
    (.bin .add .W64 (.var 32) (.var 34), 2, 32), (.bin .add .W64 (.var 33) (.var 34), 3, 32)]

def r0T : Tpl where
  sizes := []
  regs := [(.r13, .var 41)]
  bounds := [(.var 41, 25)]

/-- The round constant's address: `RC + 8·r - 8`. -/
def rcAddr : Sym :=
  .bin .add .W64 (.bin .add .W64 (.label rcLabel) (.bin .mul .W64 (.var 41) (.lit 8))) (.lit 18446744073709551608)

/-- The address of the state's position RAX: `state + 64·RAX`. -/
def posAddr : Sym := .bin .add .W64 (.var 50) (.bin .shl .W64 (.var 40) (.lit 6))

def rlT : Tpl where
  sizes := [64, 8, 8]
  ro := [1, 2]
  regs := [(.rsp, .ptr 2 0), (.r13, .var 41), (.rax, .var 40), (.rcx, .lit 64)]
  known := [⟨2, 0, 8, .var 50⟩]
  aliases := [(rcAddr, 1, 0), (posAddr, 0, 0)]
  vregs := [(.mm1, (List.range 8).map (.vreg .mm1 ·))]

/-- The word an iteration writes at offset `o` of its 64 bytes: the word of `u` at lane `L`, XOR the
complement of lane `L + 1`'s AND lane `L + 2`'s. -/
def chiSym (o : Nat) : Sym :=
  .bin .xor .W64 (.bin .and .W64 (.un .not .W64 (.load 2 o 8)) (.load 3 o 8)) (.load 1 o 8)

/-- The registers χ's loops keep. -/
def chiKept : List Reg64 := [.rbx, .rsp, .rbp, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

/-- The registers ι's loop keeps. -/
def iotaKept : List Reg64 := [.rbx, .rsi, .rsp, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

/-- A lane of YMM1 after `vpcmpeqd %ymm1, %ymm1, %ymm1`, as the executor writes it. -/
def onesLane (j : Nat) : Sym :=
  .bin .or .W64
    (.un .trunc .W32 (.ite (.cmp .eq .W32 (.un .trunc .W32 (.vreg .mm1 j)) (.un .trunc .W32 (.vreg .mm1 j)))
      (.lit 4294967295) (.lit 0)))
    (.bin .shl .W64 (.ite (.cmp .eq .W32 (.bin .shr .W64 (.vreg .mm1 j) (.lit 32))
      (.bin .shr .W64 (.vreg .mm1 j) (.lit 32))) (.lit 4294967295) (.lit 0)) (.lit 32))

/-- What the lane loop's head walk leaves for lane `L`: one leaf at the word loop, no write, RSI and
RDI lanes `L + 1` and `L + 2` of `u` plus 32, R8 zero, the other registers the template's. -/
def headOk (L : Nat) : Option (List Leaf) → Bool
  | some [⟨[], S, .at 673⟩] =>
    S.mem.isEmpty &&
      S.reg .rsi == some (.ptr 0 ((32 + 4096 * alongLane L 1 : Nat) : Int)) &&
      S.reg .rdi == some (.ptr 0 ((32 + 4096 * alongLane L 2 : Nat) : Int)) &&
      S.reg .r8 == some (.lit 0) &&
      allRegs.all fun r ↦ decide (r = .rsi ∨ r = .rdi ∨ r = .r8) || S.reg r == (hT L).S.reg r
  | _ => false

end

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

public section

sym_walk wA := run code (jumpTable code) [] 586 aT.S

sym_walk wB := run code (jumpTable code) [chiAt] callRet bT.S

sym_walk wI := run code (jumpTable code) [chiInner, chiAt, iotaEntry] chiInner iT.S

sym_walk wR0 := run code (jumpTable code) [iotaAt] iotaEntry r0T.S

sym_walk wRL := run code (jumpTable code) [iotaAt, roundEnd] iotaAt rlT.S

/-! ## The walks' leaves, by the kernel on the literal states -/

theorem wI_bytes : ∀ i < 64, findWrite 0 i wI.S0.mem = some (chiSym (8 * (i / 8)), i % 8) := by
  decide +kernel

theorem wI_mem : wI.S1.mem = wI.S0.mem := by decide +kernel

theorem wI_within : writesWithin wI.S0 [(0, 0, 64)] = true := by decide +kernel

theorem wI_regs0 : wI.S0.reg .rax = some (.var 30) ∧ wI.S0.reg .rcx = some (.var 31) ∧
    wI.S0.reg .rsi = some (.var 32) ∧ wI.S0.reg .rdi = some (.var 33) ∧
    wI.S0.reg .r8 = some (.bin .add .W64 (.lit 64) (.var 34)) ∧ wI.S0.reg .rdx = some (.var 35) ∧
    ∀ r ∈ chiKept, wI.S0.reg r = some (.reg r) := by
  decide +kernel

theorem wI_regs1 : wI.S1.reg .rax = some (.bin .add .W64 (.lit 4096) (.var 30)) ∧
    wI.S1.reg .rcx = some (.bin .add .W64 (.lit 4096) (.var 31)) ∧
    wI.S1.reg .r8 = some (.bin .add .W64 (.lit 64) (.var 34)) ∧
    wI.S1.reg .rdx = some (.bin .add .W64 (.var 35) (.lit 1)) ∧
    ∀ r ∈ chiKept, wI.S1.reg r = some (.reg r) := by
  decide +kernel

theorem wRL_bytes : ∀ i < 64, findWrite 0 i wRL.S3.mem =
    some (.bin .xor .W64 (onesLane (i / 8 % 4)) (.load 0 (8 * (i / 8)) 8), i % 8) := by
  decide +kernel

theorem wRL_within : writesWithin wRL.S3 [(0, 0, 64)] = true := by decide +kernel

theorem wRL_nil : wRL.S0.mem = [] ∧ wRL.S1.mem = [] := by decide +kernel

theorem wRL_regs : wRL.S0.reg .rax = some (.var 40) ∧ wRL.S0.reg .r13 = some (.var 41) ∧
    wRL.S0.reg .rsp = some (.ptr 2 0) ∧ wRL.S0.reg .rcx = some (.lit 64) ∧
    wRL.S1.reg .rax = some (.bin .add .W64 (.var 40) (.lit 1)) ∧ wRL.S1.reg .rcx = some (.lit 64) ∧
    wRL.S3.reg .rax = some (.bin .add .W64 (.var 40) (.lit 1)) ∧
    wRL.S3.reg .rcx = some (.ite (.not (.cmp .ult .W64 (.bin .add .W64 (.var 40) (.lit 1)) (.lit 65)))
      (.bin .add .W64 (.var 40) (.lit 1)) (.lit 64)) ∧
    (∀ r ∈ iotaKept, r ≠ .rsp → r ≠ .r13 →
      wRL.S0.reg r = some (.reg r) ∧ wRL.S1.reg r = some (.reg r) ∧ wRL.S3.reg r = some (.reg r)) ∧
    wRL.S1.reg .rsp = some (.ptr 2 0) ∧ wRL.S3.reg .rsp = some (.ptr 2 0) ∧
    wRL.S1.reg .r13 = some (.var 41) ∧ wRL.S3.reg .r13 = some (.var 41) := by
  decide +kernel

theorem wR0_regs : wR0.S1.reg .rax = some (.lit 0) ∧ wR0.S1.reg .rcx = some (.lit 64) ∧
    wR0.S1.mem = [] ∧ ∀ r ∈ iotaKept, wR0.S1.reg r = some (if r = .r13 then .var 41 else .reg r) := by
  decide +kernel

theorem wA_facts : wA.S0.reg .rsp = some (.ptr 0 0) ∧ wA.S0.reg .rdi = some (.var 22) ∧
    wA.S0.reg .rsi = some (.var 23) ∧ wA.S0.reg .r13 = some (.reg .rbx) ∧
    (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r14], wA.S0.reg r = some (.reg r)) ∧
    writesWithin wA.S0 [(0, 0, 8)] = true := by
  decide +kernel

theorem wB_facts : wB.S0.reg .rax = some (.var 24) ∧
    wB.S0.reg .rbx = some (.bin .add .W64 (.reg .r13) (.lit 1)) ∧
    wB.S0.reg .rcx = some (.reg .r12) ∧ wB.S0.reg .rdx = some (.lit 0) ∧
    wB.S0.reg .rsp = some (.ptr 0 8) ∧
    (∀ r ∈ [Reg64.rbp, .r12, .r13, .r14], wB.S0.reg r = some (.reg r)) ∧ wB.S0.mem = [] := by
  decide +kernel

/-- **The lane loop's head**, for every lane. -/
theorem headWalk_ok : ∀ L < 25, headOk L (run code (jumpTable code) [chiInner] chiAt (hT L).S) = true := by
  heavy_decide

end

end ProverAsm.Witness.X64.Tramp.Round
