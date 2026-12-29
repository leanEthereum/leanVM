module

public import ProverAsm.Witness.X64.Tramp.Round.Walks
public import ProverAsm.Witness.X64.BlockLanes.Cuts
public meta import ProverAsm.Witness.X64.Tramp.Round.Walks
public meta import ProverAsm.Witness.X64.BlockLanes.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessBlockLanesInto

/-!
# The walks of a round of `block_lanes_into`'s loop

A round (`BlRoundSpec`, directives `460` to `590` of `block_lanes_into`) is `run`'s round
(`ProverAsm.Witness.X64.Tramp.Round.Walks`) compiled again: the state in R13 (not in the frame), `u`
plus `32` in R15, the round in R12 then R14; χ's word loop is the same code (the template `iT`,
the writes `chiSym`), its lane loop's head reads `u + 32` from R15 and zeroes R9; ι's loop reads the
state from R13. Cut where a loop's head or a call is:

- `bwA` (`460` to `linear`'s call), on `baT`: region 0 the frame and the 8 bytes below it, the frame's
  word `16` (`u`, ghost 23); R13 the state (ghost 22);
- `bwB` (`linear`'s return `466` to χ's lane loop `517`), on `bbT`: the slot's tag `0` (no slot: the
  copy into it skipped), the frame's word `120` (the state plus 32, ghost 24);
- the lane loop's head (`517` to `546`, for each lane `L < 25`), on `bhT L`: region 0 `u`, R15
  `u + 32`, RDX `L`;
- `bwI` (an iteration of χ's word loop), on `iT`: as `run`'s; back to the word loop, to the lane
  loop, or out to ι (`563`);
- `bwR0` (`563` to ι's loop `568`), on `br0T`: the round R14 (ghost 41) below 25;
- `bwRL` (an iteration of ι's loop), on `brlT`: the 64 bytes of the state's position RAX (ghost 40,
  region 0) from R13 (ghost 50), the round constant (region 1).
-/

namespace ProverAsm.Witness.X64.BlockLanes.Into

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Witness.X64.Lanes
open ProverAsm.Witness.X64.Tramp.Round (iT chiSym alongLane onesLane rcAddr posAddr)
open ProverX64V3Clmul.KeccakGkr.WitnessBlockLanesInto

@[expose] public section

/-- `linear`'s return. -/
def bCallRet : Nat := 466

/-- χ's lane loop's head, `.LBB207_54`. -/
def bChiAt : Nat := 517

/-- χ's word loop's head, `.LBB207_55`. -/
def bChiInner : Nat := 546

/-- After χ: the check of the round against 25, then ι. -/
def bIotaEntry : Nat := 563

/-- ι's loop's head, `.LBB207_59`. -/
def bIotaAt : Nat := 568

/-- The round's end, `.LBB207_63`. -/
def bRoundEnd : Nat := 590

def baT : Tpl where
  sizes := [1256]
  regs := [(.rsp, .ptr 0 8), (.r13, .var 22)]
  known := [⟨0, 24, 8, .var 23⟩]

def bbT : Tpl where
  sizes := [1256]
  ro := [0]
  regs := [(.rsp, .ptr 0 8)]
  known := [⟨0, 72, 8, .lit 0⟩, ⟨0, 128, 8, .var 24⟩]

def bhT (L : Nat) : Tpl where
  sizes := [102400]
  ro := [0]
  regs := [(.rdx, .lit L), (.r15, .ptr 0 32)]

def br0T : Tpl where
  sizes := []
  regs := [(.r14, .var 41)]
  bounds := [(.var 41, 25)]

def brlT : Tpl where
  sizes := [64, 8]
  ro := [1]
  regs := [(.r13, .var 50), (.r14, .var 41), (.rax, .var 40), (.rcx, .lit 64)]
  aliases := [(rcAddr, 1, 0), (posAddr, 0, 0)]
  vregs := [(.mm1, (List.range 8).map (.vreg .mm1 ·))]

/-- The registers χ's loops keep. -/
def bChiKept : List Reg64 := [.rbx, .rsp, .rbp, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

/-- The registers ι's loop keeps. -/
def bIotaKept : List Reg64 := [.rbx, .rsi, .rsp, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

/-- What the lane loop's head walk leaves for lane `L`: one leaf at the word loop, no write, RSI and
RDI lanes `L + 1` and `L + 2` of `u` plus 32, R8 and R9 zero, the other registers the template's. -/
def bHeadOk (L : Nat) : Option (List Leaf) → Bool
  | some [⟨[], S, .at 546⟩] =>
    S.mem.isEmpty &&
      S.reg .rsi == some (.ptr 0 ((32 + 4096 * alongLane L 1 : Nat) : Int)) &&
      S.reg .rdi == some (.ptr 0 ((32 + 4096 * alongLane L 2 : Nat) : Int)) &&
      S.reg .r8 == some (.lit 0) && S.reg .r9 == some (.lit 0) &&
      allRegs.all fun r ↦ decide (r = .rsi ∨ r = .rdi ∨ r = .r8 ∨ r = .r9) ||
        S.reg r == (bhT L).S.reg r
  | _ => false

end

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

public section

sym_walk bwA := run code jt [] 460 baT.S

sym_walk bwB := run code jt [bChiAt] bCallRet bbT.S

sym_walk bwI := run code jt [bChiInner, bChiAt, bIotaEntry] bChiInner iT.S

sym_walk bwR0 := run code jt [bIotaAt] bIotaEntry br0T.S

sym_walk bwRL := run code jt [bIotaAt, bRoundEnd] bIotaAt brlT.S

/-! ## The walks' leaves, by the kernel on the literal states -/

theorem bwI_bytes : ∀ i < 64, findWrite 0 i bwI.S0.mem = some (chiSym (8 * (i / 8)), i % 8) := by
  decide +kernel

theorem bwI_mem : bwI.S1.mem = bwI.S0.mem := by decide +kernel

theorem bwI_within : writesWithin bwI.S0 [(0, 0, 64)] = true := by decide +kernel

theorem bwI_regs0 : bwI.S0.reg .rax = some (.var 30) ∧ bwI.S0.reg .rcx = some (.var 31) ∧
    bwI.S0.reg .rsi = some (.var 32) ∧ bwI.S0.reg .rdi = some (.var 33) ∧
    bwI.S0.reg .r8 = some (.bin .add .W64 (.lit 64) (.var 34)) ∧ bwI.S0.reg .rdx = some (.var 35) ∧
    ∀ r ∈ bChiKept, bwI.S0.reg r = some (.reg r) := by
  decide +kernel

theorem bwI_regs1 : bwI.S1.reg .rax = some (.bin .add .W64 (.lit 4096) (.var 30)) ∧
    bwI.S1.reg .rcx = some (.bin .add .W64 (.lit 4096) (.var 31)) ∧
    bwI.S1.reg .r8 = some (.bin .add .W64 (.lit 64) (.var 34)) ∧
    bwI.S1.reg .rdx = some (.bin .add .W64 (.var 35) (.lit 1)) ∧
    ∀ r ∈ bChiKept, bwI.S1.reg r = some (.reg r) := by
  decide +kernel

theorem bwRL_bytes : ∀ i < 64, findWrite 0 i bwRL.S3.mem =
    some (.bin .xor .W64 onesLane (.load 0 (8 * (i / 8)) 8), i % 8) := by
  decide +kernel

theorem bwRL_within : writesWithin bwRL.S3 [(0, 0, 64)] = true := by decide +kernel

theorem bwRL_nil : bwRL.S0.mem = [] ∧ bwRL.S1.mem = [] := by decide +kernel

theorem bwRL_regs : bwRL.S0.reg .rax = some (.var 40) ∧ bwRL.S0.reg .rcx = some (.lit 64) ∧
    bwRL.S1.reg .rax = some (.bin .add .W64 (.var 40) (.lit 1)) ∧ bwRL.S1.reg .rcx = some (.lit 64) ∧
    bwRL.S3.reg .rax = some (.bin .add .W64 (.var 40) (.lit 1)) ∧
    bwRL.S3.reg .rcx = some (.ite (.not (.cmp .ult .W64 (.bin .add .W64 (.var 40) (.lit 1)) (.lit 65)))
      (.bin .add .W64 (.var 40) (.lit 1)) (.lit 64)) ∧
    ∀ r ∈ bIotaKept, bwRL.S0.reg r = brlT.S.reg r ∧ bwRL.S1.reg r = brlT.S.reg r ∧
      bwRL.S3.reg r = brlT.S.reg r := by
  decide +kernel

theorem bwR0_regs : bwR0.S1.reg .rax = some (.lit 0) ∧ bwR0.S1.reg .rcx = some (.lit 64) ∧
    bwR0.S1.mem = [] ∧ ∀ r ∈ bIotaKept, bwR0.S1.reg r = some (if r = .r14 then .var 41 else .reg r) := by
  decide +kernel

theorem bwA_facts : bwA.S0.reg .rsp = some (.ptr 0 0) ∧ bwA.S0.reg .rdi = some (.var 22) ∧
    bwA.S0.reg .rsi = some (.var 23) ∧ bwA.S0.reg .r14 = some (.reg .r12) ∧
    bwA.S0.reg .r13 = some (.var 22) ∧
    (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r15], bwA.S0.reg r = some (.reg r)) ∧
    writesWithin bwA.S0 [(0, 0, 8)] = true := by
  decide +kernel

theorem bwB_facts : bwB.S0.reg .rax = some (.var 24) ∧
    bwB.S0.reg .r12 = some (.bin .add .W64 (.reg .r14) (.lit 1)) ∧
    bwB.S0.reg .rcx = some (.reg .r15) ∧ bwB.S0.reg .rdx = some (.lit 0) ∧
    bwB.S0.reg .rsp = some (.ptr 0 8) ∧
    (∀ r ∈ [Reg64.rbx, .rbp, .r13, .r14, .r15], bwB.S0.reg r = some (.reg r)) ∧ bwB.S0.mem = [] := by
  decide +kernel

/-- **The lane loop's head**, for every lane. -/
theorem bHeadWalk_ok : ∀ L < 25, bHeadOk L (run code jt [bChiInner] bChiAt (bhT L).S) = true := by
  decide +kernel

end

end ProverAsm.Witness.X64.BlockLanes.Into
