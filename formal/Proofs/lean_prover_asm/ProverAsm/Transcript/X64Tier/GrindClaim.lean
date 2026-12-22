module

public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Transcript.X64Tier.GrindClaimCmpxchg
public import Bridge.ProverX64V3Clmul.Code.Transcript.FiatShamirProverFiatShamirStateClosure0
public meta import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Transcript.X64Tier.GrindClaimCmpxchg
public meta import Bridge.ProverX64V3Clmul.Code.Transcript.FiatShamirProverFiatShamirStateClosure0

/-!
# The grind closure's cuts and walks

`parallel::find_first`'s closure inside `FiatShamirState::grind` (`grindClaimSym`), by the cuts of
`Elf.X64.Sym.Cfg.At2`. Its frame (region 0, ghost 17 its base) is the 64 bytes below the entry's RSP
and the return address: the pushed RAX at 8, RBX at 16, R12 to R15 at 24 to 48, RBP at 56, the
return address at 64, and the call's return slot at 0. Below it is the outer memory, the stack of
`first_nonce`.

The ghosts: 18 the task `i`, 19 the end of the range (`max start stop`), 20 the window's context
`ctx`, 21 `best`, 22 the inner environment, 23 the window's first batch's address, 26 the lane's
address, 28 the bits' address, 29 `first_nonce`'s tag.

- `entry`: the frame and the environment at RDI (region 1, read-only); the walk reaches the loop's
  head (directive 16) with R15 and R13 the environment's two words;
- `head0`, `head1`, `head`: the loop's head, its regions found one level of pointers at a time
  (`best` and `ctx` from the environment, the inner environment and the window from `ctx`, the lane
  and the bits from the inner environment); the read-only regions may overlap;
- from `head` the walk returns (the range is done, or `best` is at or below the task) or calls
  `first_nonce` (`after`, directive 38);
- from `after` the walk goes back to `head` (no hit) or stops at the `lock cmpxchg` (directive 46),
  which `cmpxchgEq` steps (`stCas`); from there the walk returns.
-/

namespace ProverAsm.Transcript.X64Tier.GrindClaim

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Transcript.FiatShamirProverFiatShamirStateClosure0 (code)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- The frame's words: the pushed callee-saved registers and the return address. -/
def words : List Write :=
  [⟨0, 16, 8, .var 1⟩, ⟨0, 24, 8, .var 12⟩, ⟨0, 32, 8, .var 13⟩, ⟨0, 40, 8, .var 14⟩,
    ⟨0, 48, 8, .var 15⟩, ⟨0, 56, 8, .var 7⟩, ⟨0, 64, 8, .var 16⟩]

/-- The registers the loop keeps: RBX the end, R15 `best`, R13 `ctx`, RBP all ones, RSP. -/
def keep : List (Reg64 × Sym) :=
  [(.rbx, .var 19), (.r15, .var 21), (.r13, .var 20), (.rbp, .lit 18446744073709551615),
    (.rsp, .ptr 0 8)]

/-- The entry: the frame, the environment at RDI (16 bytes, read-only). -/
def entry : Cut2 := Cut2.entry 64 [(Reg64.rdi.idx, 16)] [] [] 0 [1]

/-- The head, first: the environment, `best` and `ctx`. -/
def head0 : Cut2 where
  i := 16
  rs := [(17, 72), (5, 16), (21, 8), (20, 16)]
  regs := (.r14, .var 18) :: keep
  words := words
  aliases := [(.var 21, 2, 0), (.var 20, 3, 0)]
  ro := [1, 3]
  dirty := [(0, 0, 64)]

/-- The head, second: `best`, `ctx`, the inner environment and the window. -/
def head1 : Cut2 where
  i := 16
  rs := [(17, 72), (21, 8), (20, 16), (22, 24), (23, 8)]
  regs := (.r14, .var 18) :: keep
  words := words
  aliases := [(.var 21, 1, 0), (.var 20, 2, 0)]
  ro := [2, 3, 4]
  dirty := [(0, 0, 64)]

/-- The regions of the loop. -/
def loopRs : List (Nat × Nat) := [(17, 72), (21, 8), (20, 16), (22, 24), (23, 8), (26, 8), (28, 1)]

/-- The loop's aliases: the registers and the pointers it loads. -/
def loopAl : List (Sym × Nat × Int) :=
  [(.var 21, 1, 0), (.var 20, 2, 0), (.load 2 0 8, 3, 0), (.load 2 8 8, 4, 0), (.load 3 8 8, 5, 0),
    (.load 3 16 8, 6, 0)]

/-- **The loop's head** (directive 16): R14 the task (ghost 18). The walk's call returns to 38. -/
def head : Cut2 where
  i := 16
  rs := loopRs
  regs := (.r14, .var 18) :: keep
  words := words
  aliases := loopAl
  ro := [2, 3, 4, 5, 6]
  dirty := [(0, 0, 64)]
  ret := 38

/-- **After `first_nonce`** (directive 38): RAX its tag (ghost 29), R12 the task, R14 the next. -/
def after : Cut2 where
  i := 38
  rs := loopRs
  regs := (.rax, .var 29) :: (.r12, .var 18) :: (.r14, .bin .add .W64 (.var 18) (.lit 1)) :: keep
  words := words
  aliases := loopAl
  ro := [2, 3, 4, 5, 6]
  dirty := [(0, 0, 64)]

/-- The `lock cmpxchg` (directive 46): RCX into `best`, RAX its old word. -/
def casSrc : Reg .W64 := .low .rcx .W64

/-- Its address, `(%r15)`. -/
def casAddr : AddrExpr := { base := some (.reg .r15), idx := none, disp := .int64 0 }

theorem drop_cas : code.drop 46 =
    .instr (.regular .W64 .W64 (.lock (.cmpxchg casSrc) casAddr)) :: code.drop 47 := by
  decide +kernel

sym_walk wEntry := run code (jumpTable code) [16] entry.i entry.S
sym_walk wHead := run code (jumpTable code) [16] head.i head.S
sym_walk wAfter := run code (jumpTable code) [16, 46] after.i after.S

/-- The state after the `lock cmpxchg`. -/
def casS : SState := ((cmpxchgEq wAfter.S1 casSrc casAddr).getD (init []))

theorem cmpxchg_after : cmpxchgEq wAfter.S1 casSrc casAddr = some casS := by decide +kernel

sym_walk wCas := run code (jumpTable code) [42] 47 casS

end

end ProverAsm.Transcript.X64Tier.GrindClaim
