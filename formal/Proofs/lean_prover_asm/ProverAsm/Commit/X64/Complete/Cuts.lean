module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Commit.MerkleBuilderComplete

/-!
# `MerkleBuilder::complete`'s cuts

`complete(level, first, n)` (`ProverX64V3Clmul.Commit.MerkleBuilderComplete.code`) climbs a whole level to
the root (`.LMerkleBuilderComplete_2`, a `hash_many_from_state_uninit` per level, `_5`); else it climbs the
nodes `h = log2 max(n / 4, 1)` levels (`_10`), divides `first >> h` by the unit `min(1024, width)` (`div`, or
`divl` when it fits 32 bits, `_14`), adds `n >> h` to the unit's counter (`lock xadd`) and, on the unit's last
arrival, goes round again with the unit (`_8`), or climbs the whole level from it (`_2`). Four panics: a zero
`n` at the root (`_20`), a zero width (`_23`), a level or unit out of the counters' bounds (`_21`, `_22`).

The frame (region 0) is the six pushes, the 56 bytes below them and the callee's return slot: 112 bytes below
the return address, RSP 8 above the frame's base after the prologue. A local at `k(%rsp)` is at offset
`8 + k` of region 0. Region 1 is the builder's 328 bytes at RDI (ghost 5), read only. A cut's register holds no load: the
builder's leaf count `N` and nodes' buffer are the ghosts 42 and 43.

The divisions (`div`, which the executor does not follow) stop a walk; the walk goes on from the state
`step_div` leaves (`afterDiv`), RAX and RDX the ghosts `40` and `41`.

- `entry` (0);
- `c8` (21): the outer loop's head, `n` (RCX, ghost 20), `level` (RBP, 21), `first` (RBX, 22), the builder
  at `8(%rsp)` (R11);
- `c10` (44), `c10r` (73): the climb's loop, before and after `hash_many_from_state_uninit`: the level (RBP,
  26), its first node (RBX, 27) and count (R14, RSI; 28), the levels left (R15, 29), `2N` (RDX, R13; 30),
  `h` (23), `n`, `first`, `level + h` (24) and `(2N) >> cut` (25) at `16..48(%rsp)`;
- `c12` (82): after the climb, `h` (R13);
- `c15` (115): after a division: the unit's index (RAX, ghost 40), `first >> h` modulo the unit (RDX, 41),
  the unit (RSI, 31), `level + h` (RDI), its low six bits (R10, 32), `first >> h` (RBX, 33); the level's
  entry of the counters' outer box (region 2, ghost 36, at R8 + R9: the box (34) and `16 (level + h)` (35));
- `cX` (122): the `lock xadd` of the unit's counter (region 3, ghost 39, at R8 + 8 RAX: the level's counters
  (37) and the unit's index), RCX and R9 `n >> h` (38);
- `cXa` (123): right after it, R9 the counter's old value (44), the boundary after the arrival's atomic access;
- `c2` (133): the whole level's climb, `n` (RSI, 20) and `level` (RDI, 21);
- `c5` (147), `c5r` (168): its loop, before and after `hash_many_from_state_uninit`: the level (RBP, 26),
  the count (R13, RSI; 28), the levels left (R12, 29), `2N` (RDX, R15; 30), `(2N) >> cut` (RBX, 25).
-/

namespace ProverAsm.Commit.X64.Complete

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The frame: the six pushes, 56 bytes and the callee's return slot. -/
abbrev fsz : Nat := 112

/-- The entry: the frame, the builder (RDI, 328 bytes, read only). -/
def entry : Cut2 := Cut2.entry fsz [(5, 328)] [] [] 0 [1]

/-- The pushed callee-saved registers and the return address. -/
def pushW : List Write :=
  [⟨0, 112, 8, .var 16⟩, ⟨0, 104, 8, .var 7⟩, ⟨0, 96, 8, .var 15⟩, ⟨0, 88, 8, .var 14⟩,
    ⟨0, 80, 8, .var 13⟩, ⟨0, 72, 8, .var 12⟩, ⟨0, 64, 8, .var 1⟩]

/-- The builder's pointer at `8(%rsp)`. -/
def pW : List Write := pushW ++ [⟨0, 16, 8, .ptr 1 0⟩]

/-- The frame and the builder. -/
def rs2 : List (Nat × Nat) := [(17, fsz + 8), (5, 328)]

/-- A walk's writes: the frame below the return address. -/
def limF : List (Nat × Nat × Nat) := [(0, 0, fsz)]

/-- `N`, the builder's leaf count (its word at `256`), ghost 42: a cut's register is no load. -/
def nSym : Sym := .var 42

/-- The nodes' buffer (the builder's word at `248`), ghost 43. -/
def npSym : Sym := .var 43

/-- The outer loop's head. -/
def c8 : Cut2 where
  i := 21
  rs := rs2
  regs := [(.rsp, .ptr 0 8), (.r11, .ptr 1 0), (.rcx, .var 20), (.rbp, .var 21), (.rbx, .var 22),
    (.rdx, nSym)]
  words := pW
  dirty := limF
  ro := [1]

/-- The climb's locals: `h`, `n`, `first`, `level + h`, `(2N) >> cut`. -/
def climbW : List Write :=
  pW ++ [⟨0, 24, 8, .var 23⟩, ⟨0, 32, 8, .var 20⟩, ⟨0, 40, 8, .var 22⟩, ⟨0, 48, 8, .var 24⟩,
    ⟨0, 56, 8, .var 25⟩]

/-- The climb's loop head; `hash_many_from_state_uninit` returns to 73. -/
def c10 : Cut2 where
  i := 44
  rs := rs2
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 26), (.rbx, .var 27), (.r14, .var 28), (.rsi, .var 28),
    (.r15, .var 29), (.rdx, .var 30), (.r12, npSym)]
  words := climbW
  dirty := limF
  ro := [1]
  ret := 73

/-- After a level's `hash_many_from_state_uninit`. -/
def c10r : Cut2 where
  i := 73
  rs := rs2
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 26), (.rbx, .var 27), (.r14, .var 28), (.r15, .var 29),
    (.r13, .var 30), (.r12, npSym)]
  words := climbW
  dirty := limF
  ro := [1]

/-- After the climb: `h` (R13), `level + h` at `40(%rsp)`. -/
def c12 : Cut2 where
  i := 82
  rs := rs2
  regs := [(.rsp, .ptr 0 8), (.r11, .ptr 1 0), (.rcx, .var 20), (.rbx, .var 22), (.r13, .var 23),
    (.rdx, nSym)]
  words := pW ++ [⟨0, 48, 8, .var 24⟩]
  dirty := limF
  ro := [1]

/-- The registers after a division. -/
def divRegs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.r11, .ptr 1 0), (.rax, .var 40), (.rdx, .var 41), (.rsi, .var 31), (.rdi, .var 24),
    (.r10, .var 32), (.rbx, .var 33), (.r13, .var 23)]

/-- After a division: the level's entry of the counters' outer box (region 2, ghost 36, at R8 + R9), born. -/
def c15 : Cut2 where
  i := 115
  rs := rs2 ++ [(36, 16)]
  born := [2]
  regs := divRegs ++ [(.rcx, .var 20), (.r8, .var 34), (.r9, .var 35)]
  words := pW
  dirty := limF
  ro := [1, 2]
  aliases := [(.bin .add .W64 (.var 34) (.var 35), 2, 0), (.bin .add .W64 (.var 35) (.var 34), 2, 0)]

/-- The `lock xadd` of the unit's counter (region 3, ghost 39, at R8 + 8 RAX), born. -/
def cX : Cut2 where
  i := 122
  rs := rs2 ++ [(36, 16), (39, 8)]
  born := [2, 3]
  regs := divRegs ++ [(.rcx, .var 38), (.r8, .var 37), (.r9, .var 38)]
  words := pW
  dirty := limF
  ro := [1, 2]
  aliases := [(.bin .add .W64 (.var 37) (.bin .mul .W64 (.var 40) (.lit 8)), 3, 0)]

/-- Right after the `lock xadd`: R9 the counter's old value (ghost 44), the registers as at `cX`, the frame
and the builder: the walk from it reads neither the counters' outer box nor the counter (a claim accesses the
counters only by their atomic instructions). -/
def cXa : Cut2 where
  i := 123
  rs := rs2
  regs := divRegs ++ [(.rcx, .var 38), (.r8, .var 37), (.r9, .var 44)]
  words := pW
  dirty := limF
  ro := [1]

/-- The whole level's climb: `n` (RSI), `level` (RDI). -/
def c2 : Cut2 where
  i := 133
  rs := rs2
  regs := [(.rsp, .ptr 0 8), (.r11, .ptr 1 0), (.rsi, .var 20), (.rdi, .var 21), (.rdx, nSym)]
  words := pushW
  dirty := limF
  ro := [1]

/-- The whole level's loop head; `hash_many_from_state_uninit` returns to 168. -/
def c5 : Cut2 where
  i := 147
  rs := rs2
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 26), (.r13, .var 28), (.rsi, .var 28), (.r12, .var 29),
    (.rdx, .var 30), (.rbx, .var 25), (.r14, npSym)]
  words := pushW
  dirty := limF
  ro := [1]
  ret := 168

/-- After a level's `hash_many_from_state_uninit` of the whole level's climb. -/
def c5r : Cut2 where
  i := 168
  rs := rs2
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 26), (.r13, .var 28), (.r12, .var 29), (.r15, .var 30),
    (.rbx, .var 25), (.r14, npSym)]
  words := pushW
  dirty := limF
  ro := [1]

/-! ## The values the walks compute -/

/-- `2N`. -/
def twoNSym : Sym := .bin .add .W64 nSym nSym

/-- `(2N) >> cut`, the cut's byte of the builder zero-extended. -/
def aSym : Sym := .bin .shr .W64 twoNSym (.un (.zext .W8) .W32 (.load 1 264 1))

/-- `max(n >> 2, 1)`, by `cmp $1` and `adc $0`. -/
def mxSym : Sym :=
  .bin .add .W64 (.bin .shr .W64 (.var 20) (.lit 2))
    (.ite (.cmp .ult .W64 (.bin .shr .W64 (.var 20) (.lit 2)) (.lit 1)) (.lit 1) (.lit 0))

/-- `h = log2 max(n / 4, 1)`, by `bsr` (R13 kept on a zero source). -/
def hSym : Sym := .ite (.cmp .eq .W64 mxSym (.lit 0)) (.reg .r13) (.un .bsr .W64 mxSym)

/-- `level + h`. -/
def lhSym : Sym := .bin .add .W64 (.var 21) hSym

/-- The low six bits of `level + h`. -/
def r10Sym : Sym := .bin .and .W32 (.un .trunc .W32 (.var 24)) (.lit 63)

/-- `width(level + h) = N >> (level + h)`. -/
def wSym : Sym := .bin .shr .W64 nSym r10Sym

/-- The unit, `min(width, 1024)`. -/
def unitSym : Sym := .ite (.cmp .ult .W64 wSym (.lit 1024)) wSym (.lit 1024)

/-- `log2 n` at the whole level's climb, by `bsr` (R12 kept on a zero source). -/
def logSym : Sym := .ite (.cmp .eq .W64 (.var 20) (.lit 0)) (.reg .r12) (.un .bsr .W64 (.var 20))

/-- The panic blocks' starts (`_20`, `_21`, `_23`, `_22`), each walked on its own (`panic_walk`). -/
def panics : List Nat := [181, 184, 188, 191]

/-- The cuts' directives and the panic blocks'. -/
def cuts : List Nat := [21, 44, 73, 82, 115, 122, 133, 147, 168] ++ panics

end

end ProverAsm.Commit.X64.Complete
