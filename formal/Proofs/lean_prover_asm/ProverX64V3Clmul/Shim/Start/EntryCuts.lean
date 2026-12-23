module

public import ProverX64V3Clmul.Shim.Start.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Shim.Start.Cuts

/-!
# `start`'s phases A to E: the inner cuts and their walks

Directives of `ProverX64V3Clmul.Prove.LeanvmProverPinStart.code` (`Shim/Start/Cuts.lean`).
Ghosts `100` to `139` are these phases'.

**Phase A** (the eight `area` checks, directives `0` to `180`): a cut at each join of a check's two
sides (`.LBB19_10`, `_13`, `_17`, `_20`, `_25`, `_30`, `_34`, `_39`), the counts and pointers
loaded so far in registers or frame slots:

| ghost | value | where |
| --- | --- | --- |
| 100, 101 | the instructions' count, pointer (`8` if none) | RBP, R13 |
| 102, 103 | the hint records' count, pointer | RBX, R12 |
| 104, 105 | the arm sizes' count, pointer | R14, RAX (`384(%rsp)` at `.LBB19_39`) |
| 106, 107 | the names' bytes' count, pointer (`1` if none) | R11, R10; `200`, `184(%rsp)` |
| 108, 109 | the names' count, their byte counts' pointer | R9; `64`, `208(%rsp)` |
| 110, 111 | the stream records' count, pointer | R9, R10; `128`, `120(%rsp)` |
| 112, 113 | the value counts' count, pointer | R11; `312`, `176(%rsp)` |
| 114, 115 | the values' count, pointer | R8; `320`, `168(%rsp)` |

A failing check jumps to `.LBB19_2` (41) or `.LBB19_135` (201), cuts of the walks so that each
such path, dead under `InputAt`, stops there.
-/

namespace ProverX64V3Clmul.Shim.Start

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.LeanvmProverPinStart (code)

set_option Elab.async false

@[expose] public section

/-- The arguments' registers: `res`, the input, the output. -/
def argRegs : List (Reg64 × Sym) := [(.rdi, .ptr 1 0), (.rsi, .ptr 2 0), (.rdx, .ptr 3 0)]

/-- **A cut of phase A** at directive `i`: the base regions, the pushes, the GOT slot, the empty
table, the output's zeroed words (not yet the arguments' slots), the arguments' registers. -/
def mkA (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) : Cut2 where
  i := i
  rs := baseRs
  regs := (.rsp, .ptr 0 8) :: argRegs ++ regs
  words := pushW ++ gotWords 3 gotSyms ++ tableW ++ outW ++ words
  dirty := dirty0
  labels := labsIdx
  ro := roBase

/-- `.LBB19_10` (50): the instructions checked. -/
def a10 : Cut2 := mkA 50 [(.rbp, .var 100), (.r13, .var 101), (.rbx, .var 102)] []

/-- `.LBB19_13` (63): the hint records checked. -/
def a13 : Cut2 :=
  mkA 63 [(.rbp, .var 100), (.r13, .var 101), (.rbx, .var 102), (.r12, .var 103)] []

/-- `.LBB19_17` (80): the arm sizes checked. -/
def a17 : Cut2 :=
  mkA 80 [(.rbp, .var 100), (.r13, .var 101), (.rbx, .var 102), (.r12, .var 103),
    (.r14, .var 104), (.rax, .var 105)] []

/-- `.LBB19_20` (91): the names' bytes checked. -/
def a20 : Cut2 :=
  mkA 91 [(.rbp, .var 100), (.r13, .var 101), (.rbx, .var 102), (.r12, .var 103),
    (.r14, .var 104), (.rax, .var 105), (.r11, .var 106), (.r10, .var 107)] []

/-- `.LBB19_25` (112): the names' byte counts checked. -/
def a25 : Cut2 :=
  mkA 112 [(.rbp, .var 100), (.r13, .var 101), (.rbx, .var 102), (.r12, .var 103),
    (.r14, .var 104), (.rax, .var 105), (.r11, .var 106), (.r10, .var 107)]
    [slotW 64 (.var 108), slotW 208 (.var 109)]

/-- `.LBB19_30` (132): the stream records checked. -/
def a30 : Cut2 :=
  mkA 132 [(.rbp, .var 100), (.r13, .var 101), (.rbx, .var 102), (.r12, .var 103),
    (.r14, .var 104), (.rax, .var 105), (.r9, .var 110), (.r10, .var 111)]
    [slotW 64 (.var 108), slotW 208 (.var 109), slotW 200 (.var 106), slotW 184 (.var 107)]

/-- `.LBB19_34` (151): the value counts checked. -/
def a34 : Cut2 :=
  mkA 151 [(.rbp, .var 100), (.r13, .var 101), (.rbx, .var 102), (.r12, .var 103),
    (.r14, .var 104), (.rax, .var 105), (.r9, .var 110), (.r10, .var 111), (.r11, .var 112)]
    [slotW 64 (.var 108), slotW 208 (.var 109), slotW 200 (.var 106), slotW 184 (.var 107),
      slotW 176 (.var 113)]

/-- The frame's words past phase A: the names' counts and pointers, the streams'. -/
def areaW : List Write :=
  [slotW 64 (.var 108), slotW 208 (.var 109), slotW 200 (.var 106), slotW 184 (.var 107),
    slotW 120 (.var 111), slotW 128 (.var 110), slotW 176 (.var 113), slotW 312 (.var 112),
    slotW 168 (.var 115), slotW 320 (.var 114)]

/-- **Phase A's end** (`.LBB19_39`, 180): the areas checked, the arguments saved. -/
def a39 : Cut2 :=
  mk 180 [(.rbp, .var 100), (.r13, .var 101), (.rbx, .var 102), (.r12, .var 103),
    (.r14, .var 104), (.rax, .var 105)] areaW

/-- Phase A's cuts, and the failures' labels `.LBB19_2` (41) and `.LBB19_135` (201). -/
def cutsA : List Nat := [41, 50, 63, 80, 91, 112, 132, 151, 180, 201]

sym_walk wEntry := run code jt cutsA entry.i entry.S
sym_walk wA10 := run code jt cutsA a10.i a10.S
sym_walk wA13 := run code jt cutsA a13.i a13.S
sym_walk wA17 := run code jt cutsA a17.i a17.S
sym_walk wA20 := run code jt cutsA a20.i a20.S
sym_walk wA25 := run code jt cutsA a25.i a25.S
sym_walk wA30 := run code jt cutsA a30.i a30.S
sym_walk wA34 := run code jt cutsA a34.i a34.S

end

end ProverX64V3Clmul.Shim.Start
