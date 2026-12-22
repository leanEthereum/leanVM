module

public import ProverAsm.Witness.X64.Lanes.Tpl
public meta import ProverAsm.Witness.X64.Lanes.Tpl
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Witness.Closure0Closure24
public meta import Bridge.ProverX64V3Clmul.Code.Witness.Closure0Closure24

/-!
# `Arith`'s fill's trampoline, run by the symbolic executor (x86-64)

The walks of `Closure0Closure24.code` outside the block closure's piece (`arithHd` to `arithTl`), each from a
directive of `code` (0-based, `code[i]?`, not a line of the `.s` file) to the next cuts. Region `0` of every walk but
the streaming loop's is the frame from 8 below RSP (the slot a call pushes its return address to): RSP is its offset
`8`, the code's frame offset `o` its offset `o + 8`, the six pushes and the return address at its top (`FR`).

- `w0`, the entry: the pushes, the stack probe, `start ≥ stop` to the epilogue (`814`), else the environment's five
  words and the task's frame words stored, to a task's head (`47`);
- `w47`, a task's head: `min 32 (height - 32 t)`, then `memcpy` of the padding block into the buffer (back at `63`);
- `w63`: the rows' count, `32 t` stored, to the block closure's piece (`67`);
- `w730`, after the piece: the block's row count in bytes, the first column, to the column loop (`761`);
- `w761`, a column: an empty window to the next column (`756`), else `memcpy` of the head (back at `786`);
- `w786`: the aligned middle's bound, to the tail (`745`) or the streaming loop (`802`);
- `w802`, the streaming loop: two `vmovups`/`vmovntdq` pairs, 64 bytes, while below the bound;
- `w745`: `memcpy` of the tail (back at `755`); `w755`, `w756`: the next column, the next task or the epilogue;
- `w814`, the epilogue: `sfence`, the pops and the `ret`.
-/

namespace ProverAsm.Contract.Layout.FillJobArith

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Witness.Closure0Closure24
open ProverAsm.Witness.X64.Lanes (Tpl)

@[expose] public section

/-- The frame region: the frame (`4184`), the six pushes, the return address, and 8 bytes below RSP. -/
def FR : Nat := 4248
/-- `memcpy`'s GOT slot. -/
def gotL : Label := "memcpy@GOTPCREL"
/-- The walks' cuts. -/
def cuts : List Nat := [47, 67, 745, 756, 761, 802, 814]

/-- At the entry: the frame (RSP at its offset `4240`), the environment's 40 bytes (RDI). -/
def t0 : Tpl where
  sizes := [FR, 40]
  ro := [1]
  regs := [(.rsp, .ptr 0 4240), (.rdi, .ptr 1 0)]

/-- At a task's head: the frame, the height's word (frame word `160`), `memcpy`'s GOT slot. -/
def t47 : Tpl where
  sizes := [FR, 8, 8]
  ro := [1, 2]
  regs := [(.rsp, .ptr 0 8)]
  aliases := [(.load 0 168 8, 1, 0), (.label gotL, 2, 0)]
  known := [⟨2, 0, 8, .label "memcpy"⟩]

/-- After the padding's copy: the frame, the rows' count's word (frame word `144`). -/
def t63 : Tpl where
  sizes := [FR, 8]
  ro := [1]
  regs := [(.rsp, .ptr 0 8)]
  aliases := [(.load 0 152 8, 1, 0)]

/-- The frame alone. -/
def tFr : Tpl where
  sizes := [FR]
  regs := [(.rsp, .ptr 0 8)]

/-- Column `c`'s entry of the windows' array (`wo + 16 c`, `wo` ghost `80`), both ways the code adds. -/
def tagA : Sym := .bin .add .W64 (.var 80) (.bin .shl .W64 (.reg .r15) (.lit 4))
def tagB : Sym := .bin .add .W64 (.bin .shl .W64 (.reg .r15) (.lit 4)) (.var 80)

/-- At a column: the frame, the column's entry of the windows' array, `memcpy`'s GOT slot. -/
def t761 : Tpl where
  sizes := [FR, 16, 8]
  ro := [1, 2]
  regs := [(.rsp, .ptr 0 8), (.rcx, .var 80)]
  aliases := [(tagA, 1, 0), (tagB, 1, 0), (.label gotL, 2, 0)]
  known := [⟨2, 0, 8, .label "memcpy"⟩]

/-- The frame and `memcpy`'s GOT slot. -/
def tGot : Tpl where
  sizes := [FR, 8]
  ro := [1]
  regs := [(.rsp, .ptr 0 8)]
  aliases := [(.label gotL, 1, 0)]
  known := [⟨1, 0, 8, .label "memcpy"⟩]

/-- The streaming loop's destination: the 32-aligned `A + c` (ghosts `70`, `71`). -/
def ntDst : Sym := .bin .add .W64 (.var 70) (.var 71)

/-- At the streaming loop's head: the destination's and the source's 64 bytes (`A + c`, `Sv + c - 32`, RCX ghost
`72`), the bound (RAX, ghost `61`). -/
def t802 : Tpl where
  sizes := [64, 64]
  ro := [1]
  regs := [(.rbx, .var 70), (.rdx, .var 71), (.rcx, .var 72), (.rax, .var 61)]
  bounds := [alignFact 0 32]
  aliases := [(ntDst, 0, 0), (.bin .add .W64 (.lit 32) ntDst, 0, 32), (.bin .add .W64 ntDst (.lit 32), 0, 32),
    (.bin .add .W64 (.var 72) (.var 71), 1, 32)]

end

set_option Elab.async false

public section

sym_walk w0 := run code (jumpTable code) cuts 0 t0.S
sym_walk w47 := run code (jumpTable code) cuts 47 t47.S
sym_walk w63 := run code (jumpTable code) cuts 63 t63.S
sym_walk w730 := run code (jumpTable code) cuts 730 tFr.S
sym_walk w761 := run code (jumpTable code) cuts 761 t761.S
sym_walk w786 := run code (jumpTable code) cuts 786 tFr.S
sym_walk w802 := run code (jumpTable code) cuts 802 t802.S
sym_walk w745 := run code (jumpTable code) cuts 745 tGot.S
sym_walk w755 := run code (jumpTable code) cuts 755 tFr.S
sym_walk w756 := run code (jumpTable code) cuts 756 tFr.S
sym_walk w814 := run code (jumpTable code) cuts 814 tFr.S

end

end ProverAsm.Contract.Layout.FillJobArith
