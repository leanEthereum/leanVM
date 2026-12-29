module

public import Elf.X64.Sym.Cfg.At2
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import ProverX64V3Clmul.Shim.Start.Statics
public import Bridge.ProverX64V3Clmul.Code.Isa.ConvertsFromUtf8
public meta import Bridge.ProverX64V3Clmul.Code.Isa.ConvertsFromUtf8

/-!
# `core::str::from_utf8`'s cuts

`from_utf8(out, ptr, len)` (RDI, RSI, RDX) pushes R15, R14 and RBX and calls nothing. Region `0`
is the frame (the three pushes and the return address, `24` bytes below the entry's RSP), `1` the
width table `UTF8_CHAR_WIDTH` (256 bytes at `utf8WidthLabel`, read-only), and at the cuts that read
the bytes, `2` a window of them at `ptr + i` (read-only, ghost `22`), `i` the index in RAX (ghost
`19`). At the two ends, region `1` is `out` (24 bytes at RDI) instead.

The cuts: the entry; `head` the loop's head `.LBB86_3` (directive `21`, `i ≤ len`); `byte k` at
`.LBB86_4` (`24`, `i < len`), the window `min (len - i) 4` bytes, `k` that size; `blk` at the word
loop's head `.LBB86_8` (`37`); `blkRd` past its bound check (`40`), a window of 16 bytes; `asc` the
ASCII loop `.LBB86_11` (`48`), a window of one byte; `ok` at `.LBB86_13` (`142`) and `err` at
`.LBB86_42` (`155`). RCX is `len - 15` or `0` (ghost `20`), R8 `ptr`'s offset to the next word
(ghost `21`), R10 the table, R11 the high bits of each byte.
-/

namespace ProverX64V3Clmul.Shim.Start.FromUtf8

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Isa.ConvertsFromUtf8 (code)

@[expose] public section

/-- The frame: three pushes and the return address. -/
abbrev fsz : Nat := 24

/-- The high bit of each byte of a word. -/
abbrev highs : Nat := 0x8080808080808080

/-- The pushed registers and the return address. -/
def pushed : List Write :=
  [⟨0, 24, 8, .var 16⟩, ⟨0, 16, 8, .var Reg64.r15.idx⟩, ⟨0, 8, 8, .var Reg64.r14.idx⟩,
    ⟨0, 0, 8, .var Reg64.rbx.idx⟩]

/-- The entry. -/
def entry : Cut2 := Cut2.entry fsz [] [(utf8WidthLabel, 256)] [] 0 [1]

/-- The registers the loop keeps. -/
def loopRegs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 0), (.rax, .var 19), (.rcx, .var 20), (.rdx, .var Reg64.rdx.idx),
    (.rsi, .var Reg64.rsi.idx), (.rdi, .var Reg64.rdi.idx), (.r8, .var 21), (.r10, .label utf8WidthLabel),
    (.r11, .lit highs), (.rbp, .var Reg64.rbp.idx), (.r12, .var Reg64.r12.idx),
    (.r13, .var Reg64.r13.idx)]

/-- The window's addresses, `ptr + i + c`, as the code forms them. -/
def winAl : List (Sym × Nat × Int) :=
  [(.bin .add .W64 (.var Reg64.rsi.idx) (.var 19), 2, 0),
    (.bin .add .W64 (.var Reg64.rsi.idx) (.bin .add .W64 (.var 19) (.lit 1)), 2, 1),
    (.bin .add .W64 (.var Reg64.rsi.idx) (.bin .add .W64 (.var 19) (.lit 2)), 2, 2),
    (.bin .add .W64 (.var Reg64.rsi.idx) (.bin .add .W64 (.var 19) (.lit 3)), 2, 3)]

/-- The window's first byte, as `movzbl` reads it: an index into the width table. -/
def byte0 : Sym := .un (.zext .W8) .W32 (.load 2 0 1)

/-- A loop cut at directive `i`, a window of `w` bytes (none if `0`). -/
def mk (i w : Nat) : Cut2 where
  i := i
  rs := [(17, fsz + 8), (18, 256)] ++ (if w = 0 then [] else [(22, w)])
  regs := loopRegs
  words := pushed
  bounds := if w = 0 then [] else [(byte0, 256)]
  aliases := if w = 0 then [] else winAl
  ro := if w = 0 then [1] else [1, 2]
  dirty := [(0, 0, fsz)]
  labels := [(utf8WidthLabel, 1)]

/-- The loop's head `.LBB86_3`. -/
abbrev head : Cut2 := mk 21 0

/-- `.LBB86_4`, a window of `k` bytes. -/
abbrev byte (k : Nat) : Cut2 := mk 24 k

/-- The word loop's head `.LBB86_8`. -/
abbrev blk : Cut2 := mk 37 0

/-- Past the word loop's bound check, a window of 16 bytes. -/
abbrev blkRd : Cut2 := mk 40 16

/-- The ASCII loop `.LBB86_11`, a window of one byte. -/
abbrev asc : Cut2 := mk 48 1

/-- An end at directive `i`: the frame, `out` (region `1`, at RDI). -/
def fin (i : Nat) : Cut2 where
  i := i
  rs := [(17, fsz + 8), (Reg64.rdi.idx, 24)]
  regs := [(.rsp, .ptr 0 0), (.rdx, .var Reg64.rdx.idx), (.rsi, .var Reg64.rsi.idx),
    (.rdi, .ptr 1 0), (.rbp, .var Reg64.rbp.idx), (.r12, .var Reg64.r12.idx),
    (.r13, .var Reg64.r13.idx)]
  words := pushed
  dirty := [(0, 0, fsz)]

/-- `.LBB86_13`: valid. -/
abbrev ok : Cut2 := fin 142

/-- `.LBB86_42`: invalid. -/
abbrev err : Cut2 := fin 155

/-- The cuts' directives. -/
def cuts : List Nat := [21, 24, 37, 40, 48, 142, 155]

/-- The leaves of a walk. -/
def leavesOf : Option (List Leaf) → List Leaf
  | some lv => lv
  | none => []

/-- The writes a loop walk may make: the frame's 24 bytes. -/
def lim : List (Nat × Nat × Nat) := [(0, 0, fsz)]

/-- A leaf's ghosts: the index (RAX), RCX and R8 as the leaf has them, the window's base
`ptr + i`. -/
def σOf (S : SState) : List (Nat × Sym) :=
  let r := (S.reg .rax).getD (.lit 0)
  [(19, r), (20, (S.reg .rcx).getD (.lit 0)), (21, (S.reg .r8).getD (.lit 0)),
    (22, .bin .add .W64 (.var Reg64.rsi.idx) r)]

/-- How far a leaf moved the index: RAX is `i + c`. -/
def advOf (S : SState) : Option Nat :=
  match S.reg .rax with
  | some (.var 19) => some 0
  | some (.bin .add .W64 (.var 19) (.lit c)) => some c
  | some (.bin .add .W64 (.lit c) (.var 19)) => some c
  | _ => none

/-- **A leaf's edge from `A`**, by its stop: to the loop's cuts (the regions `0` and `1`
inherited; `.LBB86_4`'s for each window), to the ends (the frame inherited, `out` new); any
other stop has no edge (the proof refutes it). -/
def edgeChk (A : Cut2) (lf : Leaf) : Bool :=
  match lf.stop with
  | .at 21 => edgeOk2 (σOf lf.S) A head 2 lf.S lim
  | .at 24 => [1, 2, 3, 4].all fun w ↦ edgeOk2 (σOf lf.S) A (byte w) 2 lf.S lim
  | .at 37 => edgeOk2 (σOf lf.S) A blk 2 lf.S lim
  | .at 40 => edgeOk2 (σOf lf.S) A blkRd 2 lf.S lim
  | .at 48 => edgeOk2 (σOf lf.S) A asc 2 lf.S lim
  | .at 142 => edgeOk2 (σOf lf.S) A ok 1 lf.S lim
  | .at 155 => edgeOk2 (σOf lf.S) A err 1 lf.S lim
  | .call _ _ => false
  | .callAt _ _ => false
  | _ => true

end

end ProverX64V3Clmul.Shim.Start.FromUtf8
