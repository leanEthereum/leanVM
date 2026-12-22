module

public import ProverAsm.Bus.X64.LayoutTables.Term.Cuts
public meta import ProverAsm.Bus.X64.LayoutTables.Term.Cuts
public import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutProd
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutProd

/-!
# `verifier::layout::prod`'s cuts

`prod(a, b, exponent)` of the pinned assembly (`ProverX64V3Clmul.Verifier.LayoutProd.code`, 98
directives): `malloc(16)` through the GOT for the key's buffer, which gets `min(a, b)` and `max(a, b)`;
`gpow(exponent)` by squaring into `0(%rsp)`: the base `E::GEN` at `32(%rsp)`, the accumulator `E::ONE` at
`0(%rsp)`, and while the counter (R15, the exponent) is nonzero, `<E as Mul>::mul(64(%rsp), acc, base)`
copied to the accumulator when its low bit is set, `E::square(64(%rsp), base)` copied to the base, the
counter shifted right; `malloc(544)` for the leaf, which gets the one key and value; the `Form` stored at
RDI. A null `malloc` ends at `handle_alloc_error`.

The frame (region 0) is the six pushes, 88 bytes of locals and the callees' return slot: 144 bytes below
the return address; the accumulator is at the frame's offset 8, the base at 40, the callees' result at 72.
Regions 1 to 4 are `Term.rs0`'s: the result's 24 bytes at RDI, and the read-only label regions `malloc`'s
GOT slot, `E::ONE`, `E::GEN`.

The cuts, with their directives:

- `entry` (0); `malloc` returns to 14;
- `post1` (14): RAX `malloc`'s result (ghost 21); `handle_alloc_error` returns to 87;
- `blk1` (16): the key's buffer, 16 bytes (region 5, born); `malloc` returns to 61;
- `head` (46), the loop's head: the counter (ghost 29), nonzero, the accumulator and the base; the product
  returns to 53;
- `sqC` (36): before the square; it returns to 40;
- `sqR` (40): after the square, its words ghosts 32, 33, 34; `malloc` returns to 61;
- `mulR` (53): after the product, its words ghosts 35, 36, 37;
- `post2` (61): RAX `malloc`'s result (ghost 22); `handle_alloc_error` returns to 91;
- `blk2` (63): the leaf, 544 bytes (region 6, born).

The walks, from each cut to the next cuts (`cuts`), are in the modules that use their leaves.

Ghosts: 2, 3, 4, 5 the entry's RCX (exponent), RDX (`b`), RSI (`a`), RDI; 18, 19, 20 the label regions'
addresses; 23, 24, 25 the accumulator's words, 26, 27, 28 the base's; 30, 31 the key's words.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Prod

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement.Bus
open ProverX64V3Clmul.Verifier.LayoutProd ProverAsm.Bus.X64.LayoutTables.Term

set_option Elab.async false

@[expose] public section

/-- The cuts' directives. -/
def cuts : List Nat := [14, 16, 36, 40, 46, 53, 61, 63]

/-- The entry: the frame, the result (RDI, 24 bytes), the label regions; `malloc` returns to 14. -/
abbrev entry : Cut2 := entryCut 144 14

/-- The pushed callee-saved registers and the return address, in the frame. -/
def pushW : List Write :=
  [⟨0, 144, 8, .var 16⟩, ⟨0, 136, 8, .var 7⟩, ⟨0, 128, 8, .var 15⟩, ⟨0, 120, 8, .var 14⟩,
    ⟨0, 112, 8, .var 13⟩, ⟨0, 104, 8, .var 12⟩, ⟨0, 96, 8, .var 1⟩]

/-- The key's words in its buffer (region 5): `min(a, b)`, `max(a, b)`. -/
def keyW : List Write := [⟨5, 0, 8, .var 30⟩, ⟨5, 8, 8, .var 31⟩]

/-- The accumulator's words, at the frame's offset 8. -/
def accW : List Write := [⟨0, 8, 8, .var 23⟩, ⟨0, 16, 8, .var 24⟩, ⟨0, 24, 8, .var 25⟩]

/-- The base's words, at the frame's offset 40. -/
def baseW : List Write := [⟨0, 40, 8, .var 26⟩, ⟨0, 48, 8, .var 27⟩, ⟨0, 56, 8, .var 28⟩]

/-- The accumulator (the frame's offset 8) and the base (40) are 16-byte aligned, for their `vmovaps`. -/
def localsAligned : List (Sym × Nat) := alignAt [8, 40]

/-- The regions with the key's buffer. -/
def rs1 : List (Nat × Nat) := rs0 144 ++ [(21, 16)]

/-- The registers of the loop: the result (R14), the key's buffer (RBX), the callees' result (R12), the
base (R13), the accumulator (RBP), the counter (R15). -/
def loopR : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.r14, .ptr 1 0), (.rbx, .ptr 5 0), (.r12, .ptr 0 72), (.r13, .ptr 0 40),
    (.rbp, .ptr 0 8), (.r15, .var 29)]

/-- After the first `malloc`: RAX its result (ghost 21); `handle_alloc_error` returns to 87. -/
def post1 : Cut2 where
  i := 14
  rs := rs0 144
  regs := [(.rsp, .ptr 0 8), (.r14, .ptr 1 0), (.r15, .var 2), (.r13, .var 3), (.r12, .var 4),
    (.rbx, .var 1), (.rbp, .var 7), (.rax, .var 21)]
  words := pushW ++ labW
  dirty := [(0, 0, 144)]
  labels := labsAt
  ro := [2, 3, 4]
  ret := 87

/-- The key's buffer `malloc` handed out (region 5, born); `malloc` returns to 61. -/
def blk1 : Cut2 where
  i := 16
  rs := rs1
  regs := [(.rsp, .ptr 0 8), (.r14, .ptr 1 0), (.r15, .var 2), (.r13, .var 3), (.r12, .var 4),
    (.rbp, .var 7), (.rax, .ptr 5 0)]
  bounds := localsAligned
  words := pushW ++ labW
  dirty := [(0, 0, 144), (5, 0, 16)]
  born := [5]
  labels := labsAt
  ro := [2, 3, 4]
  ret := 61

/-- The loop's head: the counter (ghost 29), the accumulator and the base; the product returns to 53. -/
def head : Cut2 where
  i := 46
  rs := rs1
  regs := loopR
  words := pushW ++ labW ++ keyW ++ accW ++ baseW
  dirty := [(0, 0, 144), (5, 0, 16)]
  born := [5]
  labels := labsAt
  ro := [2, 3, 4]
  ret := 53

/-- Before the square; it returns to 40. -/
def sqC : Cut2 where
  i := 36
  rs := rs1
  regs := loopR
  words := pushW ++ labW ++ keyW ++ accW ++ baseW
  dirty := [(0, 0, 144), (5, 0, 16)]
  born := [5]
  labels := labsAt
  ro := [2, 3, 4]
  ret := 40

/-- After the square: its words (ghosts 32, 33, 34) at the frame's offset 72; `malloc` returns to 61. -/
def sqR : Cut2 where
  i := 40
  rs := rs1
  regs := loopR
  bounds := localsAligned
  words := pushW ++ labW ++ keyW ++ accW ++
    [⟨0, 72, 8, .var 32⟩, ⟨0, 80, 8, .var 33⟩, ⟨0, 88, 8, .var 34⟩]
  dirty := [(0, 0, 144), (5, 0, 16)]
  born := [5]
  labels := labsAt
  ro := [2, 3, 4]
  ret := 61

/-- After the product: its words (ghosts 35, 36, 37) at the frame's offset 72. -/
def mulR : Cut2 where
  i := 53
  rs := rs1
  regs := loopR
  bounds := rspAligned
  words := pushW ++ labW ++ keyW ++ baseW ++
    [⟨0, 72, 8, .var 35⟩, ⟨0, 80, 8, .var 36⟩, ⟨0, 88, 8, .var 37⟩]
  dirty := [(0, 0, 144), (5, 0, 16)]
  born := [5]
  labels := labsAt
  ro := [2, 3, 4]

/-- The registers after the loop: the result (R14), the key's buffer (RBX). -/
def exitR : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.r14, .ptr 1 0), (.rbx, .ptr 5 0)]

/-- After the second `malloc`: RAX its result (ghost 22); `handle_alloc_error` returns to 91. -/
def post2 : Cut2 where
  i := 61
  rs := rs1
  regs := exitR ++ [(.rax, .var 22)]
  words := pushW ++ labW ++ keyW ++ accW
  dirty := [(0, 0, 144), (5, 0, 16)]
  born := [5]
  labels := labsAt
  ro := [2, 3, 4]
  ret := 91

/-- The leaf `malloc` handed out (region 6, born). -/
def blk2 : Cut2 where
  i := 63
  rs := rs1 ++ [(22, 544)]
  regs := exitR ++ [(.rax, .ptr 6 0)]
  bounds := rspAligned
  words := pushW ++ labW ++ keyW ++ accW
  dirty := [(0, 0, 144), (5, 0, 16), (6, 0, 544)]
  born := [5, 6]
  labels := labsAt
  ro := [2, 3, 4]

end

end ProverAsm.Bus.X64.LayoutTables.Prod
