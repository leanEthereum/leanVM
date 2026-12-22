module

public import Elf.X64.Sym.Cfg.Got
public meta import Elf.X64.Sym.Cfg.Got
public import ProverAsm.Bus.X64.LayoutTables.Contract
public meta import ProverAsm.Bus.X64.LayoutTables.Contract
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutCol
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutCol

/-!
# `verifier::layout::col`'s cuts

`col(index, exponent)` of the pinned assembly (`ProverX64V3Clmul.Verifier.LayoutCol.code`, 62 directives):
`malloc(8)` through the GOT for the key's buffer, which gets `index`; `gpow(exponent)` into `0(%rsp)` (24
bytes): `E::ONE` from `.Lanon…51`, times `E::GEN` from `.Lanon…56` by `<E as Mul>::mul` when the exponent is
nonzero; `malloc(544)` for the leaf, which gets the one key and value; the `Form` stored at RDI. A null
`malloc` ends at `handle_alloc_error`.

The frame (region 0) is the four pushes, 24 bytes of locals and the callee's return slot: 64 bytes below the
return address; the value is at the frame's offset 8. Region 1 is the result's 24 bytes at RDI; regions 2, 3,
4 are read-only label regions: `malloc`'s GOT slot, `E::ONE`, `E::GEN`.

The cuts, with their directives:

- `entry` (0); `malloc` returns to 11;
- `post1` (11): RAX `malloc`'s result (ghost 21); `handle_alloc_error` returns to 51;
- `blk1` (13): the key's buffer, 8 bytes (region 5, born); `<E as Mul>::mul` returns to 24;
- `pow` (24): the value's three words (ghosts 23, 24, 25), the key's buffer holding the index; `malloc` returns
  to 27;
- `post2` (27): RAX `malloc`'s result (ghost 22); `handle_alloc_error` returns to 55;
- `blk2` (29): the leaf, 544 bytes (region 6, born).

Ghosts: 3, 4, 5 the entry's RDX (exponent), RSI (index), RDI; 18, 19, 20 the label regions' addresses.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Col

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutCol

set_option Elab.async false

@[expose] public section

/-- The label regions: `malloc`'s GOT slot, `E::ONE`, `E::GEN`. -/
def labs : List (Label × Nat) := gotLabs ["malloc"] ++ [(oneLabel, 24), (genLabel, 24)]

/-- The label regions' words. -/
def labW : List Write :=
  gotWords 1 ["malloc"] ++
    [⟨3, 0, 8, .lit 1⟩, ⟨3, 8, 8, .lit 0⟩, ⟨3, 16, 8, .lit 0⟩,
      ⟨4, 0, 8, .lit 2⟩, ⟨4, 8, 8, .lit 0⟩, ⟨4, 16, 8, .lit 0⟩]

/-- The entry: the frame, the result (RDI, 24 bytes), the label regions; `malloc` returns to 11. -/
def entry : Cut2 := Cut2.entry 64 [(5, 24)] labs labW 11 [2, 3, 4]

/-- The pushed callee-saved registers and the return address, in the frame. -/
def pushW : List Write :=
  [⟨0, 64, 8, .var 16⟩, ⟨0, 56, 8, .var 15⟩, ⟨0, 48, 8, .var 14⟩, ⟨0, 40, 8, .var 12⟩,
    ⟨0, 32, 8, .var 1⟩]

/-- The label regions of every cut after the entry. -/
def labsAt : List (Label × Nat) := [(gotLabel "malloc", 2), (oneLabel, 3), (genLabel, 4)]

/-- The regions of every cut: the frame, the result, the label regions. -/
def rs0 : List (Nat × Nat) := [(17, 72), (5, 24), (18, 8), (19, 24), (20, 24)]

/-- The registers the code keeps from the entry: the result (R14), the index (R12), the exponent (R15), and
the callee-saved RBP and R13. -/
def keepR : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.r14, .ptr 1 0), (.r12, .var 4), (.r15, .var 3), (.rbp, .var 7), (.r13, .var 13)]

/-- After the first `malloc`: RAX its result (ghost 21); `handle_alloc_error` returns to 51. -/
def post1 : Cut2 where
  i := 11
  rs := rs0
  regs := keepR ++ [(.rbx, .var 1), (.rax, .var 21)]
  words := pushW ++ labW
  dirty := [(0, 0, 64)]
  labels := labsAt
  ro := [2, 3, 4]
  ret := 51

/-- RSP, the frame's offset 8, is 16-byte aligned (RSP is 8 past a multiple of 16 at the entry): the bound
the `vmovaps` of the value at `0(%rsp)` asks. -/
def rspAligned : List (Sym × Nat) := [alignFactAt 0 8 16]

/-- The key's buffer `malloc` handed out (region 5, born); the product returns to 24. -/
def blk1 : Cut2 where
  i := 13
  rs := rs0 ++ [(21, 8)]
  regs := keepR ++ [(.rbx, .var 1), (.rax, .ptr 5 0)]
  bounds := rspAligned
  words := pushW ++ labW
  dirty := [(0, 0, 64), (5, 0, 8)]
  born := [5]
  labels := labsAt
  ro := [2, 3, 4]
  ret := 24

/-- `gpow(exponent)` at `0(%rsp)` (ghosts 23, 24, 25), the key's buffer (RBX) holding the index; `malloc`
returns to 27. -/
def pow : Cut2 where
  i := 24
  rs := rs0 ++ [(21, 8)]
  regs := keepR ++ [(.rbx, .ptr 5 0)]
  words := pushW ++ labW ++ [⟨0, 8, 8, .var 23⟩, ⟨0, 16, 8, .var 24⟩, ⟨0, 24, 8, .var 25⟩, ⟨5, 0, 8, .var 4⟩]
  dirty := [(0, 0, 64), (5, 0, 8)]
  born := [5]
  labels := labsAt
  ro := [2, 3, 4]
  ret := 27

/-- After the second `malloc`: RAX its result (ghost 22); `handle_alloc_error` returns to 55. -/
def post2 : Cut2 where
  i := 27
  rs := rs0 ++ [(21, 8)]
  regs := keepR ++ [(.rbx, .ptr 5 0), (.rax, .var 22)]
  words := pushW ++ labW ++ [⟨0, 8, 8, .var 23⟩, ⟨0, 16, 8, .var 24⟩, ⟨0, 24, 8, .var 25⟩, ⟨5, 0, 8, .var 4⟩]
  dirty := [(0, 0, 64), (5, 0, 8)]
  born := [5]
  labels := labsAt
  ro := [2, 3, 4]
  ret := 55

/-- The leaf `malloc` handed out (region 6, born). -/
def blk2 : Cut2 where
  i := 29
  rs := rs0 ++ [(21, 8), (22, 544)]
  regs := keepR ++ [(.rbx, .ptr 5 0), (.rax, .ptr 6 0)]
  bounds := rspAligned
  words := pushW ++ labW ++ [⟨0, 8, 8, .var 23⟩, ⟨0, 16, 8, .var 24⟩, ⟨0, 24, 8, .var 25⟩, ⟨5, 0, 8, .var 4⟩]
  dirty := [(0, 0, 64), (5, 0, 8), (6, 0, 544)]
  born := [5, 6]
  labels := labsAt
  ro := [2, 3, 4]

sym_walk wEntry := run code (jumpTable code) [11, 13, 24, 27, 29] entry.i entry.S

sym_walk wPost1 := run code (jumpTable code) [11, 13, 24, 27, 29] post1.i post1.S

sym_walk wBlk1 := run code (jumpTable code) [11, 13, 24, 27, 29] blk1.i blk1.S

sym_walk wPow := run code (jumpTable code) [11, 13, 24, 27, 29] pow.i pow.S

sym_walk wPost2 := run code (jumpTable code) [11, 13, 24, 27, 29] post2.i post2.S

sym_walk wBlk2 := run code (jumpTable code) [11, 13, 24, 27, 29] blk2.i blk2.S

end

end ProverAsm.Bus.X64.LayoutTables.Col
