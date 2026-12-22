module

public import Elf.X64.Sym.Cfg.Got
public meta import Elf.X64.Sym.Cfg.Got
public import ProverAsm.Bus.X64.LayoutTables.Contract
public meta import ProverAsm.Bus.X64.LayoutTables.Contract
public import Bridge.ProverX64V3Clmul.Code.Verifier.FlushesPair
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FlushesPair

/-!
# `Flushes::pair`'s cuts

`pair(&mut self, push, pull)` of the pinned assembly (`ProverX64V3Clmul.Verifier.FlushesPair.code`, 63
directives): `self.push.push(push)`, then `self.pull.push(pull)`. Each push reads the `Vec`'s length and
capacity, calls `RawVec::grow_one` on the `Vec` when they are equal, then stores the moved 24 bytes at the
pointer plus `24 · len` and the length one more.

The frame (region 0) is the five pushes and the callee's return slot: 48 bytes below the return address.
Region 1 is the `Flushes`' 48 bytes at RDI (`push` at 0, `pull` at 24), regions 2 and 3 the moved `Vec`s at
RSI and RDX.

The cuts, with their directives:

- `entry` (0); `grow_one` on `push` returns to 14;
- `j1` (14): `push`'s capacity, pointer and length (ghosts 20, 21, 22), the length less than the capacity;
- `t1` (15): the slot at the pointer plus `24 · len` (region 4, born, base ghost 23); `grow_one` on `pull`
  returns to 28;
- `j2` (28): `pull`'s capacity, pointer and length (ghosts 24, 25, 26);
- `t2` (29): the slot (region 3, born, base ghost 27).

The walks, from each cut to the next cuts (`cuts`), are in the modules that use their leaves.

Ghosts: 3, 4, 5 the entry's RDX (`pull`), RSI (`push`), RDI (the `Flushes`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Pair

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.FlushesPair

set_option Elab.async false

@[expose] public section

/-- The cuts' directives. -/
def cuts : List Nat := [14, 15, 28, 29]

/-- The `Flushes`' six words, as memory holds them. -/
def hdrW : List Write := (List.range 6).map fun j => ⟨1, 8 * j, 8, .load 1 (8 * j) 8⟩

/-- The entry: the frame, the `Flushes` (RDI, 48 bytes), the moved `Vec`s (RSI, RDX, 24 bytes each);
`grow_one` returns to 14. -/
def entry : Cut2 := Cut2.entry 48 [(5, 48), (4, 24), (3, 24)] [] hdrW 14

/-- The pushed registers and the return address, in the frame. -/
def pushW : List Write :=
  [⟨0, 48, 8, .var 16⟩, ⟨0, 40, 8, .var 15⟩, ⟨0, 32, 8, .var 14⟩, ⟨0, 24, 8, .var 12⟩, ⟨0, 16, 8, .var 1⟩,
    ⟨0, 8, 8, .var 0⟩]

/-- A `Vec`'s capacity, pointer and length (ghosts `c`, `p`, `l`) at offset `o` of the `Flushes`. -/
def vecW (o c p l : Nat) : List Write := [⟨1, o, 8, .var c⟩, ⟨1, o + 8, 8, .var p⟩, ⟨1, o + 16, 8, .var l⟩]

/-- `push` after its push: capacity and pointer (20, 21), the length one more. -/
def pushedW : List Write := [⟨1, 0, 8, .var 20⟩, ⟨1, 8, 8, .var 21⟩, ⟨1, 16, 8, mkAdd64 (.var 22) (.lit 1)⟩]

/-- The registers the code keeps from the entry: the `Flushes` (R14), the callee-saved RBP and R13. -/
def keepR : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.r14, .ptr 1 0), (.rbp, .var 7), (.r13, .var 13)]

/-- The slot's address: the pointer (ghost `p`) plus `8 · (l + 2 · l)` for the length (ghost `l`), as the
code computes it (`leaq (%r12,%r12,2), %rcx` and `(%rax,%rcx,8)`). -/
def slotAt (p l : Nat) : Sym :=
  mkAdd64 (.var p) (mkBin .mul .W64 (mkAdd64 (.var l) (mkBin .mul .W64 (.var l) (.lit 2))) (.lit 8))

/-- `push` read: its capacity, pointer and length (20, 21, 22), R12 the length, R15 and RBX the moved
`Vec`s. -/
def j1 : Cut2 where
  i := 14
  rs := [(17, 56), (5, 48), (4, 24), (3, 24)]
  regs := keepR ++ [(.r15, .ptr 2 0), (.rbx, .ptr 3 0), (.r12, .var 22)]
  words := pushW ++ vecW 0 20 21 22 ++ vecW 24 24 25 26
  dirty := [(0, 0, 48), (1, 0, 48)]

/-- `push`'s slot (region 4, born, base ghost 23); `grow_one` on `pull` returns to 28. -/
def t1 : Cut2 where
  i := 15
  rs := [(17, 56), (5, 48), (4, 24), (3, 24), (23, 24)]
  regs := keepR ++ [(.r15, .ptr 2 0), (.rbx, .ptr 3 0), (.r12, .var 22)]
  words := pushW ++ vecW 0 20 21 22 ++ vecW 24 24 25 26
  dirty := [(0, 0, 48), (1, 0, 48), (4, 0, 24)]
  born := [4]
  aliases := [(slotAt 21 22, 4, 0)]
  ret := 28

/-- `pull` read: its capacity, pointer and length (24, 25, 26), R15 the length, RBX the moved `Vec`. -/
def j2 : Cut2 where
  i := 28
  rs := [(17, 56), (5, 48), (3, 24)]
  regs := keepR ++ [(.rbx, .ptr 2 0), (.r15, .var 26)]
  words := pushW ++ pushedW ++ vecW 24 24 25 26
  dirty := [(0, 0, 48), (1, 0, 48)]

/-- `pull`'s slot (region 3, born, base ghost 27). -/
def t2 : Cut2 where
  i := 29
  rs := [(17, 56), (5, 48), (3, 24), (27, 24)]
  regs := keepR ++ [(.rbx, .ptr 2 0), (.r15, .var 26)]
  words := pushW ++ pushedW ++ vecW 24 24 25 26
  dirty := [(0, 0, 48), (1, 0, 48), (3, 0, 24)]
  born := [3]
  aliases := [(slotAt 25 26, 3, 0)]

end

end ProverAsm.Bus.X64.LayoutTables.Pair
