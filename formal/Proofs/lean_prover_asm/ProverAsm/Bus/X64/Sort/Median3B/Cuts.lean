module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Bus.LeafLeafBlockClosure0

/-!
# `median3_rec<&LeafBlock>`'s cuts

`median3_rec(a, b, c, n)` for `build_leaves`' `group.sort_by_key(|b| b.offset)`, as the ingested code
`ProverX64V3Clmul.Bus.LeafLeafBlockClosure0.code`. From `n ≥ 8` it calls itself three times, on the runs of `n / 8`
at `a`, `a + 4 (n / 8)`, `a + 7 (n / 8)` (and at `b`, at `c`), then takes the median of the three results by their
blocks' `offset`s; below `8` the median of `a`, `b`, `c`.

The frame (region 0) is the seven pushes and the callee's return slot, 64 bytes below the return address.

The cuts, with their directives:
- `entry` (0): the first call returns to 20;
- `k1` (20), `k2` (26), `k3` (34): after each call, RAX its result (ghosts 25, 29, 30), the earlier results in RBP
  and RBX; R13, R15, R12 `n / 8`, `32 (n / 8)`, `56 (n / 8)` (ghosts 26 to 28);
- `md` (36): the median's block, `a`, `b`, `c` (regions 1 to 3, ghosts 19 to 21);
- `ms` (37): the blocks `*a`, `*b`, `*c`' `offset`s too (regions 4 to 6, ghosts 22 to 24).
-/

namespace ProverAsm.Bus.X64.Sort.Median3B

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The entry: the frame; the first call returns to 20. -/
def entry : Cut2 := Cut2.entry 64 [] [] [] 20 []

/-- The pushed callee-saved registers and the return address. -/
def pushW : List Write :=
  [⟨0, 64, 8, .var 16⟩, ⟨0, 56, 8, .var 7⟩, ⟨0, 48, 8, .var 15⟩, ⟨0, 40, 8, .var 14⟩,
    ⟨0, 32, 8, .var 13⟩, ⟨0, 24, 8, .var 12⟩, ⟨0, 16, 8, .var 1⟩]

/-- The region every cut has: the frame. -/
def rs0 : List (Nat × Nat) := [(17, 72)]

/-- The registers the calls keep: the run's length `n / 8` and its offsets. -/
def runR : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.r13, .var 26), (.r15, .var 27), (.r12, .var 28)]

/-- After the first call: RAX its result (ghost 25), RBX `b`, R14 `c`; the second returns to 26. -/
def k1 : Cut2 where
  i := 20
  rs := rs0
  regs := runR ++ [(.rax, .var 25), (.rbx, .var 4), (.r14, .var 3)]
  words := pushW
  dirty := [(0, 0, 64)]
  ret := 26

/-- After the second call: RAX its result (ghost 29), RBP the first's, R14 `c`; the third returns to 34. -/
def k2 : Cut2 where
  i := 26
  rs := rs0
  regs := runR ++ [(.rax, .var 29), (.rbp, .var 25), (.r14, .var 3)]
  words := pushW
  dirty := [(0, 0, 64)]
  ret := 34

/-- After the third call: RAX its result (ghost 30), RBP the first's, RBX the second's. -/
def k3 : Cut2 where
  i := 34
  rs := rs0
  regs := [(.rsp, .ptr 0 8), (.rax, .var 30), (.rbp, .var 25), (.rbx, .var 29)]
  words := pushW
  dirty := [(0, 0, 64)]

/-- The regions of the median's block: the frame, `a`, `b`, `c`. -/
def rsM : List (Nat × Nat) := rs0 ++ [(19, 8), (20, 8), (21, 8)]

/-- The median's block: RDI, RBX, R14 `a`, `b`, `c` (regions 1 to 3). -/
def md : Cut2 where
  i := 36
  rs := rsM
  regs := [(.rsp, .ptr 0 8), (.rdi, .ptr 1 0), (.rbx, .ptr 2 0), (.r14, .ptr 3 0)]
  words := pushW
  dirty := [(0, 0, 64)]
  ro := [1, 2, 3]

/-- The median's block with the blocks' `offset`s: `*a + 32`, `*b + 32`, `*c + 32` (regions 4 to 6). -/
def ms : Cut2 where
  i := 37
  rs := rsM ++ [(22, 8), (23, 8), (24, 8)]
  regs := [(.rsp, .ptr 0 8), (.rdi, .ptr 1 0), (.rbx, .ptr 2 0), (.r14, .ptr 3 0)]
  words := pushW
  dirty := [(0, 0, 64)]
  ro := [1, 2, 3, 4, 5, 6]
  aliases := [(.load 1 0 8, 4, -32), (.load 2 0 8, 5, -32), (.load 3 0 8, 6, -32)]

/-- The cuts' directives. -/
def cuts : List Nat := [k1.i, k2.i, k3.i, md.i, ms.i]

/-! ## The edges' ghosts -/

/-- The edge from the entry or `k3` to `md`: `a`, `b`, `c`. -/
def σM (a b c : Sym) : List (Nat × Sym) := [(19, a), (20, b), (21, c)]

/-- The edge from `md` to `ms`: the blocks' `offset`s' addresses. -/
def σMS : List (Nat × Sym) :=
  [(22, .bin .add .W64 (.load 1 0 8) (.lit 32)), (23, .bin .add .W64 (.load 2 0 8) (.lit 32)),
    (24, .bin .add .W64 (.load 3 0 8) (.lit 32))]

end

end ProverAsm.Bus.X64.Sort.Median3B
