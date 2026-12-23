module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Verifier.StackOffsetsClosure0Closure0

/-!
# `median3_rec`'s cuts

`median3_rec(a, b, c, n, is_less)` for `stack_offsets`' closure, as the ingested code
`ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure0.code`. From `n ≥ 8` it calls itself three
times on the runs of `n / 8` at `a`, `a + 4 (n / 8)`, `a + 7 (n / 8)` (and at `b`, at `c`), then
takes the median of the three results; below `8` the median of `a`, `b`, `c`.

The frame (region 0) is the seven pushes and the callee's return slot, 64 bytes below the return
address; the first call's result is saved at offset 8. Region 1 is the closure `&mut F` at R8, read
only (base ghost 8).

The cuts, with their directives:
- `entry` (0): the closure (region 1); the first call returns to 22;
- `k1` (22), `k2` (29), `k3` (38): after each call, RAX its result (ghosts 25, 29, 30); RBP, R12,
  R13 `n / 8`, `32 (n / 8)`, `56 (n / 8)` (ghosts 26 to 28);
- `md` (41): the median's block, `a`, `b`, `c` (regions 3 to 5, ghosts 19 to 21) and the captured
  `sizes`' pointer and length (region 2, ghost 18, at the word of the closure);
- `ms` (50): after the bounds checks of `*a` and `*b` (ghosts 31, 32, `sizes`' length 33, its pointer 34), the sizes
  of `*a`, `*b`, `*c` (regions 6 to 8, ghosts 22 to 24).

The panic blocks are cuts too (`panics`): their paths end before the `call`, refuted by the words'
bounds.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Median3

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The entry: the frame, the closure at R8 (read only); the first call returns to 22. -/
def entry : Cut2 := Cut2.entry 64 [(8, 8)] [] [] 22 [1]

/-- The pushed callee-saved registers and the return address. -/
def pushW : List Write :=
  [⟨0, 64, 8, .var 16⟩, ⟨0, 56, 8, .var 7⟩, ⟨0, 48, 8, .var 15⟩, ⟨0, 40, 8, .var 14⟩,
    ⟨0, 32, 8, .var 13⟩, ⟨0, 24, 8, .var 12⟩, ⟨0, 16, 8, .var 1⟩]

/-- The regions every cut has: the frame, the closure. -/
def rs0 : List (Nat × Nat) := [(17, 72), (8, 8)]

/-- The registers the calls keep: the run's length `n / 8` and its offsets. -/
def runR : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.r15, .ptr 1 0), (.rbp, .var 26), (.r12, .var 27), (.r13, .var 28)]

/-- After the first call: RAX its result (ghost 25), RBX `c`, R14 `b`; the second returns to 29. -/
def k1 : Cut2 where
  i := 22
  rs := rs0
  regs := runR ++ [(.rax, .var 25), (.rbx, .var 3), (.r14, .var 4)]
  words := pushW
  dirty := [(0, 0, 64)]
  ro := [1]
  ret := 29

/-- After the second call: RAX its result (ghost 29), the first's at offset 8, RBX `c`; the third
returns to 38. -/
def k2 : Cut2 where
  i := 29
  rs := rs0
  regs := runR ++ [(.rax, .var 29), (.rbx, .var 3)]
  words := pushW ++ [⟨0, 8, 8, .var 25⟩]
  dirty := [(0, 0, 64)]
  ro := [1]
  ret := 38

/-- After the third call: RAX its result (ghost 30), R14 the second's, the first's at offset 8. -/
def k3 : Cut2 where
  i := 38
  rs := rs0
  regs := [(.rsp, .ptr 0 8), (.r15, .ptr 1 0), (.rax, .var 30), (.r14, .var 29)]
  words := pushW ++ [⟨0, 8, 8, .var 25⟩]
  dirty := [(0, 0, 64)]
  ro := [1]

/-- The regions of the median's block: the frame, the closure, the captured `sizes`' pointer and
length, `a`, `b`, `c`. -/
def rsM : List (Nat × Nat) := rs0 ++ [(18, 16), (19, 8), (20, 8), (21, 8)]

/-- The median's block: RDI, R14, RBX `a`, `b`, `c` (regions 3 to 5); the captured `sizes`' pointer
and length (region 2) at the closure's word. -/
def md : Cut2 where
  i := 41
  rs := rsM
  regs := [(.rsp, .ptr 0 8), (.r15, .ptr 1 0), (.rdi, .ptr 3 0), (.r14, .ptr 4 0), (.rbx, .ptr 5 0)]
  words := pushW
  dirty := [(0, 0, 64)]
  ro := [1, 2, 3, 4, 5]
  aliases := [(.load 1 0 8, 2, 0)]

/-- The address of `sizes[x]`, `sizes`' pointer in ghost 34. -/
def sizeOf (x : Sym) : Sym := .bin .add .W64 (.var 34) (.bin .mul .W64 x (.lit 8))

/-- After the bounds checks of `*a` (RCX, ghost 31) and `*b` (RAX, ghost 32) against `sizes`'
length (RSI, ghost 33), R11 `sizes`' pointer (ghost 34): the sizes of `*a`, `*b`, `*c` (regions 6
to 8, ghosts 22 to 24). -/
def ms : Cut2 where
  i := 50
  rs := rsM ++ [(22, 8), (23, 8), (24, 8)]
  regs := [(.rsp, .ptr 0 8), (.rdi, .ptr 3 0), (.r14, .ptr 4 0), (.rbx, .ptr 5 0), (.r11, .var 34),
    (.rcx, .var 31), (.rax, .var 32), (.rsi, .var 33)]
  words := pushW
  dirty := [(0, 0, 64)]
  ro := [1, 2, 3, 4, 5, 6, 7, 8]
  aliases := [(sizeOf (.var 31), 6, 0), (sizeOf (.var 32), 7, 0), (sizeOf (.load 5 0 8), 8, 0)]

/-- The panic blocks: `panic_bounds_check` of each bounds check. -/
def panics : List Nat := [92, 96, 100]

/-- The cuts' directives. -/
def cuts : List Nat := k1.i :: k2.i :: k3.i :: md.i :: ms.i :: panics

/-! ## The edges' ghosts -/

/-- The edge from the entry or `k3` to `md`: the captured `sizes`' address, `a`, `b`, `c`. -/
def σM (a b c : Sym) : List (Nat × Sym) := [(18, .load 1 0 8), (19, a), (20, b), (21, c)]

/-- The address of `sizes[x]` at `md`, `sizes`' pointer read from region 2. -/
def sizeAt (x : Sym) : Sym := .bin .add .W64 (.load 2 0 8) (.bin .mul .W64 x (.lit 8))

/-- The edge from `md` to `ms`: the sizes' addresses, `*a`, `*b`, `sizes`' length. -/
def σMM : List (Nat × Sym) :=
  [(22, sizeAt (.load 3 0 8)), (23, sizeAt (.load 4 0 8)), (24, sizeAt (.load 5 0 8)),
    (31, .load 3 0 8), (32, .load 4 0 8), (33, .load 2 8 8), (34, .load 2 0 8)]

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Median3
