module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Verifier.MultilinearStackOffsets

/-!
# `stack_offsets`' cuts

`verifier::multilinear::stack_offsets` of the pinned `x86v3clmul` tier, as the ingested code
`ProverX64V3Clmul.Verifier.MultilinearStackOffsets.code`. The frame (region 0) is the six pushes,
24 bytes of locals and the callee's return slot: 80 bytes below the return address; the locals at
offsets 8, 16, 24 are the closure (`sizes`' pointer and length, then the locals' address). Region 1
is the result's 32 bytes at RDI, regions 2 to 4 the GOT slots of `malloc`, `calloc`, `free`, regions
5 to 9 the constant pools `.LCPI1167_0` (the lanes `0, 1, 2, 3`) to `.LCPI1167_4` (`4`, `8`, `12`,
`16`). A cut's own regions follow, from 10.

The buffers `stack_offsets` allocates, `8 n` bytes each, have no region of their own (a region's
size is a constant): a cut that accesses one places the bytes it reaches as a region at their
address (`aliases`), its facts saying what the rest holds.

The cuts, with their directives:

- `entry` (0): the regions above; `malloc` returns to 16;
- `pm` (16): after `malloc`, RAX its result (ghost 26); `handle_error` returns to 166;
- `v` (45): the fill's vector loop, the 128 bytes it stores (region 10) at RBX + RSI;
- `t4` (71): the fill's four-lane loop, the 32 bytes it stores (region 10) at RBX + 8 RDX;
- `t1` (94): the fill's scalar loop, the word it stores (region 10) at RBX + 8 RAX; `calloc`
  returns to 110;
- `si` (87), `sd` (151): the calls of `insertion_sort_shift_left` and `driftsort_main`, which return
  to 92 and 156;
- `ri` (92), `rd` (156): after the sort; `calloc` returns to 110;
- `pc` (110): after `calloc`, RAX its result (ghost 32); `handle_error` returns to 170;
- `f` (116): the fold's head, the order's word it reads (region 10, read-only) at RBX + RDX;
  `panic_bounds_check` returns to 161;
- `gq` (120): the fold's body, the size (region 10, read-only) at R13 + 8 RDI and the offset it
  stores (region 11) at RBP + 8 RDI;
- `e` (128): the fold's end, RAX the total; `free` returns to 137;
- `x` (137): after `free`: the result's words and the return.

Ghosts: 0 to 16 the entry's registers and return address, 17 the frame's base, 18 to 25 the label
regions' bases; 26 the order's buffer, 27 its byte count `8 n`, 28 the bytes a cut places, 29 the
fill's position (bytes in `v`, elements in `t4` and `t1`), 30 the end of a fill loop, 31 the elements
the vector loop fills, 41 to 44 the lanes of YMM0; 32 the offsets' buffer, 33 the fold's position
(bytes), 34 its running total, 35 the size's address, 36 the index the fold reads, 37 the log-size.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

set_option Elab.async false

@[expose] public section

/-- The GOT slots `stack_offsets` calls through. -/
def syms : List Label := ["malloc", "calloc", "free"]

/-- The constant pools: the lanes `0, 1, 2, 3`, then `4`, `8`, `12`, `16`. -/
def pools : List (Label × Nat) :=
  [(".LCPI1167_0", 32), (".LCPI1167_1", 8), (".LCPI1167_2", 8), (".LCPI1167_3", 8),
    (".LCPI1167_4", 8)]

/-- The pools' words. -/
def poolW : List Write :=
  [⟨5, 0, 8, .lit 0⟩, ⟨5, 8, 8, .lit 1⟩, ⟨5, 16, 8, .lit 2⟩, ⟨5, 24, 8, .lit 3⟩, ⟨6, 0, 8, .lit 4⟩,
    ⟨7, 0, 8, .lit 8⟩, ⟨8, 0, 8, .lit 12⟩, ⟨9, 0, 8, .lit 16⟩]

/-- The GOT slots' words. -/
def gotW : List Write := gotWords 1 syms

/-- The label regions. -/
def labs : List (Label × Nat) := gotLabs syms ++ pools

/-- The read-only regions: the label regions. -/
def roL : List Nat := [2, 3, 4, 5, 6, 7, 8, 9]

/-- The entry: the frame, the result (RDI, 32 bytes), the label regions; `malloc` returns to 16. -/
def entry : Cut2 := Cut2.entry 80 [(5, 32)] labs (gotW ++ poolW) 16 roL

/-- The regions every cut has. -/
def rs0 : List (Nat × Nat) :=
  [(17, 88), (5, 32), (18, 8), (19, 8), (20, 8), (21, 32), (22, 8), (23, 8), (24, 8), (25, 8)]

/-- The label regions' indices. -/
def labels0 : List (Label × Nat) := labs.mapIdx fun j q => (q.1, 2 + j)

/-- The pushed callee-saved registers and the return address. -/
def pushW : List Write :=
  [⟨0, 80, 8, .var 16⟩, ⟨0, 72, 8, .var 7⟩, ⟨0, 64, 8, .var 15⟩, ⟨0, 56, 8, .var 14⟩,
    ⟨0, 48, 8, .var 13⟩, ⟨0, 40, 8, .var 12⟩, ⟨0, 32, 8, .var 1⟩]

/-- The words every cut knows. -/
def words0 : List Write := pushW ++ gotW ++ poolW

/-- The closure in the locals: `sizes`' pointer and length, the locals' address. -/
def closW : List Write := [⟨0, 8, 8, .var 4⟩, ⟨0, 16, 8, .var 3⟩, ⟨0, 24, 8, .ptr 0 8⟩]

/-- The registers every cut after the entry's `malloc` keeps: the result, `sizes`, `n`, `8 n`. -/
def keep : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.r15, .ptr 1 0), (.r13, .var 4), (.r14, .var 3), (.r12, .var 27)]

/-- After `malloc`: RAX its result (ghost 26). -/
def pm : Cut2 where
  i := 16
  rs := rs0
  regs := keep ++ [(.rax, .var 26), (.rbx, .var 1), (.rbp, .var 7)]
  words := words0
  bounds := [alignFact 5 32]
  dirty := [(0, 0, 80)]
  labels := labels0
  ro := roL
  ret := 166

/-- The registers the fill keeps: the order's buffer. -/
def fillR : List (Reg64 × Sym) := keep ++ [(.rbx, .var 26), (.rbp, .var 7)]

/-- The fill's vector loop: RSI the bytes filled (ghost 29), RDX their end (30), RAX the elements
(31); YMM0 the next four elements (41 to 44), YMM1 to YMM4 the steps `4`, `8`, `12`, `16`; the 128
bytes at RBX + RSI (region 10, born). -/
def v : Cut2 where
  i := 45
  rs := rs0 ++ [(28, 128)]
  regs := fillR ++ [(.rsi, .var 29), (.rdx, .var 30), (.rax, .var 31),
    (.rcx, .lit 1152921504606846960)]
  vregs := [(.mm0, [.var 41, .var 42, .var 43, .var 44]), (.mm1, [.lit 4, .lit 4, .lit 4, .lit 4]),
    (.mm2, [.lit 8, .lit 8, .lit 8, .lit 8]), (.mm3, [.lit 12, .lit 12, .lit 12, .lit 12]),
    (.mm4, [.lit 16, .lit 16, .lit 16, .lit 16])]
  words := words0
  dirty := [(0, 0, 80), (10, 0, 128)]
  born := [10]
  labels := labels0
  ro := roL
  aliases := [(.bin .add .W64 (.var 26) (.var 29), 10, 0)]

/-- The fill's four-lane loop: RDX the elements filled (29), RAX their end (30); YMM0 the next four
(41 to 44), YMM1 the step `4`; the 32 bytes at RBX + 8 RDX (region 10, born). -/
def t4 : Cut2 where
  i := 71
  rs := rs0 ++ [(28, 32)]
  regs := fillR ++ [(.rdx, .var 29), (.rax, .var 30)]
  vregs := [(.mm0, [.var 41, .var 42, .var 43, .var 44]), (.mm1, [.lit 4, .lit 4, .lit 4, .lit 4])]
  words := words0
  dirty := [(0, 0, 80), (10, 0, 32)]
  born := [10]
  labels := labels0
  ro := roL
  aliases := [(.bin .add .W64 (.var 26) (.bin .mul .W64 (.var 29) (.lit 8)), 10, 0)]

/-- The fill's scalar loop: RAX the elements filled (29); the word at RBX + 8 RAX (region 10, born);
`calloc` returns to 110. -/
def t1 : Cut2 where
  i := 94
  rs := rs0 ++ [(28, 8)]
  regs := fillR ++ [(.rax, .var 29)]
  words := words0
  dirty := [(0, 0, 80), (10, 0, 8)]
  born := [10]
  labels := labels0
  ro := roL
  aliases := [(.bin .add .W64 (.var 26) (.bin .mul .W64 (.var 29) (.lit 8)), 10, 0)]
  ret := 110

/-- The call of `insertion_sort_shift_left`, the closure in the locals; it returns to 93. -/
def si : Cut2 where
  i := 87
  rs := rs0
  regs := fillR
  words := words0 ++ closW
  dirty := [(0, 0, 80)]
  labels := labels0
  ro := roL
  ret := 92

/-- The call of `driftsort_main`; it returns to 156. -/
def sd : Cut2 := { si with i := 151, ret := 156 }

/-- After `insertion_sort_shift_left`; `calloc` returns to 110. -/
def ri : Cut2 := { si with i := 92, ret := 110 }

/-- After `driftsort_main`; `calloc` returns to 110. -/
def rd : Cut2 := { si with i := 156, ret := 110 }

/-- After `calloc`: RAX its result (ghost 32). -/
def pc : Cut2 where
  i := 110
  rs := rs0
  regs := fillR ++ [(.rax, .var 32)]
  words := words0
  dirty := [(0, 0, 80)]
  labels := labels0
  ro := roL
  ret := 170

/-- The registers the fold keeps: the offsets' buffer, its position (33) and running total (34). -/
def foldR : List (Reg64 × Sym) :=
  keep ++ [(.rbx, .var 26), (.rbp, .var 32), (.rdx, .var 33), (.rax, .var 34)]

/-- The fold's head: the order's word at RBX + RDX (region 10, born, read-only). -/
def f : Cut2 where
  i := 116
  rs := rs0 ++ [(28, 8)]
  regs := foldR
  words := words0
  dirty := [(0, 0, 80)]
  born := [10]
  labels := labels0
  ro := roL ++ [10]
  ret := 161
  aliases := [(.bin .add .W64 (.var 26) (.var 33), 10, 0)]

/-- The fold's body: RDI the index (36), its size at R13 + 8 RDI (region 10, read-only), its offset
at RBP + 8 RDI (region 11, born). -/
def gq : Cut2 where
  i := 120
  rs := rs0 ++ [(35, 8), (28, 8)]
  regs := foldR ++ [(.rdi, .var 36)]
  words := words0
  dirty := [(0, 0, 80), (11, 0, 8)]
  born := [11]
  labels := labels0
  ro := roL ++ [10]
  aliases := [(.bin .add .W64 (.var 4) (.bin .mul .W64 (.var 36) (.lit 8)), 10, 0),
    (.bin .add .W64 (.var 32) (.bin .mul .W64 (.var 36) (.lit 8)), 11, 0)]

/-- The fold's end: RAX the total (34); the log-size, then `free` of the order's buffer, which
returns to 137. -/
def e : Cut2 where
  i := 128
  rs := rs0
  regs := keep ++ [(.rbx, .var 26), (.rbp, .var 32), (.rax, .var 34)]
  words := words0
  dirty := [(0, 0, 80)]
  labels := labels0
  ro := roL
  ret := 137

/-- After `free` (and for no sizes, from the entry): R12 the log-size (37), RBP the offsets'
buffer. -/
def x : Cut2 where
  i := 137
  rs := rs0
  regs := [(.rsp, .ptr 0 8), (.r15, .ptr 1 0), (.r14, .var 3), (.rbp, .var 32), (.r12, .var 37)]
  words := words0
  dirty := [(0, 0, 80)]
  labels := labels0
  ro := roL

/-- The cuts' directives. -/
def cuts : List Nat := [16, 45, 71, 94, 87, 151, 92, 156, 110, 116, 120, 128, 137]

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets
