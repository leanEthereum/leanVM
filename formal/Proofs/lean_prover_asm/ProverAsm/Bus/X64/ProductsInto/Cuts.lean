module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Bus.GkrProductsInto

/-!
# `gkr::products_into`'s cuts

`products_into(current, out)` of the pinned `x86v3clmul` tier, as the ingested code
`ProverX64V3Clmul.Bus.GkrProductsInto.code`:

- the frame (region 0): RBP and five callee-saved registers pushed, 48 bytes below the return
  address; RBP the frame pointer at offset 40;
- `andq $-64, %rsp; subq $3584, %rsp`: a 64-aligned local area (region 3, new at `f`, its base the
  realigned RSP, `Cfg.baseSub`), and the 8 bytes below it, the callees' return slot (region 4, the
  alias `ptr 3 (-8)`);
- `memcpy`'s GOT slot (region 1) and the reduction table `.LCPI308_0` (region 2), label regions of
  the entry;
- the vertical loop (`.LBB308_3`): per block `b` of 64 inputs (region 5, at `current + 1536 b`) the
  transpose into the local area, `memcpy` of it, two calls of the kernel (`VerticalProductsSpec`) and
  the sixteen products stored to the block's outputs (region 6, at `out + 384 b`);
- the scalar tail (`.LBB308_8`, `.LBB308_13`): per row `j`, the tuple (region 5, at
  `current + 96 j`) and its output (region 6, at `out + 24 j`).

The cuts, with their directives: `entry` (0), `f` (10, after the realignment), `o` (32, the
vertical loop's head), `mc` (92, after `memcpy`), `k1` (151) and `k2` (206, after the kernel's
calls), `t` (325, the tail's head), `b` (331, the tail's body).

Ghosts: the fixed ones (2, 3, 4, 5 the entry's RCX, RDX, RSI, RDI); 18 the GOT slot, 19 the
table's address; 20 the local area's base, 21 the return slot's; 22 the block, 23 R14 in the
vertical loop, 24 the block's inputs, 25 the blocks, 26 the block's outputs; 27 the tail's row,
28 its output's address, 29 the outputs' end, 30 to 33 the table's words in YMM0 (ghosts, since an
edge cannot carry a load), 34 four times the row in the body, 35 the row's tuple.
-/

namespace ProverAsm.Bus.X64.ProductsInto

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The entry: the frame (48 bytes), `memcpy`'s GOT slot (region 1, ghost 18) and `.LCPI308_0`
(region 2, ghost 19). -/
def entry : Cut2 :=
  Cut2.entry 48 [] (gotLabs ["memcpy"] ++ [(".LCPI308_0", 32)]) (gotWords 0 ["memcpy"]) 0 [1, 2]

/-- The pushed registers and the return address. -/
def pushW : List Write :=
  [⟨0, 48, 8, .var 16⟩, ⟨0, 40, 8, .var 7⟩, ⟨0, 32, 8, .var 15⟩, ⟨0, 24, 8, .var 14⟩,
    ⟨0, 16, 8, .var 13⟩, ⟨0, 8, 8, .var 12⟩, ⟨0, 0, 8, .var 1⟩]

/-- The GOT slot's word. -/
def gotW : List Write := [⟨1, 0, 8, .label "memcpy"⟩]

/-- The regions every cut from `f` on has: the frame, the GOT slot, the table, the local area
(region 3, ghost 20) and the callees' return slot below it (region 4, ghost 21). -/
def baseRs : List (Nat × Nat) := [(17, 56), (18, 8), (19, 32), (20, 3584), (21, 8)]

/-- The local area's alignment and the table's. -/
def alignB : List (Sym × Nat) :=
  [alignFact 3 64, alignFact 3 32, alignFact 3 16, alignFact 2 32, alignFact 2 16]

/-- The label regions. -/
def labs : List (Label × Nat) := [(gotLabel "memcpy", 1), (".LCPI308_0", 2)]

/-- After the realignment (directive 10): RSP the local area's base. -/
def f : Cut2 where
  i := 10
  rs := baseRs
  regs := [(.rsp, .ptr 3 0), (.rbp, .ptr 0 40), (.rdi, .var 5), (.rsi, .var 4), (.rdx, .var 3),
    (.rcx, .var 2)]
  words := pushW ++ gotW
  labels := labs
  aliases := [(.ptr 3 (-8), 4, 0)]
  bounds := alignB
  ro := [1, 2]
  born := [3, 4]
  dirty := [(0, 0, 48)]

/-- The local words the loops keep: the output's address at 8, the input's at 16, the outputs'
count at 24, the inputs' at 32, the blocks' at 40. -/
def localW : List Write :=
  [⟨3, 8, 8, .var 3⟩, ⟨3, 16, 8, .var 5⟩, ⟨3, 24, 8, .var 2⟩, ⟨3, 32, 8, .var 4⟩,
    ⟨3, 40, 8, .var 25⟩]

/-- The dirty ranges from `f` on. -/
def dirtyB : List (Nat × Nat × Nat) := [(0, 0, 48), (3, 0, 3584), (4, 0, 8)]

/-- The vertical loop's head (directive 32): RSI the block (ghost 22), R14 ghost 23, 1360 bytes into
the block's inputs (region 5, ghost 24). -/
def o : Cut2 where
  i := 32
  rs := baseRs ++ [(24, 1536)]
  regs := [(.rsp, .ptr 3 0), (.rbp, .ptr 0 40), (.rsi, .var 22), (.r14, .var 23)]
  words := pushW ++ gotW ++ localW
  labels := labs
  aliases := [(.ptr 3 (-8), 4, 0), (.var 23, 5, 1360)]
  bounds := alignB
  ro := [1, 2, 5]
  born := [3, 4]
  dirty := dirtyB
  ret := 92

/-- The block's number at 48. -/
def blkW : List Write := [⟨3, 48, 8, .var 22⟩]

/-- After `memcpy` (directive 92). -/
def mc : Cut2 where
  i := 92
  rs := baseRs
  regs := [(.rsp, .ptr 3 0), (.rbp, .ptr 0 40), (.r14, .var 23)]
  words := pushW ++ gotW ++ localW ++ blkW
  labels := labs
  aliases := [(.ptr 3 (-8), 4, 0)]
  bounds := alignB
  ro := [1, 2]
  born := [3, 4]
  dirty := dirtyB
  ret := 151

/-- The kernel's operands' pointers, callee-saved. -/
def kRegs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 3 0), (.rbp, .ptr 0 40), (.r14, .var 23), (.r15, .ptr 3 2176), (.rbx, .ptr 3 640),
    (.r12, .ptr 3 832), (.r13, .ptr 3 1024)]

/-- After the kernel's first call (directive 151). -/
def k1 : Cut2 where
  i := 151
  rs := baseRs
  regs := kRegs
  words := pushW ++ gotW ++ localW ++ blkW
  labels := labs
  aliases := [(.ptr 3 (-8), 4, 0)]
  bounds := alignB
  ro := [1, 2]
  born := [3, 4]
  dirty := dirtyB
  ret := 206

/-- The block's outputs' address as the store-back computes it: the output's address plus
`384 · b`. -/
def outAt : Sym :=
  .bin .add .W64 (.var 3)
    (.bin .shl .W64 (.bin .add .W64 (.var 22) (.bin .mul .W64 (.var 22) (.lit 2))) (.lit 7))

/-- After the kernel's second call (directive 206): the block's outputs (region 5, ghost 26). -/
def k2 : Cut2 where
  i := 206
  rs := baseRs ++ [(26, 384)]
  regs := kRegs
  words := pushW ++ gotW ++ localW ++ blkW
  labels := labs
  aliases := [(.ptr 3 (-8), 4, 0), (outAt, 5, 0)]
  bounds := alignB
  ro := [1, 2]
  born := [3, 4]
  dirty := dirtyB ++ [(5, 0, 384)]
  ret := 92

/-- `.LCPI308_0` in YMM0: its words, ghosts 30 to 33. -/
def tblV : List (RegMm × List Sym) := [(.mm0, [.var 30, .var 31, .var 32, .var 33])]

/-- The tail's head (directive 325): R11 the row (ghost 27), R9 its output's address (ghost 28),
RBX the outputs' end (ghost 29). -/
def t : Cut2 where
  i := 325
  rs := baseRs
  regs := [(.rsp, .ptr 3 0), (.rbp, .ptr 0 40), (.rbx, .var 29), (.r9, .var 28), (.r11, .var 27),
    (.r14, .var 5), (.rsi, .var 4), (.r8, .lit 12297829382473034411), (.rdx, .var 2)]
  vregs := tblV
  words := pushW ++ gotW ++ localW
  labels := labs
  aliases := [(.ptr 3 (-8), 4, 0)]
  bounds := alignB
  ro := [1, 2]
  born := [3, 4]
  dirty := dirtyB

/-- `3 · x`, as `leaq (x, x, 2)` computes it. -/
def m3 (x : Sym) : Sym := .bin .add .W64 x (.bin .mul .W64 x (.lit 2))

/-- The address of the row's element `4i + e` (RDI `4i`, ghost 34) as the body computes it. -/
def elemAt (x : Sym) : Sym := .bin .add .W64 (.var 5) (.bin .mul .W64 (m3 x) (.lit 8))

/-- The tail's body (directive 331): RDI four times the row (ghost 34), the row's inputs (region 5,
ghost 35) and its output (region 6, ghost 28). -/
def b : Cut2 where
  i := 331
  rs := baseRs ++ [(35, 96), (28, 24)]
  regs := [(.rsp, .ptr 3 0), (.rbp, .ptr 0 40), (.rbx, .var 29), (.r9, .ptr 6 0), (.r11, .var 27),
    (.r14, .var 5), (.rsi, .var 4), (.r8, .lit 12297829382473034411), (.rdi, .var 34),
    (.rdx, .var 2)]
  vregs := tblV
  words := pushW ++ gotW ++ localW
  labels := labs
  aliases := [(.ptr 3 (-8), 4, 0), (elemAt (.var 34), 5, 0),
    (elemAt (.bin .add .W64 (.var 34) (.lit 2)), 5, 48), (elemAt (.bin .add .W64 (.var 34) (.lit 3)), 5, 72)]
  bounds := alignB
  ro := [1, 2, 5]
  born := [3, 4]
  dirty := dirtyB ++ [(6, 0, 24)]

/-- A panic's call: the block before the call at directive `i`, returning at `r` (each walk's calls
must return where its cut says). -/
def pnc (i r : Nat) : Cut2 where
  i := i
  rs := baseRs
  regs := [(.rsp, .ptr 3 0)]
  words := []
  labels := labs
  aliases := [(.ptr 3 (-8), 4, 0)]
  ro := [1, 2]
  born := [3, 4]
  dirty := dirtyB
  ret := r

/-- The panics: `panic_bounds_check` from `.LBB308_18`, `.LBB308_16` and `.LBB308_19`,
`assert_failed` from `.LBB308_17`. -/
def p18 : Cut2 := pnc 461 465
def p17 : Cut2 := pnc 476 483
def p16 : Cut2 := pnc 483 488
def p19 : Cut2 := pnc 488 493

/-- The cuts' directives. -/
def cuts : List Nat := [10, 32, 92, 151, 206, 325, 331, 461, 476, 483, 488]

end

end ProverAsm.Bus.X64.ProductsInto
