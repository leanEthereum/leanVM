module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirLanesFoldRows

/-!
# `whir_lanes::fold_rows`' cuts

`fold_rows(rows, width, r)` (`pcs::whir_lanes`) of the pinned `x86v3clmul` tier, as the ingested
code `ProverX64V3Clmul.Whir.WhirLanesFoldRows.code`: the capacity `⌈n / 2w⌉ · w` by a 64- or a
32-bit `div` (`step_div`, beside the walks), `malloc(24 · cap)` through the GOT, the challenge's
Karatsuba operands in the frame, then a loop over the chunks of `2w` rows (`.LBB693_12`) and, per
chunk, a loop over its `w` outputs (`.LBB693_25`): `lo + r·(lo + hi)`, `hi` zero past the chunk.

The frame (region 0) is the six pushes, 120 bytes and the callee's return slot: 176 bytes below
the return address, RSP at its offset 8 in the body. Its slots, as offsets in the region (`8` above
the code's `(%rsp)` offsets): the `Vec` (capacity, pointer, length) at 8, 16, 24; the pointer again
at 32; `r`'s limbs `r0, r1` at 40; the result's address at 56; `3w` at 64, `2w` at 72; the next
chunk's address at 80; `r0 ^ r2, r1 ^ r2` at 88; `r2, r0 ^ r1` at 104. Region 1 is the result's 24 bytes at RDI, region 2
the challenge's 24 at R8 (read-only), region 3 `malloc`'s GOT slot, region 4 the table
`.LCPI693_0` (both read-only label regions).

Ghosts: 2, 3, 4 the entry's RCX (`w`), RDX (`n`), RSI (the rows); 18, 19 the label regions' bases;
20, 21 the quotient and the remainder of `n` by `2w` (placed at the entry, for `step_div`); 22 `2w`;
23 the quotient in R12; 24 the capacity; 25 the pointer; 26 the length; 27 `24 · cap`; 28 the rows
left; 29 the chunk; 30 to 35 the challenge's operands; 36 `3w`; 40 to 46 the outputs' loop
(`Cut ih`); 47, 48 the rows `lo`, `hi`; 50 to 55 the product's operands; 56 the output.
-/

namespace ProverAsm.Whir.X64.FoldRows

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Whir.WhirLanesFoldRows

set_option Elab.async false

@[expose] public section

/-- The table `.LCPI693_0`'s two words. -/
def tab0 : Nat := 7815787534036572928
def tab1 : Nat := 14112292170975327407

/-- The label regions: `malloc`'s GOT slot and the table. -/
def labs : List (Label × Nat) := [(gotLabel "malloc", 8), (".LCPI693_0", 16)]

/-- The label regions' words. -/
def labW : List Write := [⟨3, 0, 8, .label "malloc"⟩, ⟨4, 0, 8, .lit tab0⟩, ⟨4, 8, 8, .lit tab1⟩]

/-- The entry: the frame, the result (RDI, 24 bytes), the challenge (R8, 24 bytes, read-only), the
label regions. -/
def entry : Cut2 := Cut2.entry 176 [(5, 24), (8, 24)] labs labW 214 [2, 3, 4]

/-- The pushed callee-saved registers and the return address, in the frame. -/
def pushW : List Write :=
  [⟨0, 176, 8, .var 16⟩, ⟨0, 168, 8, .var 7⟩, ⟨0, 160, 8, .var 15⟩, ⟨0, 152, 8, .var 14⟩,
    ⟨0, 144, 8, .var 13⟩, ⟨0, 136, 8, .var 12⟩, ⟨0, 128, 8, .var 1⟩]

/-- The regions every cut has. -/
def rs0 : List (Nat × Nat) := [(17, 184), (5, 24), (8, 24), (18, 8), (19, 16)]

/-- The label regions' places. -/
def labsAt : List (Label × Nat) := [(gotLabel "malloc", 3), (".LCPI693_0", 4)]

/-- `2w`, as the entry computes it. -/
def w2 : Sym := .bin .add .W64 (.var 2) (.var 2)

/-- At a `div`: RAX the dividend `n`, RDX zero, RBP `2w`, RBX `n`, R15 the rows. -/
def dc (i : Nat) (rax : Sym) : Cut2 where
  i := i
  rs := rs0
  regs := [(.rsp, .ptr 0 8), (.rax, rax), (.rdx, .lit 0), (.rcx, .var 2), (.rbx, .var 3),
    (.r15, .var 4), (.rdi, .ptr 1 0), (.r8, .ptr 2 0), (.rbp, w2)]
  words := pushW ++ labW
  dirty := [(0, 0, 176)]
  labels := labsAt
  ro := [2, 3, 4]

/-- At the 64-bit `div`. -/
def d64 : Cut2 := dc 19 (.var 3)

/-- At the 32-bit `div`. -/
def d32 : Cut2 := dc 25 (.un .trunc .W32 (.var 3))

/-- After a `div`: RAX the quotient (20), RDX the remainder (21). -/
def qc (i : Nat) : Cut2 where
  i := i
  rs := rs0
  regs := [(.rsp, .ptr 0 8), (.rax, .var 20), (.rdx, .var 21), (.rcx, .var 2), (.rbx, .var 3),
    (.r15, .var 4), (.rdi, .ptr 1 0), (.r8, .ptr 2 0), (.rbp, w2)]
  words := pushW ++ labW
  dirty := [(0, 0, 176)]
  labels := labsAt
  ro := [2, 3, 4]

/-- After the 64-bit `div`. -/
def q64 : Cut2 := qc 20

/-- After the 32-bit `div`. -/
def q32 : Cut2 := qc 26

/-- The capacity's computation: R12 the quotient (23), RDX the remainder; `capacity_overflow`
returns to 35. -/
def cp : Cut2 where
  i := 28
  rs := rs0
  regs := [(.rsp, .ptr 0 8), (.r12, .var 23), (.rdx, .var 21), (.rcx, .var 2), (.rbx, .var 3),
    (.r15, .var 4), (.rdi, .ptr 1 0), (.r8, .ptr 2 0), (.rbp, w2)]
  words := pushW ++ labW
  dirty := [(0, 0, 176)]
  labels := labsAt
  ro := [2, 3, 4]
  ret := 35

/-- The capacity (R12, 24) below `isize::MAX / 24`; `malloc` returns to 45. -/
def c5 : Cut2 where
  i := 35
  rs := rs0
  regs := [(.rsp, .ptr 0 8), (.r12, .var 24), (.rcx, .var 2), (.rbx, .var 3),
    (.r15, .var 4), (.rdi, .ptr 1 0), (.r8, .ptr 2 0), (.rbp, w2)]
  words := pushW ++ labW
  dirty := [(0, 0, 176)]
  labels := labsAt
  ro := [2, 3, 4]
  ret := 45

/-- The result's address at `48(%rsp)`. -/
def resW : Write := ⟨0, 56, 8, .ptr 1 0⟩

/-- After `malloc`: RAX its result (25), R12 the capacity (24), R13 its bytes (27), R14 `w`; the
challenge's address at `32(%rsp)`. -/
def pm : Cut2 where
  i := 45
  rs := rs0
  regs := [(.rsp, .ptr 0 8), (.rax, .var 25), (.r12, .var 24), (.r13, .var 27), (.r14, .var 2),
    (.rbx, .var 3), (.r15, .var 4), (.rbp, w2)]
  words := pushW ++ labW ++ [resW, ⟨0, 40, 8, .ptr 2 0⟩]
  dirty := [(0, 0, 176)]
  labels := labsAt
  ro := [2, 3, 4]
  ret := 218

/-- The frame's 16-byte slots the code moves with `vmovdqa`, at their region offsets 40, 88, 104
(the frame's base is `8` mod `16`). -/
def alignW : List (Sym × Nat) := [alignFactAt 0 40 16, alignFactAt 0 88 16, alignFactAt 0 104 16]

/-- The `Vec` about to be stored: R12 the capacity (24), RAX the pointer (25). -/
def vs : Cut2 where
  i := 54
  rs := rs0
  regs := [(.rsp, .ptr 0 8), (.rax, .var 25), (.r12, .var 24), (.rcx, .var 2), (.rbx, .var 3),
    (.r15, .var 4), (.r8, .ptr 2 0), (.rbp, w2)]
  words := pushW ++ labW ++ [resW]
  dirty := [(0, 0, 176)]
  labels := labsAt
  ro := [2, 3, 4]
  bounds := alignW

/-- `3w`, as the code computes it. -/
def w3 : Sym := .bin .add .W64 (.var 2) (.bin .mul .W64 (.var 2) (.lit 2))

/-- The `Vec` (capacity 24, pointer 25, length 26), `3w`, `2w`, and the challenge's Karatsuba
operands from its limbs `r0, r1, r2` (30, 31, 34): `r0, r1` at 40, `r0 ^ r2, r1 ^ r2` at 88,
`r2, r0 ^ r1` at 104. -/
def loopW : List Write :=
  [resW, ⟨0, 8, 8, .var 24⟩, ⟨0, 16, 8, .var 25⟩, ⟨0, 24, 8, .var 26⟩, ⟨0, 40, 8, .var 30⟩,
    ⟨0, 48, 8, .var 31⟩, ⟨0, 64, 8, w3⟩, ⟨0, 72, 8, w2⟩,
    ⟨0, 88, 8, .bin .xor .W64 (.var 34) (.var 30)⟩, ⟨0, 96, 8, .bin .xor .W64 (.var 34) (.var 31)⟩,
    ⟨0, 104, 8, .var 34⟩, ⟨0, 112, 8, .bin .xor .W64 (.var 31) (.var 30)⟩]

/-- The chunks' loop head: RBX the rows left (28), R15 the chunk (29), RSI the length, RAX the
pointer. -/
def oh : Cut2 where
  i := 89
  rs := rs0
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 28), (.r15, .var 29), (.rsi, .var 26), (.rax, .var 25),
    (.rcx, .var 2), (.rbp, w2)]
  words := pushW ++ labW ++ loopW
  dirty := [(0, 0, 176)]
  labels := labsAt
  ro := [2, 3, 4]
  ret := 210

/-- Within a chunk: the pointer at `24(%rsp)`, the end of the chunk at `72(%rsp)` (46). -/
def inW : List Write := loopW ++ [⟨0, 32, 8, .var 25⟩, ⟨0, 80, 8, .var 46⟩]

/-- Within a chunk: R9 `16 + 24 i` (40), R10 `i` (41), RDI its second half (42), R8 the outputs
(43), R12 the rows of the second half (44), RBX the rows left after it (45). -/
def inRegs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.r15, .var 29), (.r9, .var 40), (.r10, .var 41), (.rdi, .var 42),
    (.r8, .var 43), (.rcx, .var 2), (.r12, .var 44), (.rbx, .var 45), (.rsi, .var 26)]

/-- The outputs' loop head: the row `lo` (region 5, read-only, base 47) at `R15 + R9 - 16`. -/
def ih : Cut2 where
  i := 167
  rs := rs0 ++ [(47, 24)]
  regs := inRegs
  words := pushW ++ labW ++ inW
  dirty := [(0, 0, 176)]
  labels := labsAt
  ro := [2, 3, 4, 5]
  aliases := [(.bin .add .W64 (.var 29) (.var 40), 5, 16)]

/-- `lo` read (XMM0 its low limbs 50, 51, R11 its high limb 54); the row `hi` (region 5,
read-only, base 48) at `RDI + R9 - 16`. -/
def ihh : Cut2 where
  i := 174
  rs := rs0 ++ [(48, 24)]
  regs := inRegs ++ [(.r11, .var 54)]
  vregs := [(.mm0, [.var 50, .var 51])]
  words := pushW ++ labW ++ inW
  dirty := [(0, 0, 176)]
  labels := labsAt
  ro := [2, 3, 4, 5]
  aliases := [(.bin .add .W64 (.var 42) (.var 40), 5, 16)]

/-- The output (region 5, born, base 56) at `R8 + R9 - 16`. -/
def outRs : List (Nat × Nat) := rs0 ++ [(56, 24)]

def outAl : List (Sym × Nat × Int) := [(.bin .add .W64 (.var 43) (.var 40), 5, 16)]

/-- The product: `lo` (XMM0 50, 51, R11 54) and `s = lo + hi` (XMM1 52, 53, R14 55). -/
def ib : Cut2 where
  i := 114
  rs := outRs
  regs := inRegs ++ [(.r11, .var 54), (.r14, .var 55)]
  vregs := [(.mm0, [.var 50, .var 51]), (.mm1, [.var 52, .var 53])]
  words := pushW ++ labW ++ inW
  dirty := [(0, 0, 176), (5, 0, 24)]
  born := [5]
  labels := labsAt
  ro := [2, 3, 4]
  bounds := alignW ++ [alignFact 4 16]
  aliases := outAl

/-- The table's lanes. -/
def tabV : List Sym := [.lit tab0, .lit tab1]

def shr60 (x : Sym) : Sym := .bin .shr .W64 x (.lit 60)

/-- Before the first table lookup: `lo`'s low limbs (XMM0), `d2` (XMM1, 60, 61), the high words of
`d0, d1` (XMM2, 62, 63), their low words (XMM4, 64, 65), the nibbles (XMM3), the table (XMM5). -/
def l1 : Cut2 where
  i := 141
  rs := outRs
  regs := inRegs ++ [(.r11, .var 54)]
  vregs := [(.mm0, [.var 50, .var 51]), (.mm1, [.var 60, .var 61]), (.mm2, [.var 62, .var 63]),
    (.mm4, [.var 64, .var 65]), (.mm3, [shr60 (.var 62), shr60 (.var 63)]), (.mm5, tabV)]
  words := pushW ++ labW ++ inW
  dirty := [(0, 0, 176), (5, 0, 24)]
  born := [5]
  labels := labsAt
  ro := [2, 3, 4]
  aliases := outAl

/-- `z = 2h ^ h` of a high word `h`, as the code computes it (`vpaddq`, `vpxor`). -/
def zS (h : Sym) : Sym := .bin .xor .W64 (.bin .add .W64 h h) h

/-- The top nibble of `h` in both dwords of a lane (`vpshufd $238`), as the executor computes it. -/
def nibS (h : Sym) : Sym :=
  .bin .or .W64 (.un .trunc .W32 (shr60 h)) (.bin .shl .W64 (.bin .shr .W64 (shr60 h) (.lit 32)) (.lit 32))

/-- Before the second: `d2`'s high word in R14, its nibble (XMM4), `c0, c1` but for `z` (XMM3, 66,
67), `z` of `d0, d1` (XMM2). -/
def l2 : Cut2 where
  i := 150
  rs := outRs
  regs := inRegs ++ [(.r11, .var 54), (.r14, .var 61)]
  vregs := [(.mm0, [.var 50, .var 51]), (.mm1, [.var 60, .var 61]), (.mm2, [zS (.var 62), zS (.var 63)]),
    (.mm3, [.var 66, .var 67]), (.mm4, [nibS (.var 61), nibS (.var 61)]), (.mm5, tabV)]
  words := pushW ++ labW ++ inW
  dirty := [(0, 0, 176), (5, 0, 24)]
  born := [5]
  labels := labsAt
  ro := [2, 3, 4]
  aliases := outAl

/-- The cuts' directives, and the two unreachable stops: the loop at `.LBB693_15` (`w = 0`) and
`do_reserve_and_handle` (the capacity is the output's length). -/
def cuts : List Nat := [19, 20, 25, 26, 28, 35, 45, 54, 79, 89, 114, 141, 150, 167, 174, 178]

end

end ProverAsm.Whir.X64.FoldRows
