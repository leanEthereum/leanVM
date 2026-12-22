module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Verifier.StackOffsetsClosure0Closure02

/-!
# `sort4_stable`'s cuts

`sort4_stable(v, dst, sizes.ptr, sizes.len)` for `stack_offsets`' closure, as the ingested code
`ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure02.code`: no loop and no call but the
bounds checks' panics. The frame (region 0) is the seven pushes below the return address, 56
bytes; region 1 the four words at RDI, region 2 the 32 bytes at RSI it writes.

The closure reads `sizes` at the four words, at addresses no region of the entry has: the cut
`b` after the pushes places each as a region of its own (3 to 6, read-only, bases ghosts 24 to 27)
by its alias `sizes.ptr + 8 v[i]`, `v[i]` read from region 1. The panic blocks are cuts
(`panics`), so that their paths end before the `call`, refuted by the words' bounds.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Sort4

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The entry: the frame, the four words at RDI (ghost 5), the 32 bytes at RSI (ghost 4). -/
def entry : Cut2 := Cut2.entry 56 [(5, 32), (4, 32)] [] []

/-- The pushed callee-saved registers and the return address. -/
def pushW : List Write :=
  [⟨0, 56, 8, .var 16⟩, ⟨0, 48, 8, .var 7⟩, ⟨0, 40, 8, .var 15⟩, ⟨0, 32, 8, .var 14⟩,
    ⟨0, 24, 8, .var 13⟩, ⟨0, 16, 8, .var 12⟩, ⟨0, 8, 8, .var 1⟩]

/-- `v[i]`, read from region 1. -/
def wordSym (i : Nat) : Sym := .load 1 (8 * i) 8

/-- The address of the size of the element `x`. -/
def sizeOf (x : Sym) : Sym := .bin .add .W64 (.var 3) (.bin .mul .W64 x (.lit 8))

/-- The element `v[i]`'s size, at `sizes.ptr + 8 v[i]` (region `3 + i`). -/
def sizeAlias (i : Nat) : Sym × Nat × Int := (sizeOf (wordSym i), 3 + i, 0)

/-- After the pushes: the sizes of the words `v[i]` (regions 3 to 6). -/
def b : Cut2 where
  i := 8
  rs := [(17, 64), (5, 32), (4, 32), (24, 8), (25, 8), (26, 8), (27, 8)]
  regs := [(.rsp, .ptr 0 0), (.rdi, .ptr 1 0), (.rsi, .ptr 2 0), (.rdx, .var 3), (.rcx, .var 2)]
  words := pushW
  dirty := [(0, 0, 56)]
  ro := [1, 3, 4, 5, 6]
  aliases := [sizeAlias 0, sizeAlias 1, sizeAlias 2, sizeAlias 3]

/-- The regions every cut after `b` has. -/
def rsB : List (Nat × Nat) := [(17, 64), (5, 32), (4, 32), (24, 8), (25, 8), (26, 8), (27, 8)]

/-- The words every cut after `b` knows. -/
def wordsB : List Write := pushW

/-- `c1` as an index: R10's low byte, zero-extended. -/
def c1x : Sym := .un (.zext .W8) .W32 (.var 30)

/-- `!c1` as an index: R10's low byte flipped, zero-extended. -/
def nc1x : Sym := .un (.zext .W8) .W32 (.bin .merge .W8 (.var 30) (.bin .xor .W8 (.var 30) (.lit 1)))

/-- An element's size at `sizes.ptr + 8 x` (region `r`). -/
def sizeAt (x : Sym) (r : Nat) : Sym × Nat × Int :=
  (.bin .add .W64 (.var 3) (.bin .mul .W64 x (.lit 8)), r, 0)

/-- The first two comparisons made: R10 `c1 = is_less(v[1], v[0])` (ghost 30), R15
`c2 = is_less(v[3], v[2])` (ghost 31), each `0` or `1`. -/
def c : Cut2 where
  i := 37
  rs := rsB
  regs := [(.rsp, .ptr 0 0), (.rdi, .ptr 1 0), (.rsi, .ptr 2 0), (.rdx, .var 3), (.rcx, .var 2),
    (.r10, .var 30), (.r15, .var 31)]
  words := wordsB
  dirty := [(0, 0, 56)]
  ro := [1, 3, 4, 5, 6]
  aliases := [sizeAlias 0, sizeAlias 1, sizeAlias 2, sizeAlias 3]
  bounds := [(.var 30, 2), (.var 31, 2), (c1x, 2)]

/-- Before the third comparison, `is_less(c, a)`: RAX `c = v[2 + c2]` (ghost 32), R8
`a = v[c1]` (ghost 33), R11 the address of `d = v[3 - c2]` (region 7, base ghost 34); the sizes of
`a` and `c` (regions 8 and 9, bases ghosts 35 and 36). -/
def d : Cut2 where
  i := 48
  rs := rsB ++ [(34, 8), (35, 8), (36, 8), (37, 8), (38, 8)]
  regs := [(.rsp, .ptr 0 0), (.rdi, .ptr 1 0), (.rsi, c1x), (.rdx, .var 3), (.rcx, .var 2),
    (.rax, .var 32), (.r8, .var 33), (.r10, .var 30), (.r11, .ptr 7 0), (.r14, .ptr 2 0),
    (.r15, .var 31)]
  words := wordsB
  dirty := [(0, 0, 56)]
  ro := [1, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  aliases := [sizeAlias 0, sizeAlias 1, sizeAlias 2, sizeAlias 3, sizeAt (.var 33) 8,
    sizeAt (.var 32) 9, sizeAt (.loadx 1 0 (.bin .mul .W64 nc1x (.lit 8)) 8) 10,
    sizeAt (.load 7 0 8) 11]
  bounds := [(.var 30, 2), (.var 31, 2), (c1x, 2), (nc1x, 2)]

/-- Before the fifth comparison, `is_less(unknown_right, unknown_left)`: R10, R15 the addresses of
`unknown_right` and `unknown_left` (regions 8 and 9, bases ghosts 39 and 40), R12 `b`'s (region 10,
ghost 41), R11 `d`'s (region 7); RAX `c`, R8 `a`; BPL `c4 = is_less(d, b)` (ghost 42), BL
`c3 = is_less(c, a)` (ghost 43); the destination's address saved at RSP; the sizes of the two
unknowns (regions 11 and 12, ghosts 44 and 45). -/
def f : Cut2 where
  i := 84
  rs := rsB ++ [(34, 8), (39, 8), (40, 8), (41, 8), (44, 8), (45, 8)]
  regs := [(.rsp, .ptr 0 0), (.rdx, .var 3), (.rcx, .var 2), (.rax, .var 32), (.r8, .var 33),
    (.r10, .ptr 8 0), (.r15, .ptr 9 0), (.r12, .ptr 10 0), (.r11, .ptr 7 0), (.rbp, .var 42),
    (.rbx, .var 43)]
  words := wordsB ++ [⟨0, 0, 8, .ptr 2 0⟩]
  dirty := [(0, 0, 56)]
  ro := [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
  aliases := [sizeAt (.load 9 0 8) 11, sizeAt (.load 8 0 8) 12]

/-- The panic blocks: `panic_bounds_check` of each bounds check. -/
def panics : List Nat := [122, 127, 132, 137, 142]

/-! ## The edges' ghosts -/

/-- The edge from the entry to `b`: the words and their sizes' addresses. -/
def σB : List (Nat × Sym) :=
  [(24, sizeOf (wordSym 0)), (25, sizeOf (wordSym 1)), (26, sizeOf (wordSym 2)),
    (27, sizeOf (wordSym 3))]

/-- A comparison's bit, `0` or `1`, as SETB leaves it in a cleared 32-bit register. -/
def bit32 (c : SBool) : Sym := .un .trunc .W32 (.bin .merge .W8 (.lit 0) (.ite c (.lit 1) (.lit 0)))

/-- `is_less(x, y)` of the closure, the sizes `sx`, `sy` of `y` and `x` loaded: `x < y` when the
sizes are equal, else `sx < sy`. -/
def lessBit (sx sy x y : Sym) : Sym :=
  .ite (.cmp .eq .W64 sx sy) (bit32 (.cmp .ult .W64 x y)) (bit32 (.cmp .ult .W64 sx sy))

/-- The edge from `b` to `c`: `c1 = is_less(v[1], v[0])`, `c2 = is_less(v[3], v[2])`. -/
def σC : List (Nat × Sym) :=
  [(30, lessBit (.load 3 0 8) (.load 4 0 8) (wordSym 1) (wordSym 0)),
    (31, .un (.zext .W8) .W32 (lessBit (.load 5 0 8) (.load 6 0 8) (wordSym 3) (wordSym 2)))]

/-- `3 - c2` as an index: `c2 XOR 3`. -/
def dIdx : Sym := .bin .xor .W32 (.un .trunc .W32 (.var 31)) (.lit 3)

/-- `b = v[!c1]`, at `c`. -/
def bVal : Sym := .loadx 1 0 (.bin .mul .W64 nc1x (.lit 8)) 8

/-- The edge from `c` to `d`: `c`, `a`, `d`'s address, the sizes' addresses of `a`, `c`, `b`, `d`. -/
def σD : List (Nat × Sym) :=
  [(32, .loadx 1 16 (.bin .mul .W64 (.var 31) (.lit 8)) 8),
    (33, .loadx 1 0 (.bin .mul .W64 c1x (.lit 8)) 8),
    (34, .bin .add .W64 (.ptr 1 0) (.bin .mul .W64 dIdx (.lit 8))),
    (35, sizeOf (.loadx 1 0 (.bin .mul .W64 c1x (.lit 8)) 8)),
    (36, sizeOf (.loadx 1 16 (.bin .mul .W64 (.var 31) (.lit 8)) 8)),
    (37, sizeOf bVal),
    (38, sizeOf (.loadx 1 0 (.bin .mul .W64 dIdx (.lit 8)) 8))]

/-- A byte's test: not zero (`TEST r8, r8` then `CMOVNE`). -/
def tst (v : Sym) : SBool := SBool.not (.cmp .eq .W8 (.bin .and .W8 v v) (.lit 0))

/-- `c3 = is_less(c, a)`, at `d`. -/
def c3Sym : Sym := lessBit (.load 8 0 8) (.load 9 0 8) (.var 32) (.var 33)

/-- `c4 = is_less(d, b)`, at `d`. -/
def c4Sym : Sym := lessBit (.load 10 0 8) (.load 11 0 8) (.load 7 0 8) bVal

/-- The addresses of `a`, `b`, `c` at `d`. -/
def pA : Sym := .bin .add .W64 (.ptr 1 0) (.bin .mul .W64 c1x (.lit 8))
def pB : Sym := .bin .add .W64 (.ptr 1 0) (.bin .mul .W64 nc1x (.lit 8))
def pC : Sym := .bin .add .W64 (.bin .add .W64 (.ptr 1 0) (.bin .mul .W64 (.var 31) (.lit 8))) (.lit 16)

/-- `unknown_right`, `unknown_left` and their values, at `d`. -/
def urP : Sym := .ite (tst c4Sym) (.ptr 7 0) (.ite (tst c3Sym) pB pC)
def ulP : Sym := .ite (tst c3Sym) pA (.ite (tst c4Sym) pC pB)
def urV : Sym := .ite (tst c4Sym) (.load 7 0 8) (.ite (tst c3Sym) bVal (.var 32))
def ulV : Sym := .ite (tst c3Sym) (.var 33) (.ite (tst c4Sym) (.var 32) bVal)

/-- The edge from `d` to `f`. -/
def σF : List (Nat × Sym) :=
  [(39, urP), (40, ulP), (41, pB), (42, c4Sym), (43, c3Sym), (44, sizeOf ulV), (45, sizeOf urV)]

/-- `c5 = is_less(unknown_right, unknown_left)`, at `f`. -/
def c5Sym : Sym := lessBit (.load 11 0 8) (.load 12 0 8) (.load 8 0 8) (.load 9 0 8)

/-- The four words `sort4_stable` writes at RSI: the minimum, the two unknowns in order, the
maximum, at `f`. -/
def outW : List Sym :=
  [.ite (tst (.var 43)) (.var 32) (.var 33), .ite (tst c5Sym) (.load 8 0 8) (.load 9 0 8),
    .ite (tst c5Sym) (.load 9 0 8) (.load 8 0 8), .ite (tst (.var 42)) (.load 10 0 8) (.load 7 0 8)]

/-- The cuts' directives. -/
def cuts : List Nat := b.i :: c.i :: d.i :: f.i :: panics

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Sort4
