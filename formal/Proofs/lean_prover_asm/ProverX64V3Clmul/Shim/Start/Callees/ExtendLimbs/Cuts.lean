module

public import ProverX64V3Clmul.Shim.StartK.ExtendLimbs
public import ProverX64V3Clmul.Shim.Callees.Frame
public meta import ProverX64V3Clmul.Shim.Callees.Frame
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Prove.DecodeClosure7Map
public meta import Bridge.ProverX64V3Clmul.Code.Prove.DecodeClosure7Map
public import ProverAsm.Bus.X64.LayoutTables.Extend.Start
public meta import ProverAsm.Bus.X64.LayoutTables.Extend.Start

/-!
# `Vec<F192>::extend_trusted` over value triples: its cuts and walks

`extend_trusted(vec, begin, end)` (`Prove.DecodeClosure7Map`, `.Lfunc_begin6`) copies the `n`
triples (24 bytes each) from `begin` to `end` after the `Vec`'s `len` elements. It pushes RBX and
R12 to R15 (the frame, 48 bytes with the dead call's return slot), computes `n` as
`(end - begin) >> 3` times the inverse of `3`, and calls `do_reserve_and_handle` when `n` is above
`cap - len` (dead under `StartK.ExtendLimbsSpec`'s precondition). Then, for `n ≥ 8` and the two ranges
apart, the AVX loop copies four elements (96 bytes) at a time (`.LBB6_7`); the rest (or all) go by
one element when the count is odd (`.LBB6_9`) and two at a time (`.LBB6_13`); `.LBB6_15` stores the
length `len + n` and returns.

The cuts (directives): `entry` (0), `one` (35, `.LBB6_9`), `two` (58, `.LBB6_13`), `four`
(80, `.LBB6_7`), `fin` (92, `.LBB6_15`). Regions: 0 the frame, 1 the `Vec`; in the loops, 2 the
source's current elements (read-only) and 3 the destination's (born: the destination is outer
memory, the caller's buffer the function writes).

Ghosts: 3, 4, 5 the entry's RDX (`end`), RSI (`begin`), RDI (`vec`); 20 the buffer, 21 `n`, 22, 23
the regions' bases, 24 the length so far `len + i`, 25 the index `i`; the loops' cursors 26 to 29.
-/

namespace ProverX64V3Clmul.Shim.Start.ExtendLimbs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Shim.Callees
open ProverX64V3Clmul.Prove.DecodeClosure7Map
open ProverAsm.Bus.X64.LayoutTables.Extend (nS slotS)

set_option Elab.async false

@[expose] public section

/-- The mask `andq $0x0ffffffffffffffc` of the four-element loop's count. -/
abbrev mask4 : Nat := 1152921504606846972

/-- The four-element loop's count `R` as the code computes it. -/
abbrev RS : Sym := .bin .and .W64 (.lit mask4) nS

/-- The cuts' directives. -/
def cuts : List Nat := [35, 58, 80, 92]

/-- The entry: the frame (five pushes and the dead call's return slot), the `Vec`; the call of
`do_reserve_and_handle` returns to 108. -/
abbrev entry : Cut2 := entryC 48 [(.rdi, 24)] 108

/-- The pushes and the return address in the frame. -/
def pushW : List Write :=
  [⟨0, 48, 8, .var 16⟩, ⟨0, 40, 8, .var Reg64.r15.idx⟩, ⟨0, 32, 8, .var Reg64.r14.idx⟩,
    ⟨0, 24, 8, .var Reg64.r13.idx⟩, ⟨0, 16, 8, .var Reg64.r12.idx⟩, ⟨0, 8, 8, .var Reg64.rbx.idx⟩]

/-- The registers every cut keeps: RSP, the `Vec` (RDI), the source's start (RBX), the buffer (RCX
or R8, by the cut), `n` (R14), and the untouched RBP, R13, R15. -/
def base : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rdi, .ptr 1 0), (.rbx, .var 4), (.r14, .var 21), (.rbp, .var Reg64.rbp.idx),
    (.r13, .var Reg64.r13.idx), (.r15, .var Reg64.r15.idx)]

/-- `3 x`, as `leaq (x,x,2)` computes it. -/
abbrev tri (x : Sym) : Sym := .bin .add .W64 x (.bin .mul .W64 x (.lit 2))

/-- Element `x` of the array at `p`: `p + 3 x · 8`. -/
abbrev elemAt (p x : Sym) : Sym := .bin .add .W64 p (.bin .mul .W64 (tri x) (.lit 8))

/-- **`.LBB6_9`** (35): one element, `i` (ghost 25), if `n` is odd; RAX `i`, RSI `len + i`
(ghost 24), RCX the buffer; region 2 source element `i`, region 3 destination element `len + i`. -/
def one : Cut2 where
  i := 35
  rs := [(17, 56), (5, 24), (22, 24), (23, 24)]
  regs := base ++ [(.rcx, .var 20), (.rax, .var 25), (.rsi, .var 24)]
  words := pushW
  aliases := [(elemAt (.var 4) (.var 25), 2, 0), (elemAt (.var 20) (.var 24), 3, 0)]
  dirty := [(0, 0, 48), (3, 0, 24)]
  born := [3]
  ro := [2]

/-- **`.LBB6_13`** (58): two elements at a time; R8 the source at the loop's start `i0` (ghost 26),
RCX the destination there (ghost 27), R9 `40 + 48 j` (ghost 28), RDX `-2 j` (ghost 29), RAX
`i0 - n`, RSI `len + i0` (ghost 24); regions 2 and 3 the pair `j`'s 48 bytes. -/
def two : Cut2 where
  i := 58
  rs := [(17, 56), (5, 24), (22, 48), (23, 48)]
  regs := base ++ [(.r8, .var 26), (.rcx, .var 27), (.r9, .var 28), (.rdx, .var 29), (.rax, .var 25),
    (.rsi, .var 24)]
  words := pushW
  aliases := [(.bin .add .W64 (.var 26) (.var 28), 2, 40), (.bin .add .W64 (.var 27) (.var 28), 3, 40)]
  dirty := [(0, 0, 48), (3, 0, 48)]
  born := [3]
  ro := [2]

/-- **`.LBB6_7`** (80): four elements at a time; RDX `96 j` (ghost 26), R8 the destination's start
(ghost 27), R9 the quadruples left (ghost 28), RAX `n` rounded down to four (ghost 25), RSI
`len + ` that (ghost 24); regions 2 and 3 the quadruple `j`'s 96 bytes. -/
def four : Cut2 where
  i := 80
  rs := [(17, 56), (5, 24), (22, 96), (23, 96)]
  regs := base ++ [(.rcx, .var 20), (.rdx, .var 26), (.r8, .var 27), (.r9, .var 28), (.rax, .var 25),
    (.rsi, .var 24)]
  words := pushW
  aliases := [(.bin .add .W64 (.var 4) (.var 26), 2, 0), (.bin .add .W64 (.var 27) (.var 26), 3, 0)]
  dirty := [(0, 0, 48), (3, 0, 96)]
  born := [3]
  ro := [2]

/-- **`.LBB6_15`** (92): RSI the final length (ghost 24). -/
def fin : Cut2 where
  i := 92
  rs := [(17, 56), (5, 24)]
  regs := [(.rsp, .ptr 0 8), (.rdi, .ptr 1 0), (.rsi, .var 24), (.rbp, .var Reg64.rbp.idx),
    (.r13, .var Reg64.r13.idx), (.r15, .var Reg64.r15.idx)]
  words := pushW
  dirty := [(0, 0, 48)]

end

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S
sym_walk wOne := run code (jumpTable code) cuts one.i one.S
sym_walk wTwo := run code (jumpTable code) cuts two.i two.S
sym_walk wFour := run code (jumpTable code) cuts four.i four.S
sym_walk wFin := run code (jumpTable code) [] fin.i fin.S


/-! ## The edges' checks

Each leaf's edge (`edgeOk2`, `exitOk`) and the writes the copies read back (`findWrite`), checked here,
in the walks' own module: their states are not exposed, and a kernel check of a walk's state from
another module is costly (standing rule 14). The leaves are numbered as the walks list them. -/

public section

theorem l9 : label_9Offset = 35 := by decide +kernel
theorem l13 : label_13Offset = 58 := by decide +kernel
theorem l7 : label_7Offset = 80 := by decide +kernel
theorem l15 : label_15Offset = 92 := by decide +kernel
theorem l16 : label_16Offset = 101 := by decide +kernel

/-- The entry's leaf 1, no triples: into `fin`. -/
theorem entryFinOk : edgeOk2 [(24, .load 1 16 8)] entry fin 2 wEntry.S1 [(0, 0, 48)] = true := by
  decide +kernel

/-- The entry's leaf 2, fewer than eight: into `one`. -/
theorem entryOneOk : edgeOk2 [(20, .load 1 8 8), (21, nS), (24, .load 1 16 8), (25, .lit 0),
    (22, elemAt (.var 4) (.lit 0)), (23, elemAt (.load 1 8 8) (.load 1 16 8))] entry one 2 wEntry.S2
    [(0, 0, 48)] = true := by
  decide +kernel

/-- The entry's leaf 3, eight or more and the ranges apart: into `four`. -/
theorem entryFourOk : edgeOk2 [(20, .load 1 8 8), (21, nS), (26, .lit 0), (27, slotS), (28, RS),
    (25, RS), (24, .bin .add .W64 RS (.load 1 16 8)), (22, .bin .add .W64 (.var 4) (.lit 0)),
    (23, .bin .add .W64 slotS (.lit 0))] entry four 2 wEntry.S3 [(0, 0, 48)] = true := by
  decide +kernel

/-- The entry's leaf 4, the ranges overlapping: into `one`. -/
theorem entryOneOk' : edgeOk2 [(20, .load 1 8 8), (21, nS), (24, .load 1 16 8), (25, .lit 0),
    (22, elemAt (.var 4) (.lit 0)), (23, elemAt (.load 1 8 8) (.load 1 16 8))] entry one 2 wEntry.S4
    [(0, 0, 48)] = true := by
  decide +kernel

/-- `one`'s leaf 1, `n` even with more to come: into `two`, nothing copied. -/
theorem oneTwoOk : edgeOk2 [(26, elemAt (.var 4) (.var 25)), (27, elemAt (.var 20) (.var 24)),
    (28, .lit 40), (29, .lit 0), (25, .bin .sub .W64 (.var 25) (.var 21)),
    (22, elemAt (.var 4) (.var 25)), (23, elemAt (.var 20) (.var 24))] one two 2 wOne.S1 [] = true := by
  decide +kernel

/-- `one`'s leaf 2, the last element: into `fin`. -/
theorem oneFinOk : edgeOk2 [(24, .bin .add .W64 (.var 24) (.lit 1))] one fin 2 wOne.S2 [(3, 0, 24)] =
    true := by
  decide +kernel

theorem oneFinW : ∀ t < 24, findWrite 3 t wOne.S2.mem = some (.load 2 (t / 8 * 8) 8, t % 8) := by
  decide +kernel

/-- `one`'s leaf 3, `n` odd with more to come: element `i` copied, into `two`. -/
theorem oneTwoOk' : edgeOk2 [(26, elemAt (.var 4) (.bin .add .W64 (.var 25) (.lit 1))),
    (27, elemAt (.var 20) (.bin .add .W64 (.var 24) (.lit 1))), (28, .lit 40), (29, .lit 0),
    (25, .bin .sub .W64 (.bin .add .W64 (.var 25) (.lit 1)) (.var 21)),
    (24, .bin .add .W64 (.var 24) (.lit 1)),
    (22, elemAt (.var 4) (.bin .add .W64 (.var 25) (.lit 1))),
    (23, elemAt (.var 20) (.bin .add .W64 (.var 24) (.lit 1)))] one two 2 wOne.S3 [(3, 0, 24)] = true := by
  decide +kernel

theorem oneTwoW' : ∀ t < 24, findWrite 3 t wOne.S3.mem = some (.load 2 (t / 8 * 8) 8, t % 8) := by
  decide +kernel

/-- `two`'s leaf 0, more pairs. -/
theorem twoTwoOk : edgeOk2 [(28, .bin .add .W64 (.lit 48) (.var 28)),
    (29, .bin .add .W64 (.lit 18446744073709551614) (.var 29)),
    (22, .bin .add .W64 (.var 22) (.lit 48)), (23, .bin .add .W64 (.var 23) (.lit 48))]
    two two 2 wTwo.S0 [(3, 0, 48)] = true := by
  decide +kernel

theorem twoTwoW : ∀ t < 48, findWrite 3 t wTwo.S0.mem = some (.load 2 (t / 8 * 8) 8, t % 8) := by
  decide +kernel

/-- `two`'s leaf 1, the last pair: into `fin`. -/
theorem twoFinOk : edgeOk2 [(24, .bin .sub .W64 (.var 24)
    (.bin .add .W64 (.lit 18446744073709551614) (.var 29)))] two fin 2 wTwo.S1 [(3, 0, 48)] = true := by
  decide +kernel

theorem twoFinW : ∀ t < 48, findWrite 3 t wTwo.S1.mem = some (.load 2 (t / 8 * 8) 8, t % 8) := by
  decide +kernel

/-- `four`'s leaf 0, more quadruples. -/
theorem fourFourOk : edgeOk2 [(26, .bin .add .W64 (.lit 96) (.var 26)),
    (28, .bin .add .W64 (.lit 18446744073709551612) (.var 28)),
    (22, .bin .add .W64 (.var 22) (.lit 96)), (23, .bin .add .W64 (.var 23) (.lit 96))]
    four four 2 wFour.S0 [(3, 0, 96)] = true := by
  decide +kernel

theorem fourFourW : ∀ t < 96, findWrite 3 t wFour.S0.mem = some (.load 2 (t / 8 * 8) 8, t % 8) := by
  decide +kernel

theorem fourW1 : ∀ t < 96, findWrite 3 t wFour.S1.mem = some (.load 2 (t / 8 * 8) 8, t % 8) := by
  decide +kernel

/-- `four`'s last quadruple, elements left: into `one`. -/
theorem fourOneOk : edgeOk2 [(22, elemAt (.var 4) (.var 25)), (23, elemAt (.var 20) (.var 24))]
    four one 2 wFour.S1 [(3, 0, 96)] = true := by
  decide +kernel

/-- `four`'s last quadruple, none left: into `fin`. -/
theorem fourFinOk : edgeOk2 [] four fin 2 wFour.S1 [(3, 0, 96)] = true := by
  decide +kernel

/-- `fin`'s return. -/
theorem finExitOk : exitOk 48 fin.toCut wFin.S0 (.var 16) [(1, 16, 24)] = true := by decide +kernel

/-- `fin` leaves the `Vec`'s first 16 bytes. -/
theorem finW1 : ∀ i < 16, findWrite 1 i wFin.S0.mem = none := by decide +kernel

/-- `fin` writes the length. -/
theorem finWl : ∀ t < 8, findWrite 1 (16 + t) wFin.S0.mem = some (.var 24, t) := by decide +kernel

end

end ProverX64V3Clmul.Shim.Start.ExtendLimbs
