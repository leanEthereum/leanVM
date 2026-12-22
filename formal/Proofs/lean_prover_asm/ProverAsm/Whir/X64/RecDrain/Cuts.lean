module

public import Elf.X64.Sym.Cfg.Got
public import ProverAsm.Whir.X64.FoldRows.Cuts
public import ProverAsm.Whir.X64.RecDrain.Contract
public import Bridge.ProverX64V3Clmul.Code.Whir.RecursiveProverWithPreparedBasisClosure2Closure1

/-!
# `recDrainLabel`'s cuts

The trampoline of `drain_into_slots` for `map_reduce` at the OOD value, as the ingested code
`ProverX64V3Clmul.Whir.RecursiveProverWithPreparedBasisClosure2Closure1.code`: the view `v` read
(`pre`), `__tls_get_addr` for `WORKER_ID`'s block (`post`), the worker's slot taken (its tag zeroed),
then a loop over the claim's chunks (`oh`, `.LBB677_3`) and, per chunk, `Σ p[i]·eq[i]` over its rows:
`.LBB677_8` (`h8`, `l18`, `l28`) when the slot holds a value, which it then adds, `.LBB677_15`
(`h15`, `l115`, `l215`) when it holds none; at the end the slot written back (`ex`, `.LBB677_18`).

The frame (region 0) is the six pushes, 56 bytes and the callee's return slot: 112 bytes below the
return address, RSP at its offset 8 in the body. Its slots, as offsets in the region (`8` above the
code's `(%rsp)` offsets): `ev` at 8, `p`'s length at 16, `49152 · start + 16` at 24, `pv` at 32, the
slots' base at 40, the worker's offset `128 i` at 48, `stop` at 56.

Regions: 1 the environment `data` (16 bytes), 2 the table `.LCPI677_0` (a label region), 3 the view
`v` (24), 4 the run closure `rc` (8), 5 the map closure `mc` (16), 6 `p`'s pointer and length (16,
at `pv + 8`), 7 `eq`'s (16, at `ev + 8`), 8 `WORKER_ID` (8), 9 the worker's slot (32); in the inner
loops 10 the row of `p` and 11 the row of `eq` (24 each). All read-only but the frame and the slot.

Ghosts: 3, 4, 5 the entry's RDX (`stop`), RSI (`start`), RDI (`data`); 18 the table; 20 to 26 the
bases of regions 3 to 9; 27 `__tls_get_addr`'s result. At the chunks' loop head (`oh`): 30 the chunk
`t`, 31 `2048 (t + 1)`, 32 `-2048 t`, 33 `-49152 t`, 34 `49152 (t - start)`, 35 the slot's tag (its
low bit: a value), 36 to 38 the value's limbs, 39 to 44 the frame's words. In an inner loop: 45, 46
`eq`'s and `p`'s pointers plus 34, 47 the row's offset, 48 minus the rows left, 49 to 51 the sum's
limbs (`.LBB677_15`: 49 high, 50, 51 low), 52, 53 the rows' bases; 60 to 67 the product's words as
`fold_rows`' cuts name them. At the exit (`ex`): 70 the slots' base, 71 the worker's offset, 72 the
tag, 73 to 75 the value's limbs.
-/

namespace ProverAsm.Whir.X64.RecDrain

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Whir.RecursiveProverWithPreparedBasisClosure2Closure1
open ProverAsm.Whir.X64.FoldRows (tab0 tab1 tabV zS nibS shr60)

set_option Elab.async false

@[expose] public section

/-- The label region: the table. -/
def labs : List (Label × Nat) := [(tabLabel, 16)]

/-- The table's words. -/
def labW : List Write := [⟨2, 0, 8, .lit tab0⟩, ⟨2, 8, 8, .lit tab1⟩]

/-- The entry: the frame, the environment (RDI, 16 bytes, read-only), the table. -/
def entry : Cut2 := Cut2.entry 112 [(5, 16)] labs labW 0 [1, 2]

/-- The pushed callee-saved registers and the return address, in the frame. -/
def pushW : List Write :=
  [⟨0, 112, 8, .var 16⟩, ⟨0, 104, 8, .var 7⟩, ⟨0, 96, 8, .var 15⟩, ⟨0, 88, 8, .var 14⟩,
    ⟨0, 80, 8, .var 13⟩, ⟨0, 72, 8, .var 12⟩, ⟨0, 64, 8, .var 1⟩]

/-- The regions every cut has. -/
def rs0 : List (Nat × Nat) :=
  [(17, 120), (5, 16), (18, 16), (20, 24), (21, 8), (22, 16), (23, 16), (24, 16), (25, 8), (26, 32)]

/-- Its read-only regions. -/
def ro0 : List Nat := [1, 2, 3, 4, 5, 6, 7, 8]

/-- The label region's place. -/
def labsAt : List (Label × Nat) := [(tabLabel, 2)]

/-- The environment's pointers as the walks load them: `v` and `rc` from `data`, `mc` from `rc`,
`pv` and `ev` from `mc` (regions 6 and 7 start at their second word). -/
def alEnv : List (Sym × Nat × Int) :=
  [(.load 1 0 8, 3, 0), (.load 1 8 8, 4, 0), (.load 4 0 8, 5, 0), (.load 5 0 8, 6, -8),
    (.load 5 8 8, 7, -8)]

/-- `128 i`, the worker's offset, as the code computes it: `WORKER_ID · 1 << 7`. -/
def iS : Sym := .bin .shl .W64 (.bin .mul .W64 (.load 8 0 8) (.load 3 8 8)) (.lit 7)

/-- The worker's slot, as the code computes it. -/
def slotS : Sym := .bin .add .W64 (.load 3 0 8) iS

/-- Before `__tls_get_addr`: R12 the view, R14 `start`, R15 `data`, RBX `stop`; `__tls_get_addr`
returns to 14. -/
def pre : Cut2 where
  i := 12
  rs := rs0
  regs := [(.rsp, .ptr 0 8), (.r12, .ptr 3 0), (.r14, .var 4), (.r15, .ptr 1 0), (.rbx, .var 3)]
  words := pushW ++ labW
  dirty := [(0, 0, 112)]
  labels := labsAt
  ro := ro0
  aliases := alEnv
  ret := 14

/-- `WORKER_ID`'s `@DTPOFF`. -/
def dtpS : Sym := .label dtpoffLabel

/-- After `__tls_get_addr`: RAX its result (27), `WORKER_ID` at RAX plus `@DTPOFF`; the table's
alignment for its `vmovdqa`. -/
def post : Cut2 where
  i := 14
  rs := rs0
  regs := [(.rsp, .ptr 0 8), (.rax, .var 27), (.r12, .ptr 3 0), (.r14, .var 4), (.r15, .ptr 1 0),
    (.rbx, .var 3)]
  words := pushW ++ labW
  dirty := [(0, 0, 112)]
  labels := labsAt
  ro := ro0
  aliases := alEnv ++ [(.bin .add .W64 (.var 27) dtpS, 8, 0), (slotS, 9, 0)]
  bounds := [alignFact 2 16]
  ret := 298

/-- The frame's words in the loops. -/
def frW : List Write :=
  [⟨0, 8, 8, .var 39⟩, ⟨0, 16, 8, .var 40⟩, ⟨0, 24, 8, .var 41⟩, ⟨0, 32, 8, .var 42⟩,
    ⟨0, 40, 8, .var 43⟩, ⟨0, 48, 8, .var 44⟩, ⟨0, 56, 8, .var 3⟩]

/-- The words of every loop cut. -/
def loopW : List Write := pushW ++ labW ++ frW

/-- The inverse of `3` modulo `2^64`, the code's division by `3` and by `24`. -/
def inv3 : Nat := 12297829382473034411

/-- The dirty ranges past the call: the frame, the slot's tag. -/
def dirt : List (Nat × Nat × Nat) := [(0, 0, 112), (9, 0, 8)]

/-- **The chunks' loop head**: RBX `stop`, R14 the chunk (30), R15, R12, R11, RBP its multiples (31
to 34), R9 the slot's tag (35), XMM0 and RCX the value's limbs (36 to 38), XMM1 the table; `ev`
and `pv` at the frame's 8 and 32. -/
def oh : Cut2 where
  i := 71
  rs := rs0
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 3), (.r14, .var 30), (.r15, .var 31), (.r12, .var 32),
    (.r11, .var 33), (.rbp, .var 34), (.r9, .var 35), (.r8, .lit inv3), (.rcx, .var 38)]
  vregs := [(.mm0, [.var 36, .var 37]), (.mm1, tabV)]
  words := loopW
  dirty := dirt
  labels := labsAt
  ro := ro0
  aliases := [(.var 39, 7, -8), (.var 42, 6, -8)]
  ret := 290

/-- `.LBB677_21`, a slice past `eq`'s length: `slice_index_fail`, a stop entry, after the other
`slice_index_fail` (a chunk past `p`'s rows) that returns here. -/
def pz : Cut2 where
  i := 290
  rs := rs0
  regs := [(.rsp, .ptr 0 8)]
  words := []
  dirty := dirt
  labels := labsAt
  ro := ro0
  ret := 293

/-- XMM2's lanes as they are: the walk from `oh` zeroes XMM2 (`vpxor`, not the executor's zero
idiom) before it reads it. -/
def mm2V : List Sym := (List.range 8).map (Sym.vreg .mm2)

/-- The walk from `oh` starts from its template with XMM2 as it is. -/
def ohS : SState := { oh.S with vregs := (.mm2, mm2V) :: oh.S.vregs }

/-- The rows' regions: `p`'s row (10, base 52) at `RSI + R9 - 16` (`.LBB677_8`) or `RSI + RDI - 16`
(`.LBB677_15`), `eq`'s (11, base 53) at `RDX` plus the same. -/
def rsRow : List (Nat × Nat) := rs0 ++ [(52, 24), (53, 24)]

def alRow : List (Sym × Nat × Int) :=
  [(.bin .add .W64 (.var 46) (.var 47), 10, 16), (.bin .add .W64 (.var 45) (.var 47), 11, 16)]

/-- In the loop `.LBB677_8`: RDX, RSI the rows' pointers (45, 46), R9 the offset (47), R13 minus
the rows left (48), RDI the sum's high limb (49); RCX the value's. -/
def regs8 : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.r14, .var 30), (.r15, .var 31), (.r12, .var 32), (.r11, .var 33),
    (.rbp, .var 34), (.rcx, .var 38), (.rdx, .var 45), (.rsi, .var 46), (.r9, .var 47),
    (.r13, .var 48), (.rdi, .var 49)]

/-- The loop `.LBB677_8`'s head: XMM2 the sum's low limbs (50, 51), XMM0 the value's. -/
def h8 : Cut2 where
  i := 121
  rs := rsRow
  regs := regs8
  vregs := [(.mm0, [.var 36, .var 37]), (.mm1, tabV), (.mm2, [.var 50, .var 51])]
  words := loopW
  dirty := dirt
  labels := labsAt
  ro := ro0 ++ [10, 11]
  aliases := alRow

/-- Before its first lookup: `c2` (XMM3, 60, 61), the low words of `c0, c1` (XMM4, 64, 65), their
high words (XMM5, 62, 63) and nibbles (XMM6). -/
def l18 : Cut2 where
  i := 153
  rs := rs0
  regs := regs8
  vregs := [(.mm0, [.var 36, .var 37]), (.mm1, tabV), (.mm2, [.var 50, .var 51]),
    (.mm3, [.var 60, .var 61]), (.mm4, [.var 64, .var 65]), (.mm5, [.var 62, .var 63]),
    (.mm6, [shr60 (.var 62), shr60 (.var 63)])]
  words := loopW
  dirty := dirt
  labels := labsAt
  ro := ro0

/-- Before its second: `c0, c1` reduced but for `z` (XMM4, 66, 67), their `z` (XMM5), `c2`'s high
word's nibble (XMM6). -/
def l28 : Cut2 where
  i := 161
  rs := rs0
  regs := regs8
  vregs := [(.mm0, [.var 36, .var 37]), (.mm1, tabV), (.mm2, [.var 50, .var 51]),
    (.mm3, [.var 60, .var 61]), (.mm4, [.var 66, .var 67]), (.mm5, [zS (.var 62), zS (.var 63)]),
    (.mm6, [nibS (.var 61), nibS (.var 61)])]
  words := loopW
  dirty := dirt
  labels := labsAt
  ro := ro0

/-- In the loop `.LBB677_15`: RDI the offset (47), RCX the sum's high limb (49). -/
def regs15 : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.r14, .var 30), (.r15, .var 31), (.r12, .var 32), (.r11, .var 33),
    (.rbp, .var 34), (.rcx, .var 49), (.rdx, .var 45), (.rsi, .var 46), (.rdi, .var 47),
    (.r13, .var 48)]

/-- The loop `.LBB677_15`'s head: XMM0 the sum's low limbs (50, 51). -/
def h15 : Cut2 where
  i := 212
  rs := rsRow
  regs := regs15
  vregs := [(.mm0, [.var 50, .var 51]), (.mm1, tabV)]
  words := loopW
  dirty := dirt
  labels := labsAt
  ro := ro0 ++ [10, 11]
  aliases := alRow

/-- Before its first lookup: `c2` (XMM2), the low words (XMM3), the high words (XMM4), the nibbles
(XMM5). -/
def l115 : Cut2 where
  i := 244
  rs := rs0
  regs := regs15
  vregs := [(.mm0, [.var 50, .var 51]), (.mm1, tabV), (.mm2, [.var 60, .var 61]),
    (.mm3, [.var 64, .var 65]), (.mm4, [.var 62, .var 63]),
    (.mm5, [shr60 (.var 62), shr60 (.var 63)])]
  words := loopW
  dirty := dirt
  labels := labsAt
  ro := ro0

/-- Before its second. -/
def l215 : Cut2 where
  i := 252
  rs := rs0
  regs := regs15
  vregs := [(.mm0, [.var 50, .var 51]), (.mm1, tabV), (.mm2, [.var 60, .var 61]),
    (.mm3, [.var 66, .var 67]), (.mm4, [zS (.var 62), zS (.var 63)]),
    (.mm5, [nibS (.var 61), nibS (.var 61)])]
  words := loopW
  dirty := dirt
  labels := labsAt
  ro := ro0

/-- **The slot written back** (`.LBB677_18`): at RSI (71) plus RDX (70), the tag R9 (72), the value
XMM0, RCX (73 to 75). -/
def ex : Cut2 where
  i := 273
  rs := rs0
  regs := [(.rsp, .ptr 0 8), (.rdx, .var 70), (.rsi, .var 71), (.r9, .var 72), (.rcx, .var 75)]
  vregs := [(.mm0, [.var 73, .var 74])]
  words := pushW ++ labW
  dirty := dirt
  labels := labsAt
  ro := ro0
  aliases := [(.bin .add .W64 (.var 71) (.var 70), 9, 0)]

/-- The cuts' directives. -/
def cuts : List Nat := [12, 14, 71, 121, 153, 161, 212, 244, 252, 273, 290]

end

end ProverAsm.Whir.X64.RecDrain
