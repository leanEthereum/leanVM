module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.W2
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.B.W2

/-!
# `tables`' phase B: the cuts of `bytecode`'s operands

From `bS`, `col(F, 0)` is built inline at the frame's 432 (its key's buffer region 50, ghost 100; its leaf region 51,
ghost 101), then `malloc(264)` the operands' buffer (region 52, ghost 102), and three loops build `col(o, 0)` for
`o_m0` to `o_m3`, `o_tail`, `o_b8`, `o_cap`, `o_out`, `o_x0`, `o_x1` straight into the buffer's slots 0 to 9 (operand
`t`'s key's buffer region `53 + 2t`, ghost `103 + 2t`; its leaf region `54 + 2t`, ghost `104 + 2t`); `col(F, 0)` is
copied into slot 10. The forms are blocks being filled, their words in the cuts, until the leaf before `bytecode`
makes them a `Vec<Form>` record at the frame's 1416.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutTables ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

/-- Operand `t`'s column: `o_m0` to `o_m3`, `o_tail`, `o_b8`, `o_cap`, `o_out` (ghosts 35 to 42), `o_x0`, `o_x1`. -/
def opV (t : Nat) : Sym := if t < 8 then .var (35 + t) else .lit (5 + t)

/-- Operand `t`'s form in the buffer's slot `t`: its key's buffer, its leaf, the slot. -/
def bOpW (t : Nat) : List Write :=
  keyW (53 + 2 * t) [opV t] ++ leafW (54 + 2 * t) (53 + 2 * t) 1 ++ formWr 52 (24 * t) (54 + 2 * t)

/-- The first `n` operands' forms. -/
def opsW (n : Nat) : List Write := (List.range n).flatMap bOpW

/-- `col(F, 0)`'s form at the frame's 432: its key's buffer, its leaf, the form. -/
def bFW : List Write := keyW 50 [.var 33] ++ leafW 51 50 1 ++ formW 432 51

/-- The operands' iterators' words: `o_x0` and `o_x1` from 0 to 2 at the frame's 464, `o_m0` to `o_m3` from 0 to 4 at
504, `o_tail` to `o_out` from 0 to 4 at 560. -/
def itW : List Write :=
  [⟨0, 464, 8, .lit 0⟩, ⟨0, 472, 8, .lit 2⟩, ⟨0, 480, 8, .lit 13⟩, ⟨0, 488, 8, .lit 14⟩,
    ⟨0, 504, 8, .lit 0⟩, ⟨0, 512, 8, .lit 4⟩] ++ colsW 520 4 35 ++
  [⟨0, 560, 8, .lit 0⟩, ⟨0, 568, 8, .lit 4⟩] ++ colsW 576 4 39

/-- The blocks being filled: `col(F, 0)`'s, the buffer, then the first `n` operands'. -/
def opBl (n : Nat) : List (Nat × Nat) :=
  [(100, 8), (101, 544), (102, 264)] ++ (List.range n).flatMap fun t => [(103 + 2 * t, 8), (104 + 2 * t, 544)]

/-- The operands' `Vec`'s header at the frame's 88 (capacity 11, the buffer, length 0), `pc` and `fp` at 352 and 344,
the buffer at 368. -/
def hdW : List Write :=
  [⟨0, 88, 8, .lit 11⟩, ⟨0, 96, 8, .ptr 52 0⟩, ⟨0, 104, 8, .lit 0⟩, ⟨0, 344, 8, .var 32⟩, ⟨0, 352, 8, .var 31⟩,
    ⟨0, 368, 8, .ptr 52 0⟩]

/-- Operand `t`'s loop: 0 for `o_m0` to `o_m3`, 1 for `o_tail` to `o_out`, 2 for `o_x0` and `o_x1`. -/
def opLoop (t : Nat) : Nat := if t < 4 then 0 else if t < 8 then 1 else 2

/-- The loop's iterator copied to the frame's 1416 (start, end, columns) and its end (or, in the first loop, its
columns' address) at 48. -/
def lW (t : Nat) : List Write :=
  match opLoop t with
  | 0 => [⟨0, 48, 8, .ptr 0 1432⟩, ⟨0, 1416, 8, .lit 0⟩, ⟨0, 1424, 8, .lit 4⟩] ++ colsW 1432 4 35
  | 1 => [⟨0, 48, 8, .lit 4⟩, ⟨0, 1416, 8, .lit 0⟩, ⟨0, 1424, 8, .lit 4⟩] ++ colsW 1432 4 39
  | _ => [⟨0, 48, 8, .lit 2⟩, ⟨0, 1416, 8, .lit 0⟩, ⟨0, 1424, 8, .lit 2⟩, ⟨0, 1432, 8, .lit 13⟩,
      ⟨0, 1440, 8, .lit 14⟩]

/-- The words at operand `t`'s loop head: the first `t` operands built. -/
def oWs (t : Nat) : List Write := bWS ++ bFW ++ itW ++ hdW ++ lW t ++ opsW t

/-- The registers at operand `t`'s loop head: the length (RBX), `malloc` (R12), `t` (R13), the buffer's slot `t`
past its root (R15); the column and the loop's index or end (RBP, R14). -/
def oR (t : Nat) : List (Reg64 × Sym) :=
  match opLoop t with
  | 0 => [(.rbx, .lit lenB), (.rbp, opV t), (.r12, .label "malloc"), (.r13, .lit t), (.r14, .lit 4),
      (.r15, .ptr 52 (16 + 24 * t))]
  | 1 => [(.rbx, .lit lenB), (.rbp, .lit (t - 4)), (.r12, .label "malloc"), (.r13, .lit t), (.r14, opV t),
      (.r15, .ptr 52 (16 + 24 * t))]
  | _ => [(.rbx, .lit lenB), (.rbp, .lit (t - 8)), (.r12, .label "malloc"), (.r13, .lit t), (.r14, opV t),
      (.r15, .ptr 52 (16 + 24 * t))]

/-- `oR t` once the key's buffer is in R12. -/
def oRK (t : Nat) : List (Reg64 × Sym) := (oR t).set 2 (.r12, .ptr (53 + 2 * t) 0)

/-- The loops' cut directives: after `malloc(8)`, the key's buffer, after `malloc(544)`, the leaf. -/
def oDir (t j : Nat) : Nat := ([[525, 527, 532, 534], [572, 574, 579, 581], [618, 620, 625, 627]].getD (opLoop t)
    []).getD j 0

/-- The null tests' error handlers' returns: the key's, the leaf's. -/
def oErr (t j : Nat) : Nat := ([[3705, 3710], [3715, 3720], [3725, 3730]].getD (opLoop t) []).getD j 0

/-- After operand `t`'s `malloc(8)`, its result RAX (ghost `103 + 2t`). -/
def oK (t : Nat) : Cut2 := cutB (oDir t 0) (oR t ++ [(.rax, .var (103 + 2 * t))]) (oWs t) (opBl t) (ret := oErr t 0)

/-- Operand `t`'s key's buffer (region `53 + 2t`); `malloc(544)` returns to `oL t`. -/
def oKB (t : Nat) : Cut2 :=
  cutB (oDir t 1) (oR t ++ [(.rax, .ptr (53 + 2 * t) 0)]) (oWs t) (opBl t ++ [(103 + 2 * t, 8)]) (ret := oDir t 2)

/-- After operand `t`'s `malloc(544)`, its key in its buffer, its result RAX (ghost `104 + 2t`). -/
def oL (t : Nat) : Cut2 :=
  cutB (oDir t 2) (oRK t ++ [(.rax, .var (104 + 2 * t))]) (oWs t ++ keyW (53 + 2 * t) [opV t])
    (opBl t ++ [(103 + 2 * t, 8)]) (ret := oErr t 1)

/-- Operand `t`'s leaf (region `54 + 2t`); the next `malloc(8)` returns to `oK (t + 1)`. -/
def oLB (t : Nat) : Cut2 :=
  cutB (oDir t 3) (oRK t ++ [(.rax, .ptr (54 + 2 * t) 0)]) (oWs t ++ keyW (53 + 2 * t) [opV t]) (opBl (t + 1))
    (ret := oDir (t + 1) 0)

/-! ## `col(F, 0)`, inline, and `malloc(264)` -/

/-- After `malloc(8)` for `col(F, 0)`'s key, its result RAX (ghost 100). -/
def bM3 : Cut2 := cutB 448 (bR1 ++ [(.rax, .var 100)]) bWS (ret := 3818)

/-- `col(F, 0)`'s key's buffer (region 50); `malloc(544)` returns to 454. -/
def bB3 : Cut2 := cutB 450 (bR1 ++ [(.rax, .ptr 50 0)]) bWS [(100, 8)] (ret := 454)

/-- After `malloc(544)`, the key `[F]` in its buffer (R15), the result RAX (ghost 101). -/
def bM4 : Cut2 := cutB 454 (bR1 ++ [(.r15, .ptr 50 0), (.rax, .var 101)]) (bWS ++ keyW 50 [.var 33]) [(100, 8)]
  (ret := 3823)

/-- `col(F, 0)`'s leaf (region 51); `malloc(264)` returns to 492. -/
def bB4 : Cut2 := cutB 456 (bR1 ++ [(.r15, .ptr 50 0), (.rax, .ptr 51 0)]) (bWS ++ keyW 50 [.var 33])
  [(100, 8), (101, 544)] (ret := 492)

/-- After `malloc(264)`, `col(F, 0)` at the frame's 432 and the operands' iterators on the frame, the result RAX
(ghost 102). -/
def bM5 : Cut2 := cutB 492 (bR1 ++ [(.rax, .var 102)]) (bWS ++ bFW ++ itW) [(100, 8), (101, 544)] (ret := 4239)

/-- The operands' buffer (region 52); operand 0's `malloc(8)` returns to `oK 0`. -/
def bB5 : Cut2 := cutB 494 (bR1 ++ [(.rax, .ptr 52 0)]) (bWS ++ bFW ++ itW) (opBl 0) (ret := 525)

/-! ## The operands' `Vec<Form>` and `bytecode` -/

/-- The operands a record at the frame's 1416 (its header written, `col(F, 0)` copied into slot 10, the blocks
dropped); `bytecode` returns to 664. -/
def bV : Cut2 := cutB 657 [(.rbx, .lit lenB)] (bWS ++ [⟨0, 344, 8, .var 32⟩, ⟨0, 352, 8, .var 31⟩]) (ret := 664)

/-- After `bytecode`: KECCAK's `Flushes` at the frame's 1176 its second row. -/
def bBC : Cut2 := cutB 664 [(.rbx, .lit lenB)] (bWS ++ [⟨0, 344, 8, .var 32⟩, ⟨0, 352, 8, .var 31⟩]) (ret := 737)

/-- The cuts' directives from `bS` on. -/
def cutsBO : List Nat := cutsB ++ [448, 450, 454, 456, 492, 494, 525, 527, 532, 534, 572, 574, 579, 581, 618, 620, 625,
  627, 657]

end

end ProverAsm.Bus.X64.LayoutTables.Tables
