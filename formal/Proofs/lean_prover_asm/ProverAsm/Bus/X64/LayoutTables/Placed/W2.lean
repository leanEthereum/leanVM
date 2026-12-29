module

public import ProverAsm.Bus.X64.LayoutTables.Placed.W1
public meta import ProverAsm.Bus.X64.LayoutTables.Placed.W1

/-!
# `placed`'s walks: the terms' table and the terms' loop's head

From `cA1` (after the first `add`): the form moved to the frame's 280, then `keccak_place_limb(c, k)`'s four
`(tag, value)` pairs written to the frame's 152: a fill column alone when the limb is below or past the write
(`T0` at once), else the general case, which loads `out(window_word(8k - o))` from the switch table at `cW` (the
index bounded). The two `panic_bounds_check` leaves are the switch's bounds checks. From `cT0` (term 0, the sum
empty) and `cT1` (term `i > 0`, the sum a record at the frame's 72): a term with a column, `malloc(16)`; a term
without, the next term or, after the last, the second `add`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Placed

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.FlushesKeccakClosure8 ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables.Tables (formW leafW keyW hasWord wroteLen coveredP movedOk knownCp)

set_option Elab.async false

@[expose] public section

/-! ## The table's values -/

/-- `o = 2c`, `o + 20`, `8k` (`fromByte`), `8k + 8` (`toByte`). -/
abbrev oS : Sym := cMul 2
abbrev o20S : Sym := .bin .add .W64 oS (.lit 20)
abbrev k8S : Sym := .bin .mul .W64 (.var 2) (.lit 8)
abbrev k88S : Sym := .bin .add .W64 k8S (.lit 8)

/-- `1` when `x > y`, else `0`. -/
def gtS (x y : Sym) : Sym := .ite (.and (.not (.cmp .ult .W64 x y)) (.not (.cmp .eq .W64 x y))) (.lit 1) (.lit 0)

/-- `past = toByte - (o + 20)`, `0` below. -/
def pastS : Sym := .ite (.not (.cmp .ult .W64 k88S o20S)) (.bin .sub .W64 k88S o20S) (.lit 0)

/-- The switch's index, `8k - o + 6`. -/
def idxS : Sym := .bin .add .W64 (.lit 6) (.bin .sub .W64 k8S oS)

/-- `below = o - 8k`, `0` above. -/
def belowS : Sym := .ite (.cmp .ult .W64 oS k8S) (.lit 0) (.bin .sub .W64 oS k8S)

/-- R9 with its low byte `below > 0`. -/
def r9S : Sym := .bin .merge .W8 (.reg .r9) (gtS oS k8S)

/-- `past > 0`, a byte. -/
def pastPosS : Sym := .bin .merge .W8 (.lit 0) (gtS k88S o20S)

/-- The last term's value, `102 + (8 - past) / 2`. -/
def lastS : Sym := .bin .add .W64 (.lit 102) (.bin .shr .W64 (.bin .sub .W64 (.lit 8) pastS) (.lit 1))

/-- The ghosts of `cT0` when the limb is below the write (`fill_b`, column 16) or past it (`fill_a`, 17). -/
def σFill (col : Nat) : List (Nat × Sym) :=
  [(40, .lit col), (41, .lit 0), (42, oS), (43, .lit 0), (44, .lit 0), (45, .reg .rsi), (61, .reg .rbp)]

/-- The ghosts of `cW`: the general case, `past = 8` (no last term) or not. -/
def σW8 : List (Nat × Sym) := [(30, idxS), (31, belowS), (32, r9S), (33, pastPosS), (34, .lit 0), (35, .reg .rsi)]
def σW : List (Nat × Sym) := [(30, idxS), (31, belowS), (32, r9S), (33, pastPosS), (34, pastPosS), (35, lastS)]

/-- The ghosts of `cT0` from `cW`: `out(window_word(8k - o))` from the switch table, `below > 0` and its column. -/
def σSw : List (Nat × Sym) :=
  [(40, .un (.zext .W8) .W32 (.loadx 7 0 (.var 30) 1)), (41, .bin .merge .W8 (.lit 0) (.un .trunc .W8 (.var 32))),
    (42, .bin .add .W64 (.lit 99) (.bin .shr .W64 (.var 31) (.lit 1))), (43, .var 33), (44, .var 34), (45, .var 35),
    (61, .reg .rbp)]

sym_walk wA1 := run code jt cuts cA1.i cA1.S

theorem a1_t0b : edgeOk2 (σFill 16) cA1 cT0 8 wA1.S0 [(0, 0, 384)] = true := by decide +kernel
theorem a1_t0a : edgeOk2 (σFill 17) cA1 cT0 8 wA1.S1 [(0, 0, 384)] = true := by decide +kernel
theorem a1_w8 : edgeOk2 σW8 cA1 cW 8 wA1.S4 [(0, 0, 384)] = true := by decide +kernel
theorem a1_w : edgeOk2 σW cA1 cW 8 wA1.S5 [(0, 0, 384)] = true := by decide +kernel
theorem a1_mv0 : movedOk wA1.S0 40 280 = true := by decide +kernel
theorem a1_mv1 : movedOk wA1.S1 40 280 = true := by decide +kernel
theorem a1_mv5 : movedOk wA1.S5 40 280 = true := by decide +kernel

sym_walk wW := run code jt cuts cW.i cW.S

theorem w_t0 : edgeOk2 σSw cW cT0 8 wW.S0 [(0, 0, 384)] = true := by decide +kernel
theorem w_un : untouched wW.S0 0 280 24 = true := by decide +kernel

/-! ## The terms' loop's head -/

sym_walk wT0 := run code jt cuts cT0.i cT0.S

theorem t0_regs : wT0.S0.reg .rsp = some (.ptr 0 0) ∧ wT0.S0.reg .rdi = some (.lit 16) := by decide +kernel
theorem t0_call : callOk2 [(24, .lit 0), (57, .var 40), (60, .lit 0), (62, .lit 0)] [(.rax, 50)] []
    cT0 (cTM1 false) 8 wT0.S0 [(0, 0, 384)] [] [] = true := by
  decide +kernel
theorem t0_un : untouched wT0.S0 0 280 24 = true := by decide +kernel

/-- Term `i`'s column, as the head loads it. -/
def colS : Sym :=
  .ite (.cmp .eq .W64 (.var 24) (.lit 0)) (.load 0 160 8) (.ite (.cmp .eq .W64 (.var 24) (.lit 1)) (.load 0 176 8)
    (.ite (.cmp .eq .W64 (.var 24) (.lit 2)) (.load 0 192 8) (.load 0 208 8)))

sym_walk wT1 := run code jt cuts cT1.i cT1.S

theorem t1_cadd : edgeOk2 [] cT1 cAdd 8 wT1.S0 [] = true := by decide +kernel
theorem t1_un : untouched wT1.S0 0 280 24 = true ∧ untouched wT1.S0 0 72 24 = true := by decide +kernel
theorem t1_loop : edgeOk2 [(24, .bin .add .W64 (.var 24) (.lit 1))] cT1 cT1 8 wT1.S0 [] = true := by decide +kernel
theorem t1_regs : wT1.S1.reg .rsp = some (.ptr 0 0) ∧ wT1.S1.reg .rdi = some (.lit 16) := by decide +kernel
theorem t1_call : callOk2 [(57, colS)] [(.rax, 50)] [] cT1 (cTM1 true) 8 wT1.S1 [(0, 0, 384)] [] [] = true := by
  decide +kernel
theorem t1_un1 : untouched wT1.S1 0 280 24 = true ∧ untouched wT1.S1 0 72 24 = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Placed
