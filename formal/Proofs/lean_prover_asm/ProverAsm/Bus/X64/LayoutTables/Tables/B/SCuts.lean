module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.MsgCuts
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.B.MsgCuts

/-!
# `tables`' phase B: the cuts of a value slot cell's body

Slot `k`'s body, from the loop's head `slotH k`: two `value_column` calls (`sV1 k`, `sV2 k`, their results literals),
then each limb: `constant(0)` in a new leaf (`malloc(544)`, ghost 144 or 145, region 50), and for a column `c`
`prod(val, c, 0)` built inline, its key (`malloc(16)`, ghost 48) `[81, c]`, its leaf (`malloc(544)`, ghost 49), the
constant's leaf freed. The first limb is at the frame's 88, the second at 112. The forms move to 872 and 1144,
`prod(fp, o_x[k / 2], k % 2)` writes the address at 1936 (`sP k`), `constant(0)` (ghost 146) is built at 136 and the
limbs moved back (`sK k`), then `memory` and `drop_glue` (`sDr k`, `sX k`).

The cuts' names: `sV1 k` and `sV2 k` after the `value_column` calls (`sV1v`, `sV2v` with their results the ghosts 140 to
143); for limb `l` (1 or 2), `sMl` and `sBl` after `malloc(544)` and the block, `sCl` the constant no region, `sKl`
and `sYl` after `malloc(16)` and the key's block, `sLl` and `sZl` after `malloc(544)` and the leaf's block, `sFl`
after `free`, `sRl` the limb a record.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutTables ProverAsm.Statement.Bus ProverAsm.Model.Layout.Verifier

set_option Elab.async false

@[expose] public section

/-- The registers RAX and RDX after `value_column` returned `v`: the discriminant and, for `Some`, the column, as
literals; for `None` RDX the ghost `jd`. -/
def optS : Option Nat → Nat → Sym × Sym
  | some n, _ => (.lit 1, .lit n)
  | none, jd => (.lit 0, .var jd)

/-- B's records in the value slot cells' loop, its first `n` cells written. -/
abbrev rBQ (n : Nat) : GRecs := { rBSt with fl := some (flSlot n) }

/-- `rBQ n` with the address at the frame's 1936 of height `0`, from `prod` to `memory`. -/
abbrev rBQz (n : Nat) : GRecs := { rBQ n with hz := [1936] }

/-- Slot `k`'s first byte: `VALUE_AT[k / 2] + 16 (k % 2)`. -/
def sFrom (k : Nat) : Nat := valueAtRs.getD (k / 2) 0 + 16 * (k % 2)

/-- Slot `k`'s value's end: `VALUE_AT[k / 2] + VALUE_BYTES`. -/
def sStop (k : Nat) : Nat := valueAtRs.getD (k / 2) 0 + valueBytesRs

/-- Slot `k`'s limb `j`'s column, as `value_column` returns it (`sCol_eq`), a literal table. -/
def sCol : Nat → Nat → Option Nat
  | 0, 0 => some 94 | 0, 1 => some 95 | 1, 0 => some 96 | 2, 0 => some 97 | 2, 1 => some 98 | 3, 0 => some 99
  | _, _ => none

theorem sCol_eq : ∀ k < 4, ∀ j < 2, sCol k j = (keccakSlotLimbsRs k).getD j none := by decide

/-- The words of slot `k`'s body: `slotWB`, `k` at the frame's 48, `k / 2` at 336, `16k` at 360. -/
def sW (k : Nat) : List Write :=
  slotWB ++ [⟨0, 48, 8, .lit k⟩, ⟨0, 336, 8, .lit (k / 2)⟩, ⟨0, 360, 8, .lit (16 * k)⟩]

/-- After the first `value_column`, its result RAX and RDX `a` and `d`; the second returns to 839. -/
def sV1g (k : Nat) (a d : Sym) : Cut2 :=
  cutB 830 [(.rax, a), (.rdx, d), (.rbx, .lit lenB), (.rbp, .lit (sStop k)), (.r13, .lit (sFrom k + 8)),
    (.r15, .lit (sFrom k))] (sW k) (ret := 839)

/-- `sV1g` with the result the ghosts 140 and 141. -/
abbrev sV1v (k : Nat) : Cut2 := sV1g k (.var 140) (.var 141)

/-- `sV1g` with the result literals. -/
abbrev sV1 (k : Nat) : Cut2 := sV1g k (optS (sCol k 0) 141).1 (optS (sCol k 0) 141).2

/-- The first limb's column as a literal. -/
def sC1 : Nat → Nat
  | 0 => 94 | 1 => 96 | 2 => 97 | _ => 99

/-- After the second `value_column`, its result `a` and `d`; `malloc(544)` returns to 843. -/
def sV2g (k : Nat) (a d : Sym) : Cut2 :=
  cutB 839 [(.rax, a), (.rdx, d), (.rbx, .lit lenB), (.r12, .lit 1), (.r14, .lit (sC1 k))] (sW k) (ret := 843)

/-- `sV2g` with the result the ghosts 142 and 143. -/
abbrev sV2v (k : Nat) : Cut2 := sV2g k (.var 142) (.var 143)

/-- The second limb's discriminant and column. -/
abbrev sT2 (k : Nat) : Sym × Sym := optS (sCol k 1) 143

/-- `sV2g` with the result literals. -/
abbrev sV2 (k : Nat) : Cut2 := sV2g k (sT2 k).1 (sT2 k).2

/-- The registers once both results are known: the first limb's column (R14), the second's discriminant (RBP) and
column (R13). -/
def sRV (k : Nat) : List (Reg64 × Sym) :=
  [(.rbx, .lit lenB), (.r12, .lit 1), (.r14, .lit (sC1 k)), (.rbp, (sT2 k).1), (.r13, (sT2 k).2)]

/-- After the first limb's `malloc(544)`, its result RAX (ghost 144); `handle_alloc_error` returns to 3695. -/
def sM1 (k : Nat) : Cut2 := cutB 843 ((.rax, .var 144) :: sRV k) (sW k) (ret := 3695)

/-- The constant's leaf (region 50). -/
def sB1 (k : Nat) : Cut2 := cutB 845 ((.rax, .ptr 50 0) :: sRV k) (sW k) [(144, 544)]

/-- The words from the second result on: the second's discriminant at the frame's 328 and column at 368. -/
def sWV (k : Nat) : List Write := sW k ++ [⟨0, 328, 8, (sT2 k).1⟩, ⟨0, 368, 8, (sT2 k).2⟩]

/-- The constant's leaf no region, its base in R15; `malloc(16)` returns to 864. -/
def sC1c (k : Nat) : Cut2 :=
  cutB 857 [(.rbx, .lit lenB), (.r12, .lit 1), (.r14, .lit (sC1 k)), (.r15, .var 144)] (sWV k) (ret := 864)

/-- After `malloc(16)` for the key, its result RAX (ghost 48); `handle_alloc_error` returns to 3736. -/
def sK1 (k : Nat) : Cut2 :=
  cutB 864 [(.rax, .var 48), (.rbx, .lit lenB), (.r13, .lit 81), (.r14, .lit (sC1 k)), (.r15, .var 144)] (sWV k)
    (ret := 3736)

/-- The registers from the key's buffer on: the columns' length, the second limb's form at 112 (RBP), `val` (R13). -/
def sRK : List (Reg64 × Sym) := [(.rbx, .lit lenB), (.rbp, .ptr 0 112), (.r13, .lit 81)]

/-- The key's buffer (region 50); `malloc(544)` returns to 876. -/
def sY1 (k : Nat) : Cut2 :=
  cutB 867 ((.rax, .ptr 50 0) :: sRK ++ [(.r14, .lit (sC1 k)), (.r15, .var 144)]) (sWV k) [(48, 16)]
    (ret := 876)

/-- The key's words: `[81, c]`. -/
def sKeyW (r c : Nat) : List Write := keyW r [.lit 81, .lit c]

/-- After `malloc(544)` for the leaf, its result RAX (ghost 49); `handle_alloc_error` returns to 3741. -/
def sL1 (k : Nat) : Cut2 :=
  cutB 876 ((.rax, .var 49) :: sRK ++ [(.r12, .ptr 50 0), (.r15, .var 144)]) (sWV k ++ sKeyW 50 (sC1 k)) [(48, 16)]
    (ret := 3741)

/-- The leaf (region 51); `free` returns to 889. -/
def sZ1 (k : Nat) : Cut2 :=
  cutB 878 ((.rax, .ptr 51 0) :: sRK ++ [(.r12, .ptr 50 0), (.r15, .var 144)]) (sWV k ++ sKeyW 50 (sC1 k))
    [(48, 16), (49, 544)] (ret := 889)

/-- The leaf's words: `leafW` with the node length. -/
def sLeafW (r key : Nat) : List Write := (leafW r key 2).take 7 ++ [⟨r, 538, 2, .lit 1⟩]

/-- After `free` of the constant's leaf. -/
def sF1 (k : Nat) : Cut2 :=
  cutB 889 (sRK ++ [(.r14, .ptr 51 0)]) (sWV k ++ sKeyW 50 (sC1 k) ++ sLeafW 51 50)
    [(48, 16), (49, 544)]

/-- The registers from the first limb a record on: `sRK`, `malloc` (R12). -/
def sRM : List (Reg64 × Sym) := sRK ++ [(.r12, .label "malloc")]

/-- The registers from the second limb's key on: R13, which the key's sort overwrites, no longer known. -/
def sRN : List (Reg64 × Sym) := [(.rbx, .lit lenB), (.rbp, .ptr 0 112), (.r12, .label "malloc")]

/-- The words from the first limb a record on: its height `0` at 96. -/
def sW1 (k : Nat) : List Write := sWV k ++ [⟨0, 96, 8, .lit 0⟩]

/-- The first limb a record at the frame's 88; `malloc(544)` returns to 902. -/
def sR1 (k : Nat) : Cut2 := cutB 899 sRM (sW1 k) (ret := 902)

/-- After the second limb's `malloc(544)`, its result RAX (ghost 145); `handle_alloc_error` returns to 3695. -/
def sM2 (k : Nat) : Cut2 := cutB 902 ((.rax, .var 145) :: sRM) (sW1 k) (ret := 3695)

/-- The constant's leaf (region 50). -/
def sB2 (k : Nat) : Cut2 := cutB 904 ((.rax, .ptr 50 0) :: sRM) (sW1 k) [(145, 544)]

/-- The constant's leaf no region, its base in R15; `malloc(16)` returns to 919. -/
def sC2c (k : Nat) : Cut2 := cutB 914 (sRM ++ [(.r15, .var 145)]) (sW1 k) (ret := 919)

/-- After `malloc(16)` for the key (ghost 48); `handle_alloc_error` returns to 3748. -/
def sK2 (k : Nat) : Cut2 := cutB 919 ((.rax, .var 48) :: sRM ++ [(.r15, .var 145)]) (sW1 k) (ret := 3748)

/-- The second limb's column as a literal. -/
def sC2 : Nat → Nat
  | 0 => 95 | _ => 98

/-- The key's buffer (region 50); `malloc(544)` returns to 931. -/
def sY2 (k : Nat) : Cut2 := cutB 921 ((.rax, .ptr 50 0) :: sRM ++ [(.r15, .var 145)]) (sW1 k) [(48, 16)]
  (ret := 931)

/-- After `malloc(544)` for the leaf (ghost 49); `handle_alloc_error` returns to 3753. -/
def sL2 (k : Nat) : Cut2 :=
  cutB 931 ((.rax, .var 49) :: sRN ++ [(.r14, .ptr 50 0), (.r15, .var 145)]) (sW1 k ++ sKeyW 50 (sC2 k)) [(48, 16)]
    (ret := 3753)

/-- The leaf (region 51); `free` returns to 944. -/
def sZ2 (k : Nat) : Cut2 :=
  cutB 933 ((.rax, .ptr 51 0) :: sRN ++ [(.r14, .ptr 50 0), (.r15, .var 145)]) (sW1 k ++ sKeyW 50 (sC2 k))
    [(48, 16), (49, 544)] (ret := 944)

/-- After `free` of the constant's leaf. -/
def sF2 (k : Nat) : Cut2 :=
  cutB 944 [(.rbx, .lit lenB), (.rbp, .ptr 0 112), (.r12, .ptr 51 0)] (sW1 k ++ sKeyW 50 (sC2 k) ++ sLeafW 51 50)
      [(48, 16), (49, 544)]

/-- The second limb a record at the frame's 112 (its height `0` at 120). -/
def sR2 (k : Nat) : Cut2 := cutB 950 sRN (sW k ++ [⟨0, 96, 8, .lit 0⟩, ⟨0, 120, 8, .lit 0⟩])

/-- The limbs at the frame's 872 and 1144; `prod` returns to 983. -/
def sP (k : Nat) : Cut2 :=
  cutB 973 sRN (sW k ++ [⟨0, 880, 8, .lit 0⟩, ⟨0, 1152, 8, .lit 0⟩]) (ret := 983)

/-- The registers from `prod` on: `sRN`, the address at 1936 (R14), `k` (R15). -/
def sRP (k : Nat) : List (Reg64 × Sym) := sRN ++ [(.r14, .ptr 0 1936), (.r15, .lit k)]

/-- After `prod`, the address at the frame's 1936; `malloc(544)` returns to 985. -/
def sPd (k : Nat) : Cut2 := cutB 983 (sRP k) (sW k ++ [⟨0, 880, 8, .lit 0⟩, ⟨0, 1152, 8, .lit 0⟩]) (ret := 985)

/-- After `malloc(544)` for `constant(0)` (ghost 146); `handle_alloc_error` returns to 3700. -/
def sM3 (k : Nat) : Cut2 :=
  cutB 985 ((.rax, .var 146) :: sRP k) (sW k ++ [⟨0, 880, 8, .lit 0⟩, ⟨0, 1152, 8, .lit 0⟩]) (ret := 3700)

/-- The constant's leaf (region 50). -/
def sB3 (k : Nat) : Cut2 :=
  cutB 987 ((.rax, .ptr 50 0) :: sRP k) (sW k ++ [⟨0, 880, 8, .lit 0⟩, ⟨0, 1152, 8, .lit 0⟩]) [(146, 544)]

/-- The values at the frame's 88, 112 and 136; `memory` returns to 1011. -/
def sK3 (k : Nat) : Cut2 :=
  cutB 1005 [(.rbx, .lit lenB), (.rdx, .lit (keccakCntRs + keccakStateCellsRs + k)), (.r14, .ptr 0 1936),
    (.r15, .lit k)] (sW k ++ [⟨0, 96, 8, .lit 0⟩, ⟨0, 120, 8, .lit 0⟩, ⟨0, 144, 8, .lit 0⟩]) (ret := 1011)

/-- After `memory`; `drop_glue` returns to 1014. -/
def sDr (k : Nat) : Cut2 := cutB 1011 [(.rbx, .lit lenB), (.r14, .ptr 0 88), (.r15, .lit k)] (sW k) (ret := 1014)

/-- After `drop_glue`; the last slot's `malloc(32)` returns to 1021. -/
def sX (k : Nat) : Cut2 := cutB 1014 [(.rbx, .lit lenB), (.r15, .lit k)] (sW k) (ret := 1021)

/-- The cuts' directives of the value slot cells' loop. -/
def cutsBS : List Nat :=
  cutsBK ++ [830, 839, 843, 845, 857, 864, 867, 876, 878, 889, 899, 902, 904, 914, 919, 921, 931, 933, 944, 950, 973,
    983, 985, 987, 1005, 1011, 1014]

/-- The cuts of an odd slot, whose second limb is `constant(0)`: no cut at 914. -/
def cutsBSo : List Nat := cutsBS.filter (· != 914)

/-- `VALUE_AT`'s words, in its label region. -/
def valueAtW : List Write := labWB.filter fun w => w.r == 11 + keccakHeadNames.length + lcpiB.length

end

end ProverAsm.Bus.X64.LayoutTables.Tables
