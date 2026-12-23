module

public import ProverAsm.Layout.X64.Build.S2BChkS

/-!
# `split_stack` (S2), its placements' insertion sort: the leaves' checks

Below `21` pairs `split_stack` sorts the pairs in place (`insertion_sort_shift_left`, 1408 to 1456): at `cO` pair `i`
stays when its key is not below pair `i - 1`'s, else it is saved at `1344(%rsp)` and the inner loop (`cI`, `cI2`,
`c1418`) moves the larger pairs one place up and writes it at its place.

- `noW`: a leaf writes none of a range of a region;
- `insGeC`, `insEndO`, `insAt1`, `insLtC`, `insEndI`: the loops' tests;
- `fO`, `fI`, `fI2`, `f1418`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The leaf writes none of the `n` bytes at `o` of region `r`. -/
def noW (S : SState) (r o n : Nat) : Bool := (List.range n).all fun i => findWrite r (o + i) S.mem == none

/-- Pair `i`'s key not below pair `i - 1`'s (`cO`'s region: the two pairs). -/
def insGeC : SBool := .not (.cmp .ult .W64 (.load (rD + 2) 40 8) (.load (rD + 2) 16 8))

/-- Past pair `i`, the pairs' end. -/
def insEndO : SBool := .cmp .eq .W64 (.ptr (rD + 2) 48) (.var 192)

/-- The inner loop at `j = 1`. -/
def insAt1 : SBool := .cmp .eq .W64 (.var 193) (.lit 24)

/-- The saved pair's key below pair `j - 2`'s (`cI2`'s region: pairs `j - 2` and `j - 1`). -/
def insLtC : SBool := .cmp .ult .W64 (.var 194) (.load (rD + 2) 16 8)

/-- Past the saved pair, the pairs' end. -/
def insEndI : SBool := .cmp .eq .W64 (.bin .add .W64 (.var 196) (.lit 24)) (.var 192)

/-- The pair `(v0, v8, v16)` written at `o` of region `rD + 2`. -/
def insWrP (S : SState) (o : Nat) (v0 v8 v16 : Sym) : Bool :=
  wordsIn S (rD + 2) o v0 && wordsIn S (rD + 2) (o + 8) v8 && wordsIn S (rD + 2) (o + 16) v16

/-- `cO`: on to `cO` or the join, pair `i` in place; else to the inner loop, pair `i` saved. -/
def fO (lf : Leaf) : Bool :=
  noW lf.S (rD + 2) 0 48 &&
    ((edgeTo cO tgtO lf 1430 [(190, .bin .sub .W64 (.ptr (rD + 2) 48) (.lit 24)),
        (191, .bin .add .W64 (.lit 24) (.var 191))] (rD + 2) && hasC lf.conds [(insGeC, true), (insEndO, false)]) ||
      (edgeTo cO tgtO lf 907 [(165, .label ".LCPI325_1")] (rD + 2) && hasC lf.conds [(insGeC, true), (insEndO, true)]) ||
      (edgeTo cO tgtO lf 1439 [(195, .bin .sub .W64 (.bin .add .W64 (.var 166) (.var 191)) (.lit 24)),
        (194, .load (rD + 2) 40 8), (196, .ptr (rD + 2) 24), (193, .var 191), (198, .load (rD + 2) 24 8),
        (199, .load (rD + 2) 32 8)] (rD + 2) && hasC lf.conds [(insGeC, false)]))

/-- `cI`: pair `j - 1` moved up to `j`; on to `c1418` at `j = 1`, else to `cI2`. -/
def fI (lf : Leaf) : Bool :=
  noW lf.S (rD + 2) 0 24 &&
    insWrP lf.S 24 (.load (rD + 2) 0 8) (.load (rD + 2) 8 8) (.load (rD + 2) 16 8) &&
    ((edgeTo cI tgtI lf 1418 [] (rD + 2) && hasC lf.conds [(insAt1, true)]) ||
      (edgeTo cI tgtI lf 1447 [(197, .bin .sub .W64 (.bin .add .W64 (.var 166) (.var 193)) (.lit 48))] (rD + 2) &&
        hasC lf.conds [(insAt1, false)]))

/-- `cI2`: on to `cI` at `j - 1`; else the saved pair written at `j - 1`, on to `cO` or the join. -/
def fI2 (lf : Leaf) : Bool :=
  (noW lf.S (rD + 2) 0 48 &&
      edgeTo cI2 tgtI2 lf 1439 [(195, .bin .sub .W64 (.bin .add .W64 (.var 166)
        (.bin .add .W64 (.var 193) (.lit 18446744073709551592))) (.lit 24)),
        (193, .bin .add .W64 (.var 193) (.lit 18446744073709551592))] (rD + 2) && hasC lf.conds [(insLtC, true)]) ||
    (noW lf.S (rD + 2) 0 24 && insWrP lf.S 24 (.var 198) (.var 199) (.var 194) &&
      ((edgeTo cI2 tgtI2 lf 907 [(165, .label ".LCPI325_1")] (rD + 2) && hasC lf.conds [(insEndI, true), (insLtC, false)]) ||
        (edgeTo cI2 tgtI2 lf 1430 [(190, .bin .sub .W64 (.bin .add .W64 (.var 196) (.lit 24)) (.lit 24)),
          (191, .bin .add .W64 (.lit 24) (.var 191))] (rD + 2) && hasC lf.conds [(insEndI, false), (insLtC, false)])))

/-- `c1418`: the saved pair written at `0`, on to `cO` or the join. -/
def f1418 (lf : Leaf) : Bool :=
  noW lf.S (rD + 2) 24 24 && insWrP lf.S 0 (.var 198) (.var 199) (.var 194) &&
    ((edgeTo c1418 tgt1418 lf 907 [(165, .label ".LCPI325_1")] (rD + 2) && hasC lf.conds [(insEndI, true)]) ||
      (edgeTo c1418 tgt1418 lf 1430 [(190, .bin .sub .W64 (.bin .add .W64 (.var 196) (.lit 24)) (.lit 24)),
        (191, .bin .add .W64 (.lit 24) (.var 191))] (rD + 2) && hasC lf.conds [(insEndI, false)]))

end

end ProverAsm.Layout.X64.Build
