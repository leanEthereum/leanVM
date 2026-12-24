module

public import ProverAsm.Layout.X64.Build.S2BChk

/-!
# `split_stack` (S2), its placements' sort: the leaves' checks

At `cSort` two pairs or more: `ipnsort` from `21` on (RDI the pairs, RSI their length), else the insertion sort's
outer head (`cO`, ghosts 190 to 192). At `c7873` on to the join.

- `c21`: the test of `21` pairs or more;
- `noW`: a leaf writes none of a range of a region;
- `fSort`, `f7873`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- At least `21` pairs. -/
def c21 : SBool := .not (.cmp .ult .W64 (.var 168) (.lit 21))

/-- The pairs' end, `rax + 24 rbp` as the sort computes it. -/
def sortEndS : Sym :=
  .bin .add .W64 (.var 166) (.bin .mul .W64 (.bin .add .W64 (.var 168) (.bin .mul .W64 (.var 168) (.lit 2))) (.lit 8))

/-- The leaf writes none of the `n` bytes at `o` of region `r`. -/
def noW (S : SState) (r o n : Nat) : Bool := (List.range n).all fun i => findWrite r (o + i) S.mem == none

/-- `cSort`: `ipnsort` of the pairs from `21` on, else the insertion sort's first pair. -/
def fSort (lf : Leaf) : Bool :=
  (callI lf ProverAsm.Contract.Sort.ipnsortLabel 7873 && regIs lf .rdi (.var 166) && regIs lf .rsi (.var 168) &&
      hasC lf.conds [(c21, true)] && σIs (σAt tgtSort lf) [] && pAt cSort tgtSort lf == rD + 2) ||
    (edgeTo cSort tgtSort lf 1430
      [(190, .bin .sub .W64 (.bin .add .W64 (.var 166) (.lit 24)) (.lit 24)), (192, sortEndS), (191, .lit 24)] (rD + 2) &&
      hasC lf.conds [(c21, false)])

/-- `c7873`: on to the join, `.LCPI325_1` new. -/
def f7873 (lf : Leaf) : Bool := edgeTo c7873 tgt7873 lf 907 [(165, .label ".LCPI325_1")] (rD + 2)

end

end ProverAsm.Layout.X64.Build
