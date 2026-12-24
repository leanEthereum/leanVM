module

public import ProverAsm.Layout.X64.Build.S2BChkS

/-!
# `split_stack` (S2), its windows and placement loop: the leaves' checks

From the join `c907` `split_stack` allocates the `210` windows (`__rust_alloc`, `c907` to `c916`), stops on a null
result (`handle_alloc_error`), and sets each window to the empty slice `(8, 0)` (`c919` to `c941`, the vectorized
loops). The placement loop (`cL2`, `cW`) takes the sorted pairs in turn: `assert_eq!(p.index, placed)` (1275),
`split_at_mut` of `q`'s rest (1282) and the bounds check of the column (7526), each a panic, else the window of the
column the rest's first `2^variables` slots. Past the last pair it frees the pairs (`free`) and goes to `c1038`.

- `plIdxC`, `plRoomC`, `plColC`, `plEndW`, `plCap0`: the loop's tests;
- `winsIn`: the windows' writes;
- `sigL2W`: the edge from `cL2` to `cW`;
- `f907`, `f916`, `f919`, `f941`, `fWinV`, `fL2`, `fWin`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The pair's index (word `16` of region `rD + 4`) is not the count placed (ghost 178). -/
def plIdxC : SBool := .not (.cmp .eq .W64 (.load (rD + 4) 16 8) (.var 178))

/-- `q`'s rest (ghost 180) shorter than the pair's `2^variables` slots. -/
def plRoomC : SBool := .cmp .ult .W64 (.var 180) (.bin .shl .W64 (.lit 1) (.load (rD + 4) 8 8))

/-- The pair's column (word `0` of region `rD + 4`) not below `210`. -/
def plColC : SBool := .not (.cmp .ult .W64 (.load (rD + 4) 0 8) (.lit 210))

/-- The next pair not the pairs' end. -/
def plEndW : SBool := .not (.cmp .eq .W64 (.bin .add .W64 (.lit 24) (.var 176)) (.var 177))

/-- No pairs' block (capacity `0`). -/
def plCap0 : SBool := .cmp .eq .W64 (.var 167) (.lit 0)

/-- Windows `lo` to `hi - 1` (region `rD + 3`) the empty slice `(8, 0)`. -/
def winsIn (S : SState) (lo hi : Nat) : Bool :=
  (List.range (hi - lo)).all fun j =>
    wordsIn S (rD + 3) (16 * (lo + j)) (.lit 8) && wordsIn S (rD + 3) (16 * (lo + j) + 8) (.lit 0)

/-- `c907`: `__rust_alloc` of the `210` windows, `3360` bytes aligned to `8`. -/
def f907 (lf : Leaf) : Bool :=
  callI lf ProverAsm.Runtime.rustAllocLabel 916 && regIs lf .rdi (.lit 3360) && regIs lf .rsi (.lit 8) &&
    σIs (σAt tgt907 lf) [] && pAt c907 tgt907 lf == rD + 3

/-- `c916`: the windows null, a stop; else on to `c919`. -/
def f916 (lf : Leaf) : Bool :=
  stopLf lf || (edgeTo c916 tgt916 lf 919 [] (rD + 3) && hasC lf.conds [(zeroC 173, false)])

/-- `c919`: on to `vbroadcasti128` (`c940`). -/
def f919 (lf : Leaf) : Bool := edgeTo c919 tgt919 lf 940 [] (rD + 4)

/-- `c941`: on to the windows' loop (`cWinV 0`). -/
def f941 (lf : Leaf) : Bool := edgeTo c941 tgt941 lf 942 [] (rD + 4)

/-- `cWinV k`: windows `16 k` to `16 k + 15` `(8, 0)`, the others not written; on to `cWinV (k + 1)`. At the last turn
(`k = 12`) windows `192` to `209` `(8, 0)`: with pairs on to the placement loop, else to `c1038`, through `free`
with a block. -/
def fWinV (k : Nat) (lf : Leaf) : Bool :=
  if k < 12 then
    winsIn lf.S (16 * k) (16 * k + 16) && noW lf.S (rD + 3) 0 (256 * k) &&
      noW lf.S (rD + 3) (256 * k + 256) (3360 - (256 * k + 256)) && edgeTo (cWinV k) (tgtWinV k) lf 942 [] (rD + 4)
  else
    winsIn lf.S 192 210 && noW lf.S (rD + 3) 0 3072 &&
      ((edgeTo (cWinV k) (tgtWinV k) lf 1004 [(176, .var 166), (177, sortEndS), (179, .var 95), (180, .var 94), (178, .lit 0)]
          (rD + 4) && hasC lf.conds [(zeroC 168, false)]) ||
        (edgeTo (cWinV k) (tgtWinV k) lf 1038 [(182, .var 95), (183, .var 94)] (rD + 4) &&
          hasC lf.conds [(plCap0, true), (zeroC 168, true)]) ||
        (callTo (cWinV k) (tgtWinV k) lf "free" 1038 [(182, .var 95), (183, .var 94)] (rD + 4) && regIs lf .rdi (.var 166) &&
          hasC lf.conds [(plCap0, false), (zeroC 168, true)]))

/-- The ghosts of the edge from `cL2` to `cW`: the windows (173), the column's window (184), the column (175), the
window's length `2^variables` (181), the pair (176), `q`'s rest less the window (180). -/
def sigL2W : List (Nat × Sym) :=
  [(173, .ptr (rD + 3) 0), (184, .bin .add .W64 (.ptr (rD + 3) 0) (.bin .shl .W64 (.load (rD + 4) 0 8) (.lit 4))),
    (175, .load (rD + 4) 0 8), (181, .bin .shl .W64 (.lit 1) (.load (rD + 4) 8 8)), (176, .ptr (rD + 4) 0),
    (180, .bin .sub .W64 (.var 180) (.bin .shl .W64 (.lit 1) (.load (rD + 4) 8 8)))]

/-- `fL2`'s exits. -/
def fL2e (lf : Leaf) : Bool :=
  (atI lf 1275 && hasC lf.conds [(plIdxC, true)]) ||
    (atI lf 1282 && hasC lf.conds [(plRoomC, true), (plIdxC, false)]) ||
    (atI lf 7526 && hasC lf.conds [(plColC, true), (plRoomC, false), (plIdxC, false)]) ||
    (edgeTo cL2 tgtL2 lf 1016 sigL2W (rD + 3) && hasC lf.conds [(plColC, false), (plRoomC, false), (plIdxC, false)])

/-- `cL2`: no write in the windows or the pair; the three panics, each under its test; else on to `cW`, the column's
window `2^variables` slots. -/
def fL2 (lf : Leaf) : Bool :=
  noW lf.S (rD + 3) 0 3360 && noW lf.S (rD + 4) 0 24 && fL2e lf

/-- `cW`: the column's window set; on to the next pair, else past the last through `free` (or with no block) to
`c1038`. -/
def fWin (lf : Leaf) : Bool :=
  wordsIn lf.S (rD + 3) 0 (.var 179) && wordsIn lf.S (rD + 3) 8 (.var 181) &&
    ((edgeTo cW tgtW lf 1004 [(176, .bin .add .W64 (.lit 24) (.var 176)),
        (179, .bin .add .W64 (.var 179) (.bin .mul .W64 (.var 181) (.lit 8))), (178, .bin .add .W64 (.var 181) (.var 178))]
        (rD + 3) && hasC lf.conds [(plEndW, true)]) ||
      (edgeTo cW tgtW lf 1038 [(182, .bin .add .W64 (.var 179) (.bin .mul .W64 (.var 181) (.lit 8))), (183, .var 180)]
        (rD + 3) && hasC lf.conds [(plCap0, true), (plEndW, false)]) ||
      (callTo cW tgtW lf "free" 1038 [(182, .bin .add .W64 (.var 179) (.bin .mul .W64 (.var 181) (.lit 8))),
        (183, .var 180)] (rD + 3) && regIs lf .rdi (.var 166) && hasC lf.conds [(plCap0, false), (plEndW, false)]))

end

end ProverAsm.Layout.X64.Build
