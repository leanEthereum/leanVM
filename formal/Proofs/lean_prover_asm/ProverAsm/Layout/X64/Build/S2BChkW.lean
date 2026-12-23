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
- `winsSet`, `plWinAt`: the windows' writes;
- `f907`, `f916`, `f919`, `f941`, `fL2`, `fWin`.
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

/-- Every window (region `rD + 3`) the empty slice `(8, 0)`. -/
def winsSet (S : SState) : Bool :=
  (List.range 210).all fun i => wordsIn S (rD + 3) (16 * i) (.lit 8) && wordsIn S (rD + 3) (16 * i + 8) (.lit 0)

/-- Window `i` the column's slice (ghosts 179, 181) when the column (ghost 175) is `i`, else as it was. -/
def plWinAt (S : SState) : Bool :=
  (List.range 210).all fun i =>
    wordsIn S (rD + 3) (16 * i) (.ite (.cmp .eq .W64 (.var 175) (.lit i)) (.var 179) (.load (rD + 3) (16 * i) 8)) &&
      wordsIn S (rD + 3) (16 * i + 8)
        (.ite (.cmp .eq .W64 (.var 175) (.lit i)) (.var 181) (.load (rD + 3) (16 * i + 8) 8))

/-- `c907`: `__rust_alloc` of the `210` windows, `3360` bytes aligned to `8`. -/
def f907 (lf : Leaf) : Bool :=
  callI lf ProverAsm.Runtime.rustAllocLabel 916 && regIs lf .rdi (.lit 3360) && regIs lf .rsi (.lit 8) &&
    σIs (σAt tgt907 lf) [] && pAt c907 tgt907 lf == rD + 3

/-- `c916`: the windows null, a stop; else on to `c919`. -/
def f916 (lf : Leaf) : Bool :=
  stopLf lf || (edgeTo c916 tgt916 lf 919 [] (rD + 3) && hasC lf.conds [(zeroC 173, false)])

/-- `c919`: on to `vbroadcasti128` (`c940`). -/
def f919 (lf : Leaf) : Bool := edgeTo c919 tgt919 lf 940 [] (rD + 4)

/-- `c941`: every window `(8, 0)`; with pairs on to the placement loop, else to `c1038`, through `free` with a
block. -/
def f941 (lf : Leaf) : Bool :=
  winsSet lf.S &&
    ((edgeTo c941 tgt941 lf 1004 [(176, .var 166), (177, sortEndS), (179, .var 95), (180, .var 94), (178, .lit 0)]
        (rD + 4) && hasC lf.conds [(zeroC 168, false)]) ||
      (edgeTo c941 tgt941 lf 1038 [(182, .var 95), (183, .var 94)] (rD + 4) &&
        hasC lf.conds [(plCap0, true), (zeroC 168, true)]) ||
      (callTo c941 tgt941 lf "free" 1038 [(182, .var 95), (183, .var 94)] (rD + 4) && regIs lf .rdi (.var 166) &&
        hasC lf.conds [(plCap0, false), (zeroC 168, true)]))

/-- `cL2`: the three panics, each under its test; else on to `cW`, the column's window `2^variables` slots. -/
def fL2 (lf : Leaf) : Bool :=
  (atI lf 1275 && hasC lf.conds [(plIdxC, true)]) ||
    (atI lf 1282 && hasC lf.conds [(plRoomC, true), (plIdxC, false)]) ||
    (atI lf 7526 && hasC lf.conds [(plColC, true), (plRoomC, false), (plIdxC, false)]) ||
    (edgeTo cL2 tgtL2 lf 1016 [(175, .load (rD + 4) 0 8), (181, .bin .shl .W64 (.lit 1) (.load (rD + 4) 8 8)),
        (176, .ptr (rD + 4) 0), (180, .bin .sub .W64 (.var 180) (.bin .shl .W64 (.lit 1) (.load (rD + 4) 8 8)))]
        (rD + 4) && hasC lf.conds [(plColC, false), (plRoomC, false), (plIdxC, false)])

/-- `cW`: the column's window set; on to the next pair, else past the last through `free` (or with no block) to
`c1038`. -/
def fWin (lf : Leaf) : Bool :=
  plWinAt lf.S &&
    ((edgeTo cW tgtW lf 1004 [(176, .bin .add .W64 (.lit 24) (.var 176)),
        (179, .bin .add .W64 (.var 179) (.bin .mul .W64 (.var 181) (.lit 8))), (178, .bin .add .W64 (.var 181) (.var 178))]
        (rD + 4) && hasC lf.conds [(plEndW, true)]) ||
      (edgeTo cW tgtW lf 1038 [(182, .bin .add .W64 (.var 179) (.bin .mul .W64 (.var 181) (.lit 8))), (183, .var 180)]
        (rD + 4) && hasC lf.conds [(plCap0, true), (plEndW, false)]) ||
      (callTo cW tgtW lf "free" 1038 [(182, .bin .add .W64 (.var 179) (.bin .mul .W64 (.var 181) (.lit 8))),
        (183, .var 180)] (rD + 4) && regIs lf .rdi (.var 166) && hasC lf.conds [(plCap0, false), (plEndW, false)]))

end

end ProverAsm.Layout.X64.Build
