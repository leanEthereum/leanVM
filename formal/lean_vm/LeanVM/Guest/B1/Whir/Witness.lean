/-
  LeanVM.Guest.B1.Whir.Witness

  `open_stacked`'s witness: the stream words it reads, and each level's openings, one per sampled
  query, off its `opening_queries` call's frames inside its `level_queries` call.
-/

module

public import LeanVM.Guest.B1.Whir.Calls
public import LeanVM.Guest.B1.Opening.Witness

/-!
# `open_stacked`'s witness

The witness convention (`B1/Main/Frames.lean`): a function of the function's own valuation `σ`
and the frame map `V`, reading words only.

* `osWordsLen c`: the stream words candidate `c` reads at its cursor: each level's fold rounds
  (two words a round, `plain_round`), a non-final level's next root's halves, its out-of-domain
  value and its query nonce, the final level's polynomial (`yrLen`) and query nonce, and the
  closing rounds' two words each;
* `osQCallOf c lvl lv s`: the arguments (`lam, alphas, hs, queries, zeros, tabs`) and returns of
  level `lvl`'s `level_queries` dispatch from the state `s` before it (`osPreQ`); its
  `opening_queries` call is in the callee's frame (`lqOqArgsV`, `osOqArgs`);
* `osOpenedW`: a level's opened positions, the distinct sampled ones in increasing order, each
  with its row and its siblings below the cap, off the `opening_queries` call's frames (`oqsOf`),
  as many as the hinted counts say (`lqItersG`, `lqOddG`);
* `osQPos rd queries j`: sampled query `j`'s position, the bit pattern of its cell `queries·g^j`;
* `osLevelW`: a level's openings, one per sampled query in sampled order, a repeated position's
  as often as it is sampled: the opened position equal to the query's (`osOpenedAt`), with the
  cap's siblings from the memory (`toOpening`, `Opening/Witness.lean`);
* `open_stacked_osW rd m r σ V`: at the rate `r`'s configuration `osCfgR m (r - 1)`, the words at
  the cursor `σ 10`, and each level's openings.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- The memory's word at `p·g^off` (`0` where it has none). -/
def osMemRead (rd : Reader) (p : E) (off : ℕ) : E := (rd (p.limb 0 * addressOfIndex off)).getD 0

/-- The `n` words at `p`. -/
def osReadN (rd : Reader) (p : E) (n : ℕ) : List E := (List.range n).map (osMemRead rd p)

/-! ## The levels' `level_queries` calls -/

/-- The `opening_queries` call's arguments in `level_queries`' body (`lqBodyR`) at `q` queries, the
base `base`, `folds` folds and the cap depth `cd`: the cap's leaves and their flags, the eq table's
last row, `queries`, `tabs`, the hinted `g^iters` and `odd_g`, `g^(q - 1)`, `zeros`. -/
def lqOqArgsV (q base folds cd : ℕ) : List V :=
  let o := eqEnd folds
  let h := lqHead q base folds cd o
  [.n h.2.2.2.2.1, .n h.2.2.2.2.2.1, .n h.2.2.2.2.2.2.1, .n 3, .n 5, .n (lqItersG o), .n h.2.1,
    .n h.2.2.2.1, .n 4]

/-- The `opening_queries` call's arguments in level `lv`'s `level_queries` frame `Vq`, at a level
of base `base`. -/
def osOqArgs (Vq : Val) (lv : OsLv) (base : ℕ) : List E :=
  (lqOqArgsV lv.queries base lv.folds lv.capDepth).map Vq

/-- The cap pointer in level `lv`'s `level_queries` frame. -/
def lqCapV (lv : OsLv) : V := .n (lqCap (eqEnd lv.folds))

/-! ## The openings -/

/-- **Level `lvl`'s opened positions** from its `level_queries` call's frame `Vq` on the words
`args`: the distinct sampled positions in increasing order, each with its row and its siblings
below the cap, read off its `opening_queries` call's frame, its first position's and its loop's
(`oqsOf`): the iterations the hinted `g^iters` names, after one position alone where
`odd_g = g` (level 0; `1` deeper), at most `lv.queries` positions in all. -/
def osOpenedW (rd : Reader) (V : FrameMap) (lvl : ℕ) (lv : OsLv) (Vq : Val) : List QW :=
  let n := osOqName lvl lv
  let base := lvBase lvl
  let A := osOqArgs Vq lv base
  let odd := min (gLog7 (A.getD 6 0)) base
  oqsOf (oqShapeOf n).oq odd level0RowFns level0RowsFns (oqFirstOf n) (oqLoopOf n)
    (min (gLog7 (A.getD 5 0)) ((lv.queries - odd) / (1 + base))) rd (V n A []) V

/-- Sampled query `j`'s position, from the queries' cells at `queries`: the bit pattern of its
cell's low limb. -/
def osQPos (rd : Reader) (queries : E) (j : ℕ) : ℕ := kToNat ((memRead rd queries j).limb 0)

/-- The opened position `p` among `ws` (the position with no row and no sibling where `ws` has it
not). -/
def osOpenedAt (ws : List QW) (p : ℕ) : QW := (ws.find? fun w ↦ decide (w.1 = p)).getD (p, [], [])

/-- **Level `lvl`'s openings** from its `level_queries` call on the words `args`, `rets`: one per
sampled query, in sampled order, the opened position equal to the query's (`osOpenedW`,
`osQPos` off the queries' cells at `args[3]`), with the cap's siblings from the memory. -/
def osLevelW (rd : Reader) (V : FrameMap) (c : OsCfg) (lvl : ℕ) (lv : OsLv) (args rets : List E) :
    List Opening :=
  let Vq := V (osQueriesName c lvl lv) args rets
  let ws := osOpenedW rd V lvl lv Vq
  (List.range lv.queries).map fun j ↦
    toOpening rd (Vq (lqCapV lv)) lv.capDepth lv.depth (osOpenedAt ws (osQPos rd (args.getD 3 0) j))

/-- **The witness's openings** of the levels from `lvl`: each level's at its `level_queries`
call. -/
def osLevelsW (rd : Reader) (V : FrameMap) (σ : Val) (c : OsCfg) :
    ℕ → List OsLv → OsSt → List (List Opening)
  | _, [], _ => []
  | lvl, lv :: rest, s =>
    osLevelW rd V c lvl lv ((osQCallOf c lvl lv (osPreQ c lvl lv s)).1.map σ)
        ((osQCallOf c lvl lv (osPreQ c lvl lv s)).2.map σ) ::
      osLevelsW rd V σ c (lvl + 1) rest (osLevel c lvl lv s).2

/-- **`open_stacked`'s witness** at the size `m` and the rate `r`, from its valuation `σ` and
the frames `V`: the stream words at the cursor `σ 10`, and each level's openings (`osLevelW`). -/
def open_stacked_osW (rd : Reader) (m r : ℕ) (σ : Val) (V : FrameMap) :
    List E × List (List Opening) :=
  let c := osCfgR m (r - 1)
  (osReadN rd (σ (.n osCur)) (osWordsLen c), osLevelsW rd V σ c 0 c.levels (osHead c).2)

end
end LeanVM.Guest.B1.Whir
