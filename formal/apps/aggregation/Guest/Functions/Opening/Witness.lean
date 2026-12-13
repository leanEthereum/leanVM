/-
  Guest.Functions.Opening.Witness

  `opening_queries`' witness read off its frames: each opened position, its row and its siblings
  below the cap, as functions of the valuations (the witness convention, `Functions/Main/Frames.lean`).
-/

module

public import Guest.Functions.Opening.QueriesRow
public import Guest.Functions.Opening.Level0
public import Guest.Functions.Opening.Nodes
public import Guest.Functions.Main.FramesP
public import Guest.Data.NameStrings
public import Guest.Functions.Opening.QueriesLoops

/-!
# `opening_queries`' witness, named

The witness convention: a witness is a function of the function's own valuation and the frame map
`V`, reading words only (no hash, no verifier function, no choice).

**An opened position's witness** (`QW`, `Interface.lean`): its position, its row and its siblings
below the cap.

* `recPos rd query`: the position a record holds, the bit pattern of its first cell;
* `oqSibsOf pd A σ`: the siblings below the cap, read off the hinted cells of the walk whose
  run's address is at `A` in a frame;
* `oqQueryW s rd σ`: a deeper iteration's position, its record at cell `16`, its row hinted from
  `oqB0`, its siblings off its walk's cells; `oqQuery1W`: a level-0 position, its row `l0Row` off
  the frame of its row's call (`level0_row`, `level0_rows`, the arm `gLog7 zeros`);
* `oqIterOf s rows rd V σ`: a loop iteration's positions (two at level 0, one deeper), from its
  frame;
* `oqFirstW s row rd V σ`: `opening_first`'s position, from its frame;
* `oqsOf s odd row rows first loop N rd σ V`: the function's opened positions in opening order,
  from its frame `σ`: the odd first position's off `first`'s frame, then the frames
  `V loop (g^j :: oqLoopArgs s σ) []` of its `N` iterations;
* `toOpening rd cap cd depth w`: a position's opening, the cap's siblings read off the cap's
  cells.

Under a call relation `C ≤ Rel` that unfolds at `V` (`UnfoldsVP`), a valuation `σ` holding the body
of a deployed specialization, its records naming positions (`QueryRecsOk`) and its split tables in
memory, gives `MeaningOpeningQueries` at `oqsOf … σ V`, for the iterations and the odd count its
hinted arguments name.
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Common Common.KeccakHash Common.Parameters

@[expose] public section

/-! ## An opened position's witness -/

/-- A deeper iteration's position, from its frame `σ`: the position its record (cell `16`) holds,
its row hinted from `oqB0`, its siblings off its walk's hinted cells. -/
def oqQueryW (s : Oq) (rd : Reader) (σ : Val) : QW :=
  (recPos rd (σ (.n 16)), oqRow s oqB0 σ, oqSibsOf s.pd (oqA0 s) σ)

/-- A level-0 position: the position its record `query` holds, its row `row` (its callee's), its
siblings off the cells of its walk, the run's address at `A`, in its frame `σ`. -/
def oqQuery1W (s : Oq) (rd : Reader) (query : E) (row : List K) (A : ℕ) (σ : Val) : QW :=
  (recPos rd query, row, oqSibsOf s.pd A σ)

/-- The frame of a level-0 iteration's rows: the call of `rows`' arm `log zeros` on the challenges
and the pair's records. -/
def oqRowsFrame (rows : List FnId) (V : FrameMap) (σ : Val) : Val :=
  V (rows.getD (gLog7 (σ (.n oqZeros))) 1) [σ (.n oqCoefs), σ (.n 17), σ (.n 24)]
    [σ (.n 26), σ (.n 27), σ (.n 28), σ (.n 29)]

/-- A loop iteration's positions, from its frame: two at level 0 (`base = 1`), their rows in their
call's frame, one deeper. -/
def oqIterOf (s : Oq) (rows : List FnId) (rd : Reader) (V : FrameMap) (σ : Val) : List QW :=
  if s.base = 1 then
    [oqQuery1W s rd (σ (.n 17)) (l0Row (gLog7 (σ (.n oqZeros))) 3 (oqRowsFrame rows V σ)) oqAa σ,
      oqQuery1W s rd (σ (.n 24))
        (l0Row (gLog7 (σ (.n oqZeros))) (l0B1 (gLog7 (σ (.n oqZeros)))) (oqRowsFrame rows V σ))
        (oqAb s) σ]
  else [oqQueryW s rd σ]

/-- `opening_first`'s position, from its frame `σ`: its row in the frame of the call of `row`'s
arm `log zeros` on the challenges and its record. -/
def oqFirstW (s : Oq) (row : List FnId) (rd : Reader) (V : FrameMap) (σ : Val) : QW :=
  oqQuery1W s rd (σ (.n 13))
    (l0Row (gLog7 (σ (.n oqFZeros))) 2
      (V (row.getD (gLog7 (σ (.n oqFZeros))) 1) [σ (.n oqFCoefs), σ (.n 13)]
        [σ (.n 15), σ (.n 16)])) oqAf σ

/-- `opening_first`'s arguments in the function's frame (`oqMainA`'s call). -/
def oqFirstArgs (σ : Val) : List E :=
  [σ (.n oqMCap), σ (.n oqMFlags), σ (.n oqMCoefs), σ (.n oqMQueries), σ (.n 14), σ (.n oqMTabs),
    σ (.n oqMNLast), σ (.n oqMZeros)]

/-- The loop's arguments after its counter (`oqMainT`'s call). -/
def oqLoopArgs (s : Oq) (σ : Val) : List E :=
  [σ (.n oqMN), σ (.n (oqMLoopLinks s)), σ (.n oqMQueries), σ (.n oqMNLast), σ (.n oqMZeros),
    σ (.n oqMCoefs), σ (.n oqMTabs), σ (.n oqMCap), σ (.n oqMFlags)]

/-- **The opened positions of `opening_queries`**, in opening order, from its frame `σ`: the odd
first position's off `first`'s frame (level 0, `odd = 1`), then its `N` iterations', the level-0
rows in the frames of the calls of `row` and `rows`. -/
def oqsOf (s : Oq) (odd : ℕ) (row rows : List FnId) (first loop : FnId) (N : ℕ) (rd : Reader)
    (σ : Val) (V : FrameMap) : List QW :=
  (if odd = 1 then [oqFirstW s row rd V (V first (oqFirstArgs σ) [])] else []) ++
    (List.range N).flatMap fun j ↦
      oqIterOf s rows rd V (V loop (gen ^ j :: oqLoopArgs s σ) [])

/-- **`opening_queries` is sound with its opened positions named**, in the program `P`, at the
specialization `name` (loop helper `loop`, first position's function `first`, shape `sh`, the
level-0 rows' functions `row` and `rows`) at a cap depth `2 ≤ cd ≤ 8` and a level of `n ≥ 1`
queries: on the memory `rd` of a memory image of at most `2^32` words, under a call relation
`C ≤ Rel` unfolding at `V`, a valuation `σ` holding its body on `args` returning `rets`, with
`n_last = g^(n - 1)`, the records naming positions of depth `pd + cd` and the split tables at
`tabs`, its meaning holds for some iterations `N` and odd count `odd`, with the positions
`oqsOf sh.oq odd row rows first loop N rd σ V`. -/
def opening_queries_sound_SpecP (P : Program) (row rows : List FnId) (name loop first : FnId)
    (sh : OqShape) : Prop :=
  ∀ (cd n : ℕ), 2 ≤ cd → cd ≤ 8 → 1 ≤ n → n < 2 ^ 32 → ∀ {κ : ℕ}, κ ≤ 32 →
    ∀ (L : MemoryImage κ) (rd : Reader), rd = L.read → ∀ (C : CallRel) (V : FrameMap), UnfoldsVP P rd C V → CallRel.Le C (P.Rel rd) →
    ∀ (fm : Fn) (σ : Val) (args rets : List E), P.find? name = some fm →
      fm.params.map σ = args → Stmt.HoldsList C rd σ fm.body False (fun rs ↦ rs = rets) →
      args.getD 7 0 = gen ^ (n - 1) → QueryRecsOk rd (args.getD 3 0) n (sh.pd + cd) cd →
      SplitTabs rd (args.getD 4 0) →
      ∃ N odd, MeaningOpeningQueries sh cd n N odd rd
        (oqsOf sh.oq odd row rows first loop N rd σ V) args rets

/-- Every deployed specialization of `opening_queries` is sound with its opened positions
named. -/
def opening_queries_all_sound_SpecP (P : Program) : Prop :=
  ∀ p ∈ openingQueriesLoops,
    opening_queries_sound_SpecP P level0RowFns level0RowsFns p.1 p.2.1 p.2.2.1 p.2.2.2

end
end LeanVM.Guest.Functions

namespace LeanVM.Guest.Functions.Whir

open Common LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.Functions
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Common.Transcript

@[expose] public section

/-! ## The openings -/

/-- The sibling of the cap's node `2^(D - j) + p / 2^j` (the ancestor `j` levels up of the cap's
leaf `p`). -/
def capSib (D p j : ℕ) : ℕ :=
  if p / 2 ^ j % 2 = 0 then 2 ^ (D - j) + p / 2 ^ j + 1 else 2 ^ (D - j) + p / 2 ^ j - 1

/-- **The cap's siblings** of its leaf `p` (of `2^D`), from the cap's cells at `cap` (node `v`'s
cells `2v`, `2v + 1`). -/
def capSibsOf (rd : Reader) (cap : E) (D p : ℕ) : List Digest256 :=
  (List.range D).map fun j ↦
    digestOfCells (memRead rd cap (2 * capSib D p j)) (memRead rd cap (2 * capSib D p j + 1))

/-- An opened position's opening: its position, its row, its siblings below the cap, then the
cap's. -/
def toOpening (rd : Reader) (cap : E) (cd depth : ℕ) (w : QW) : Opening :=
  ⟨w.1, w.2.1, w.2.2 ++ capSibsOf rd cap cd (w.1 / 2 ^ (depth - cd))⟩

end
end LeanVM.Guest.Functions.Whir
