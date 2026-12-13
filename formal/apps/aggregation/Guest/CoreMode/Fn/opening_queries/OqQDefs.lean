/-
  Guest.CoreMode.Fn.opening_queries.OqQDefs

  What `level_queries` hands the opening functions, and each path the next (`OqQ`): the statement.
-/

module

public import Guest.CoreMode.Fam.RefDefs
public import Guest.Functions.Opening.QueriesLoops
public import Guest.Functions.Opening.WalkPath

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Functions
open Common.Parameters (gen)

@[expose] public section

/-- **A level's records and tables, for paths of depth `pd`**: `n` queries, the last one's word `g^(n - 1)`, at cap
depth `cd`; the records decode their positions (`QueryRecsOk`) and hold pointers to path windows (`QWins`), and the
split tables are at `tabs`. -/
def OqRecs (rd : Reader) (pd : ℕ) (queries nLast tabs : E) (n cd : ℕ) : Prop :=
  1 ≤ n ∧ n ≤ 2 ^ 11 ∧ 2 ≤ cd ∧ cd ≤ 8 ∧ nLast = gen ^ (n - 1) ∧ QueryRecsOk rd queries n (pd + cd) cd ∧
    QWins rd pd queries nLast ∧ SplitTabs rd tabs

/-- **The word at a link cell** is `0` (no path before) or the run of a path of depth `pd` (`RunHolds`). -/
def PrevRun (rd : Reader) (pd cd : ℕ) (link : E) : Prop :=
  ∀ v, LoadHolds rd link 0 v → v = 0 ∨ ∃ w0 : QW, w0.1 < 2 ^ (pd + cd) ∧ RunHolds rd v pd cd w0

/-- The positions a loop iteration opens: two at level 0, one deeper. -/
def oqPaths (sh : OqShape) : ℕ := if sh.base = 1 then 2 else 1

/-- **The level at an instance of an opening function**, a row `(specialization, loop, first, shape)` of
`openingQueriesLoops`: the level's records and tables at its parameters; at a loop iteration, the word at the link
cell its first path reads the run before from, `links·x^paths`; at `opening_first`, the links start with `0`. -/
def OqQ (r : Ref) (J : Inst) : Prop :=
  ∀ f σ bufs kids, J.t = .node f σ bufs kids → ∀ p ∈ openingQueriesLoops,
    (f = p.1 → ∃ n cd,
      OqRecs r.img.read p.2.2.2.pd (σ (.n oqMQueries)) (σ (.n oqMNLast)) (σ (.n oqMTabs)) n cd) ∧
    (f = p.2.1 → ∃ n cd,
      OqRecs r.img.read p.2.2.2.pd (σ (.n oqQueries)) (σ (.n oqNLast)) (σ (.n oqTabs)) n cd ∧
        PrevRun r.img.read p.2.2.2.pd cd (σ (.n oqLinks) * σ (.n oqX) ^ oqPaths p.2.2.2)) ∧
    (f = p.2.2.1 → p.2.2.2.base = 1 → ∃ n cd,
      OqRecs r.img.read p.2.2.2.pd (σ (.n oqFQueries)) (σ (.n oqFNLast)) (σ (.n oqFTabs)) n cd ∧
        LoadHolds r.img.read (σ (.n oqFLinks)) 0 0)

end

end LeanVM.Guest.EndExec
