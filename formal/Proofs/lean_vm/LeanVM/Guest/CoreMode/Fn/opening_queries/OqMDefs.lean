/-
  LeanVM.Guest.CoreMode.Fn.opening_queries.OqMDefs

  The level's marks at the opening functions' instances (`OqM`), what their semantic contracts' obligations rest on:
  the statement.
-/

module

public import LeanVM.Guest.CoreMode.Fam.OpenSemDefs
public import LeanVM.Guest.CoreMode.Fam.RefDefs
public import LeanVM.Guest.B1.Opening.Interface
public import LeanVM.Guest.B1.Opening.QueriesLoops

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.B1
open LeanVM.Guest.CoreMode (oqC)
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- **No two of a level's queries hold one mark**: of its `n` queries at `Q`. -/
def MarksInj (rd : Reader) (Q : E) (n : ℕ) : Prop :=
  ∀ j < n, ∀ j' < n, ∀ v, LoadHolds rd Q (qMark + j) v → LoadHolds rd Q (qMark + j') v → j = j'

/-- **A level's marks cover its queries**: each of its `n` queries at `Q` holds a path's mark `oqMark odd k`,
`k < n`. -/
def MarksCover (rd : Reader) (Q : E) (odd n : ℕ) : Prop :=
  ∀ j < n, ∃ k < n, LoadHolds rd Q (qMark + j) (oqMark odd k)

/-- **The level's marks at an instance of an opening function**, a row `(specialization, loop, first, shape)` of
`openingQueriesLoops`, `c` paths an iteration, its level of `n ≤ 2^11` queries read off `n_last = g^(n-1)`, no two of
them holding one mark (`MarksInj`): at the specialization, also `n_iters_g = g^N`, at level 0 `odd_g = g^odd` (`odd = 0`
deeper), `n = odd + c·N` and its paths' marks covering the queries (`MarksCover`). -/
def OqM (r : Ref) (J : Inst) : Prop :=
  ∀ f σ bufs kids, J.t = .node f σ bufs kids → ∀ p ∈ openingQueriesLoops,
    (f = p.1 → ∃ n N odd, 1 ≤ n ∧ n ≤ 2 ^ 11 ∧ σ (.n oqMNLast) = gen ^ (n - 1) ∧ σ (.n oqMN) = gen ^ N ∧
      odd ≤ p.2.2.2.base ∧ (p.2.2.2.base = 1 → σ (.n oqMOdd) = gen ^ odd) ∧ n = odd + oqC p.2.2.2.base * N ∧
      MarksInj r.img.read (σ (.n oqMQueries)) n ∧
      MarksCover r.img.read (σ (.n oqMQueries)) odd n) ∧
    (f = p.2.1 → ∃ n, 1 ≤ n ∧ n ≤ 2 ^ 11 ∧ σ (.n oqNLast) = gen ^ (n - 1) ∧
      MarksInj r.img.read (σ (.n oqQueries)) n) ∧
    (f = p.2.2.1 → p.2.2.2.base = 1 → ∃ n, 1 ≤ n ∧ n ≤ 2 ^ 11 ∧ σ (.n oqFNLast) = gen ^ (n - 1) ∧
      MarksInj r.img.read (σ (.n oqFQueries)) n)

end

end LeanVM.Guest.EndExec
