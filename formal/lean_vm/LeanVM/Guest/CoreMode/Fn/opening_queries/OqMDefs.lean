/-
  LeanVM.Guest.CoreMode.Fn.opening_queries.OqMDefs

  The level's marks counted at the opening functions' instances (`OqM`), what their semantic contracts' obligations
  rest on: the statement.
-/

module

public import LeanVM.Guest.CoreMode.Fam.OpenSemDefs
public import LeanVM.Guest.CoreMode.Fam.RefDefs
public import LeanVM.Guest.B1.Opening.WalkPath
public import LeanVM.Guest.B1.Opening.QueriesLoops

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.B1
open LeanVM.Guest.CoreMode (Mk posOf marked MarkUniq oqC)
open LeanVM.Protocol.Verifier (gen eOfNat)

@[expose] public section

/-- **The marks of a level opened by `D` paths**: its `n ≤ 2^11` queries' last word `g^(n - 1)`, at most `D` of them
marked `1`, no two of those at one position. -/
def MarksAt (rd : Reader) (Q nLast : E) (n D : ℕ) : Prop :=
  1 ≤ n ∧ n ≤ 2 ^ 11 ∧ nLast = gen ^ (n - 1) ∧ (marked rd Q n).card ≤ D ∧ MarkUniq rd Q n

open Classical in
/-- **The paths before a link cell**: the word at `link` is `0`, with no path before (`k = 0`), or the run of a path
of depth `pd` whose position `w0.1` a record `s < n` holds, its windows' pointer read, at or below which `k` queries
are marked. -/
def LinkBefore (rd : Reader) (pd : ℕ) (Q link : E) (n k : ℕ) : Prop :=
  ∀ v, LoadHolds rd link 0 v → (v = 0 ∧ k = 0) ∨
    ∃ (cd : ℕ) (w0 : QW) (s : ℕ), pd + cd ≤ 64 ∧ w0.1 < 2 ^ (pd + cd) ∧ RunHolds rd v pd cd w0 ∧ s < n ∧
      LoadHolds rd Q s (eOfNat w0.1) ∧ (∃ bp, LoadHolds rd Q (qWins + s) bp) ∧ k ≤ ((marked rd Q n).filter fun j ↦ posOf rd Q j ≤ w0.1).card

/-- **The level's marks at an instance of an opening function**, a row `(specialization, loop, first, shape)` of
`openingQueriesLoops`, `c` paths an iteration: at the specialization, `n_iters_g = g^N`, `N ≤ n`, at level 0 `odd_g = g^odd`
(`odd = 0` deeper), and at most `odd + c·N` marked queries (`MarksAt`); at a loop iteration `x = g^i`, `i < N`, the
same with the `odd + c·i` paths before it at or below the run its link cell names (`LinkBefore`); at `opening_first`
the marked queries at or above the position of its own slot `queries·g^s` (cell `13`). -/
def OqM (r : Ref) (J : Inst) : Prop :=
  ∀ f σ bufs kids, J.t = .node f σ bufs kids → ∀ p ∈ openingQueriesLoops,
    (f = p.1 → ∃ n N odd, N < ordG ∧ N ≤ n ∧ σ (.n oqMN) = gen ^ N ∧ odd ≤ p.2.2.2.base ∧
      (p.2.2.2.base = 1 → σ (.n oqMOdd) = gen ^ odd) ∧
      MarksAt r.img.read (σ (.n oqMQueries)) (σ (.n oqMNLast)) n (odd + oqC p.2.2.2.base * N)) ∧
    (f = p.2.1 → ∃ n N odd i, N < ordG ∧ N ≤ n ∧ σ (.n oqN) = gen ^ N ∧ i < N ∧ σ (.n oqX) = gen ^ i ∧
      odd ≤ p.2.2.2.base ∧ MarksAt r.img.read (σ (.n oqQueries)) (σ (.n oqNLast)) n (odd + oqC p.2.2.2.base * N) ∧
      LinkBefore r.img.read p.2.2.2.pd (σ (.n oqQueries)) (σ (.n oqLinks) * σ (.n oqX) ^ oqC p.2.2.2.base) n
        (odd + oqC p.2.2.2.base * i)) ∧
    (f = p.2.2.1 → p.2.2.2.base = 1 → ∃ n, 1 ≤ n ∧ n ≤ 2 ^ 11 ∧ σ (.n oqFNLast) = gen ^ (n - 1) ∧
      MarkUniq r.img.read (σ (.n oqFQueries)) n ∧
      ∀ s < n, σ (.n 13) = σ (.n oqFQueries) * gen ^ s → ∀ j < n, Mk r.img.read (σ (.n oqFQueries)) j →
        posOf r.img.read (σ (.n oqFQueries)) s ≤ posOf r.img.read (σ (.n oqFQueries)) j)

end

end LeanVM.Guest.EndExec
