/-
  LeanVM.Guest.CoreMode.Fn.lean_pcs_queries.PqQDefs

  A leanPCS level at the instances of `lean_pcs_queries`, of its loop and of `lean_pcs_path` (`PqQ`), what
  their semantic contracts' obligations and their own families rest on: the statement.
-/

module

public import LeanVM.Guest.CoreMode.Fam.PRef
public import LeanVM.Guest.CoreMode.Fn.opening_queries.OqMDefs
public import LeanVM.Guest.B1.LeanPcs.PathTies
public import LeanVM.Guest.B1.LeanPcs.PathT
public import LeanVM.Guest.B1.LeanPcs.QueriesT

/-!
# A leanPCS level at its paths' instances

* `PqRecs`: a level's records and tables, as `lean_pcs_queries` is handed them.
* `PqPre`: `PqRecs` at an instance of `lean_pcs_queries`, owed by its callers (`lean_pcs_tree`, from the
  level's positions and `main`'s tables).
* `PqQ`: at an instance of `lean_pcs_queries`, the level with its marks distinct and covering its
  queries; at a loop iteration, the level, its marks distinct, and the records of the paths walked
  so far (`WalkRecs`, the invariant of the function's soundness proof); at an instance of
  `lean_pcs_path`, what it starts from (`PathPre`).
* `PqQAll`: `PqQ` at every honest instance, the statement the functions' own soundness rests on.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Core.Memory
    LeanVM.Guest.B1
open LeanVM.Guest.B1.LeanPcs
open LeanVM.Protocol.Verifier (gen)
open LeanPcs (Walked)

@[expose] public section

/-- **A level's records and tables**, of `n` queries on paths of `w` windows below a cap of depth
`cd`: fewer than `512` queries, as every level of a leanPCS opening proof has; the records decode
their positions (`QueryRecsOk`), and the split tables are at `tabs`. -/
def PqRecs (rd : Reader) (w : ℕ) (queries tabs : E) (n cd : ℕ) : Prop :=
  n < 512 ∧ 2 ≤ cd ∧ cd ≤ 8 ∧ QueryRecsOk rd queries n (qw * w + cd) cd ∧ SplitTabs rd tabs

/-- **The level at an instance of `lean_pcs_queries`**, at the base `base` and `w` windows: `n_g = g^n`,
`1 ≤ n`, and the level's records and tables at its parameters. -/
def PqPre (r : PRef) (J : Inst) : Prop :=
  ∀ f σ bufs kids, J.t = .node f σ bufs kids → ∀ base ≤ 1, ∀ w, 1 ≤ w → w ≤ 4 → f = pqName base w →
    ∃ n cd, 1 ≤ n ∧ σ pqmN = gen ^ n ∧ PqRecs r.img.read w (σ pqmQueries) (σ pqmTabs) n cd

/-- **The level at an instance of `lean_pcs_queries`, of its loop or of `lean_pcs_path`**, at `w` windows.

* `lean_pcs_queries`: the level, of at least one query, no two of its queries holding one mark
  (`MarksInj`), each holding a path's mark (`MarksCover`).
* A loop iteration, the `j`-th of `n`: the level, the last query's word, its marks distinct, the
  record before the first with the windows pointer `0`, and the records of the `j` paths walked so
  far (`WalkRecs`), each in the tree.
* `lean_pcs_path` at the tie `c`: what it starts from (`PathPre`). -/
def PqQ (r : PRef) (J : Inst) : Prop :=
  ∀ f σ bufs kids, J.t = .node f σ bufs kids → ∀ w, 1 ≤ w → w ≤ 4 →
    (∀ base ≤ 1, f = pqName base w → ∃ n cd, 1 ≤ n ∧ σ pqmN = gen ^ n ∧
      PqRecs r.img.read w (σ pqmQueries) (σ pqmTabs) n cd ∧ MarksInj r.img.read (σ pqmQueries) n ∧
      MarksCover r.img.read (σ pqmQueries) 0 n) ∧
    (∀ base ≤ 1, f = pqLoopName base w → ∃ (n cd j : ℕ) (ws : List Walked) (folds : List E),
      σ pqBound = gen ^ n ∧ σ pqNLast = gen ^ (n - 1) ∧
      PqRecs r.img.read w (σ pqQueries) (σ pqTabs) n cd ∧ MarksInj r.img.read (σ pqQueries) n ∧
      σ pqXi = gen ^ j ∧ j < n ∧ LoadHolds r.img.read (σ pqLinks) recWins 0 ∧ ws.length = j ∧
      WalkRecs r.img.read w cd (σ pqLinks) ws folds ∧ ∀ p ∈ ws, p.leafIndex < 2 ^ (qw * w + cd)) ∧
    (∀ c < 3 + 6 * w, f = leanPcsPathName c w → ∃ (cd j : ℕ) (ws : List Walked) (folds : List E) (q : ℕ)
        (row : List K) (wins fold : E), 2 ≤ cd ∧ cd ≤ 8 ∧
      PathPre w cd r.img.read (σ ppLeaf) (σ ppRec) (σ ppPrev) (σ ppLinks) (σ ppXi) (σ ppTabs)
          j ws folds q row
        wins fold)

/-- **The level at every honest instance** (`PqQ`), of every reference run. -/
def PqQAll : Prop :=
  ∀ {r : PRef}, r.Ok → ∀ J ∈ honestInsts coreProgram r.fs r.H r.hdr r.T, PqQ r J

end

end LeanVM.Guest.EndExec
