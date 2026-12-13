/-
  LeanVM.Guest.B1.Place.ArmSpec

  What the placed lift of an arm of `open_stacked` states: the callees' tree predicates and the
  helpers' statements it takes.
-/

module

public import LeanVM.Guest.B1.Place.ArmDataDefs
public import LeanVM.Guest.B1.Place.OsProtoSpec
public import LeanVM.Guest.B1.Place.ArmXT
public import LeanVM.Guest.B1.Place.LpAtE
public import LeanVM.Guest.B1.Place.LqAtOP
public import LeanVM.Guest.B1.Place.Lr
public import LeanVM.Guest.B1.Place.OsPlaceR
public import LeanVM.Guest.B1.Place.OsSpec
public import LeanVM.Guest.B1.Place.OsProtoSpec
public import LeanVM.Guest.B1.Bits.Log2Placed
public import LeanVM.Guest.B1.Whir.SlowSpec
public import LeanVM.Guest.Hints

/-!
# An arm's placed statement, its parts

* `LsAtO`: `level_residual_slow`'s placed statement at an optional words bound;
  `level_residual_slow_completeAt_Spec`: at every specialization.
* `SplitAt`: the split tables at `tabs`, held where the caller's words are.
* `osTieA`, `osLvPops`: level `l`'s `level_queries` entries at the honest witness.
* `bdT`, `lvTB`, `lvTs`: callees' tree predicates within every bound, level by level.
* `armRest`, `armTsR`: the frames after the levels, and the arm's callees' tree predicates: within each
  bound every callee's tree satisfying `armXT` and of at most its name's bound of words, level `l`'s
  `level_queries` popping its honest entries (`osLvPops`).
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.Whir
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- **`level_residual_slow` at `(name, pre, yr, vo)` and `Q` queries, placed at an optional words bound**: its loads
among the caller's words, on every memory holding the positions `p` and the challenges `cs`, at a flag `z ∈ {0, 1}`,
complete, returning `slowVal`. -/
def LsAtO (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) (name : FnId) (Q pre yr vo : ℕ)
    (Bd : Option ℕ) : Prop :=
  ∀ (Lin : Layout) (P F T lam z : E) (p cs : ℕ → E), (z = 0 ∨ z = 1) →
    RegPtrs [(0, Q), (1, pre), (2, yr)] [P, F, T, lam, z, gen ^ (Q / resBatch), gen ^ (Q % resBatch)]
      (RegionL Lin) →
    (∀ rd, LowDef κ rd → MemL rd Lin →
      (∀ k < Q, LoadHolds rd P k (p k)) ∧ (∀ t < pre, LoadHolds rd F t (cs t)) ∧
        ∀ j < yr, LoadHolds rd T j (cs (pre + j))) →
    CompleteAtO fs cert κ name Lin [P, F, T, lam, z, gen ^ (Q / resBatch), gen ^ (Q % resBatch)]
      (Returns [slowVal Q (pre + yr) vo p cs lam z]) Bd

/-- **`level_residual_slow` is complete placed at every specialization**: for frame runs fitting their frames, their
cells consecutive, on memories defined below `2^κ`, at every entry of `lrsTable` and query count
`resBatch ≤ Q ≤ 2^20`, at no bound and, frames below `2^32`, within every bound of its trees on the arguments of that
count. -/
def level_residual_slow_completeAt_Spec : Prop :=
  ∀ (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ), Lift.RunsFit fs cert → RunsConsec cert →
    11 ≤ κ → ∀ e ∈ lrsTable, ∀ Q, resBatch ≤ Q → Q ≤ 2 ^ 20 → ∀ Bd : Option ℕ,
      (∀ B ∈ Bd, (∀ f, fs f < 2 ^ 32) ∧
        TotalLeOn coreProgram fs e.1 (fun a ↦ a.getD 5 0 = ofK (addressOfIndex (Q / resBatch)) ∧
          a.getD 6 0 = ofK (addressOfIndex (Q % resBatch))) (fun _ ↦ B)) →
      LsAtO fs cert κ e.1 Q e.2.1 e.2.2.1 e.2.2.2.1 Bd

/-- A predicate within every bound of `Bd`, the tree's words within the bound of its name. -/
def bdT (fs : FnId → ℕ) (Bd : Option (FnId → ℕ)) (T : Reader → Tree → Prop) (rd : Reader) (t : Tree) : Prop :=
  ∀ Bk ∈ Bd, T rd t ∧ t.total fs ≤ Bk t.name

/-- Level `l`'s predicate within every bound of `Bd`, the tree's words within the bound of its name. -/
def lvTB (fs : FnId → ℕ) (Bd : Option (FnId → ℕ)) (TB : ℕ → Reader → Tree → Prop) (l : ℕ) (rd : Reader)
    (t : Tree) : Prop :=
  ∀ Bk ∈ Bd, TB l rd t ∧ t.total fs ≤ Bk t.name

/-- The levels' callees' predicates from level `l`: per level its calls before its positions, its positions', its
calls after them. -/
def lvTs (TA TS TB : ℕ → Reader → Tree → Prop) (rd : Reader) : ℕ → List OsLvK → List (Tree → Prop)
  | _, [] => []
  | l, k :: ks => (k.A.map fun _ => TA l rd) ++ (TS l rd :: k.B.map fun _ => TB l rd) ++ lvTs TA TS TB rd (l + 1) ks

end
end LeanVM.Guest.B1

namespace LeanVM.Guest.B1.Arm

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.B1 LeanVM.Guest.B1.Whir
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

/-- **The split tables at `tabs`**, the caller's word `etabs`: held on every memory holding the caller's words
`Lin`, their cells among them. -/
def SplitAt (κ : ℕ) (Lin : Layout) (tabs : E) (etabs : ℕ) : Prop :=
  tabs = ofK (addressOfIndex etabs) ∧ (∀ rd, LowDef κ rd → MemL rd Lin → SplitTabs rd tabs) ∧
    ∀ e < 2 * splitTabLen, RegionL Lin (etabs + splitTab + e)

variable {fs : FnId → ℕ} {c : OsCfg} {args : List E} {cur tabs : E} {xs : List E} {tgt inn res : E}
  {pt pt1 : List E}

/-- Level `l`'s opened position `j`'s tie to the one before it (`Hints.pathTie`). -/
def osTieA (H : OsHonestA c args cur tabs xs tgt inn res pt pt1) (l j : ℕ) : ℕ :=
  Hints.pathTie (oqSA c l).pd (if j = 0 then none else some (H.ops l (j - 1))) (H.ops l j)

/-- Level `l`'s `level_queries` entries at the honest witness: its cap, its flags and its count of distinct
positions, then its opened positions' walks and its repeats. -/
noncomputable def osLvPops (H : OsHonestA c args cur tabs xs tgt inn res pt pt1) (l : ℕ) : List Pop :=
  lqPopsE (oqSA c l) (osLvA c l).queries H.z (H.capW l) (H.flW l) (H.nd l) (H.slot l) (osTieA H l) (H.ops l)
    (H.rows l) (H.sibs l) (fun r ↦ (H.reps l r).1) (fun r ↦ (H.reps l r).2)

/-- The frames after the levels: the closing rounds' and the finish's. -/
noncomputable def armRest (σ : Val) (c : OsCfg) : List Call :=
  ((osTlA c).filterMap Main.Stmt.callS).map (Main.mkCall σ) ++ (finFrames σ c).map (Main.mkCall σ)

/-- **The arm's callees' predicates**: within each bound, every callee's tree satisfying `armXT` and of at most its
name's bound of words, the head's two `assert_small_g_power` first; level `l`'s `level_queries` popping its honest
entries (`osLvPops`). -/
noncomputable def armTsR (Bd : Option (FnId → ℕ)) (H : OsHonestA c args cur tabs xs tgt inn res pt pt1)
    (σ : Val) (rd : Reader) : List (Tree → Prop) :=
  (headFrames c).map (fun _ ↦ bdT fs Bd armXT rd) ++
    (lvTs (lvTB fs Bd fun _ ↦ armXT) (lvTB fs Bd fun _ ↦ armXT)
      (lvTB fs Bd fun l rd t ↦ (t.name ≠ fn_idx% «is_zero» → t.pops coreProgram rd = osLvPops H l) ∧ armXT rd t)
      rd 0 (osLvKOf σ c 0 c.levels (osHead c).2) ++
    (List.range' 0 (armRest σ c).length).map fun _ ↦ bdT fs Bd armXT rd)

end
end LeanVM.Guest.B1.Arm
