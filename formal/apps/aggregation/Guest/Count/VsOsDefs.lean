/-
  Guest.Count.VsOsDefs

  `open_stacked`'s words at an arm by the lookups by index (`osCF`), which the kernel
  evaluates one module per arm (`Count/OsCnt*`), with its callees' words bounds (`wSBos`) and their
  checks (`leafOkB`). Few imports, so that each module stays small.
-/

module

public import Guest.Count.Fast
public import Guest.Count.VsOsTab
public import Guest.Functions.Place.OsBos
public import Guest.Functions.Whir.HelperTables

/-!
# `open_stacked`'s callees' words bounds

`wSBos f`: `wSB f`, but for the callees whose words certificates read their arguments' exponents
(`level_positions`, `level_residual`) and for `level_queries`, which has none, `osRtTab`'s entry of `f`'s
core index (`Count/VsOsTab.lean`, generated). `osAsgs m f`: the exponents arm `m` passes `f` at the arguments its certificate reads,
one assignment per rate and level whose row names `f` (`Functions.osArgsOk`). `statAtB pre b asg B`: a
certificate's preconditions hold and its bound is at most `B` at the assignment `asg`. `leafOkB m f`:
`f` a `level_queries` specialization (`lqSpecB`, bounded in `Count/VsOsLq.lean`) or `f`'s certificate within
`wSBos f` at every assignment, which `Count/VsOsLeaf.lean` proves sound.
-/

namespace LeanVM.Guest.Count

open LeanVM.Guest.Memory LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.Data LeanVM.Guest.Functions.Whir

@[expose] public section

/-- The value of key `k` in a list of pairs. -/
def alook (k : ℕ) : List (ℕ × ℕ) → Option ℕ
  | [] => none
  | q :: l => if q.1 = k then some q.2 else alook k l

/-- **`open_stacked`'s callees' words bounds**: `wSB`, but `osRtTab`'s bound for the callees it lists by core
index. -/
noncomputable def wSBos (f : FnId) : ℕ :=
  match wNameIdx f with
  | some j => (alook j osRtTab).getD (wSBJ j)
  | none => wSB f

/-- An affine bound at the exponents `asg` gives its arguments. -/
def affAt (asg : List (ℕ × ℕ)) (b : Aff) : ℕ := b.c + (b.cs.map fun q => q.2 * (alook q.1 asg).getD 0).sum

/-- A certificate's preconditions hold, and its bound is at most `B`, on arguments `g^e` at the pairs `(k, e)` of
`asg`. -/
def statAtB (pre : List (ℕ × ℕ)) (b : Aff) (asg : List (ℕ × ℕ)) (B : ℕ) : Bool :=
  asg.all (fun q => decide (q.2 < 2 ^ 64 - 1)) &&
    pre.all (fun q => match alook q.1 asg with
      | some e => preLt q.2 e
      | none => false) &&
    b.cs.all (fun q => (alook q.1 asg).isSome) && decide (affAt asg b ≤ B)

/-- The exponents arm `m` can pass its callee `f` at the arguments `Functions.osArgsOk` constrains, one assignment per
rate and level whose row names `f`; any other callee, none. -/
def osAsgs (m : ℕ) (f : FnId) : List (List (ℕ × ℕ)) :=
  if f ∈ Functions.osPosNames m then
    (List.range ligNRates).flatMap fun r ↦ (List.range (osNLevels m)).filterMap fun l ↦
      if f = osPositionsName (osLvR m r l) then some [(4, (osLvR m r l).squeezes)] else none
  else if f ∈ Functions.osResNames m then
    (List.range ligNRates).flatMap fun r ↦ (List.range (osCfg m).yrLevel).filterMap fun l ↦
      if f = osResidualName (osLvR m 0 l) then
        some [(4, (osLvR m r l).queries / resBatch), (5, (osLvR m r l).queries % resBatch)]
      else none
  else if f ∈ Functions.osSlowNames m then
    (List.range ligNRates).flatMap fun r ↦ (List.range (osCfg m).yrLevel).filterMap fun l ↦
      if f = osSlowName (osCfg m) (osLvR m 0 l) then
        some [(5, (osLvR m r l).queries / resBatch), (6, (osLvR m r l).queries % resBatch)]
      else none
  else [[]]

/-- `f` is a `level_queries` specialization (`Functions.OsLeafBounds` exempts them). -/
def lqSpecB (f : FnId) : Bool := lqTable.any (·.1 == f)

/-- Callee `f` of arm `m`: a `level_queries` specialization, or core function `wIdx f` is `f`, its certificate
within `wSBos f` at every assignment. -/
noncomputable def leafOkB (m : ℕ) (f : FnId) : Bool :=
  lqSpecB f || (wNameB (wIdx f) f && match wcertJ (wIdx f) with
    | .stat pre b _ => (osAsgs m f).all fun a ↦ statAtB pre b a (wSBos f)
    | _ => false)

/-- `osCF m` with its calls' words `k`: its frame, the largest buffers over the rates, and `k`. -/
noncomputable def osCFWith (m k : ℕ) : ℕ :=
  fsFast (Functions.openStackedName m) +
    ((List.range ligNRates).map fun ri ↦ (Functions.osSizesL (osCfgR m ri)).sum).foldl max 0 + k

/-- `open_stacked`'s words at the arm `m`, the largest over the rates, by the lookups by index: its frame, the
largest buffers over the rates, and its calls, which are the same at every rate (`Whir.osBody_rate`), so that the
kernel walks the body once. -/
noncomputable def osCF (m : ℕ) : ℕ := osCFWith m (Functions.osKidsB fsFast wSBos (osCfg m))

end
end LeanVM.Guest.Count
