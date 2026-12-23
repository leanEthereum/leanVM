module

public import ProverAsm.Contract.Commit.MerklePre

/-!
# A block's claim, step by step

The model side of cutting a sink call at its atomic accesses (`Keep/SinkSteps.lean`'s `ClosureSegs`): the
Merkle sink's effect on a block (`merkleEff`) is its one-block claim's `131` steps `cstep` of the block's
task, from the claim's first state, and those steps are, by the place the claim holds the task at:

- `cstep_claim`: holding nothing and not skipping, the claim (`claimMem`: the flags allocated if needed and
  the block's flag set, the `xchg`), after which the claim holds the task `claimed`;
- `cstep_start`: holding it `claimed`, the block's first writes (`memStep` of `.claimed`: the cut's nodes);
- `cstep_skip`: holding nothing and skipping, nothing;
- `cstep_held`: holding the task at `pc`, `pc`'s step on memory (`memStep`): a climb (`.node`) writes its band
  (`cstep_node`), an arrival (`.arrive`) adds its count to its unit's counter, `complete`'s `fetch_add`
  (`cstep_arrive`), and decides whether the claim climbs on;
- `cstep_done`: holding it done, nothing.

The steps compose (`merkleEff_segments`): any cut of the `131` steps into segments, run one after the other, is
the effect. Once the claim holds its task done the rest are nothing (`runSteps_done`), so a cut may end there
(`merkleEff_of_done`).
-/

namespace ProverAsm.Runtime.MerkleInst

open NativeRustcX64 ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder LeanVM.Parameters
  LeanVM.Semantics ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.Merkle

@[expose] public section

section
variable {cx : Ctx} {p base : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {Arena : BitVec 64 → Prop}
  {fa : DataMem → BitVec 64} {c : Claim} {t : Nat} {s : DataMem × MLoc}

/-! ## One step, by the place held -/

/-- **Holding the task at `pc`, a step is `pc`'s step on memory.** -/
theorem cstep_held {pc : AbsorbPc} (h : s.2 t = some pc) :
    cstep cx p base uptr N cut Arena fa c t s =
      ((memStep cx base uptr N cut pc s.1).1, setLoc s.2 t (some (memStep cx base uptr N cut pc s.1).2)) := by
  unfold cstep; rw [h]

/-- **Holding nothing and skipping, a step is nothing.** -/
theorem cstep_skip (h : s.2 t = none) (hs : Skip cx p Arena s.1 t) :
    cstep cx p base uptr N cut Arena fa c t s = s := by
  unfold cstep; rw [h]; exact ite_eq_left hs

/-- **Holding nothing and not skipping, a step claims the block (`xchg`)**, and the claim holds it
`claimed`. -/
theorem cstep_claim (h : s.2 t = none) (hs : ¬ Skip cx p Arena s.1 t) :
    cstep cx p base uptr N cut Arena fa c t s =
      (claimMem cx p fa s.1 t, setLoc s.2 t (some (.claimed (t * 2 ^ cx.sh.b) (cx.rows t)))) := by
  unfold cstep; rw [h, ite_eq_right hs]; rfl

/-- **Holding the task `claimed`, a step writes the block's nodes of the cut** and holds it before
`complete` at the cut. -/
theorem cstep_start {f : Nat} {rows : List (List UInt8)} (h : s.2 t = some (.claimed f rows)) :
    cstep cx p base uptr N cut Arena fa c t s =
      (putNodes cx base N cut s.1 (levelNodes cut (f / 2 ^ cut) ((f + rows.length) / 2 ^ cut)),
        setLoc s.2 t (some (if cut = 0 then .node 64 0 f rows.length
          else .node 64 cut (f >>> cut) (rows.length >>> cut)))) := by
  rw [cstep_held h]; rfl

/-- **Holding the task done, a step is nothing.** -/
theorem cstep_done (h : s.2 t = some .done) : cstep cx p base uptr N cut Arena fa c t s = s := by
  rw [cstep_held h]
  obtain ⟨d, l⟩ := s
  simp only [memStep]
  refine Prod.ext rfl (funext fun t' ↦ ?_)
  show setLoc l t (some .done) t' = l t'
  by_cases e : t' = t
  · subst e; rw [setLoc_same]; exact h.symm
  · exact setLoc_ne _ _ e

/-- **A climb's step writes its band**: holding the task at `.node (fuel + 1) level first n`, the step writes the
band `climbNodes` of the climb `climbArgs` gives, and holds the task done at the top of the tree or at the
arrival above the band. -/
theorem cstep_node {fuel level first n : Nat} (h : s.2 t = some (.node (fuel + 1) level first n)) :
    cstep cx p base uptr N cut Arena fa c t s =
      (putNodes cx base N cut s.1 (climbNodes level (climbArgs cx N level first n).1 n
          (climbArgs cx N level first n).2),
        setLoc s.2 t (some (if n = N >>> level then .done
          else .arrive fuel (level + (climbArgs cx N level first n).2)
            (first >>> (climbArgs cx N level first n).2) (n >>> (climbArgs cx N level first n).2)))) := by
  rw [cstep_held h]; rfl

/-- **An arrival's step is `complete`'s `fetch_add`**: holding the task at `.arrive fuel level first n`, its unit
`u` of `level` (one the builder holds), the step adds `n` to the counter it reads and climbs on from the unit's
first node when that fills the unit, else holds the task done. -/
theorem cstep_arrive {fuel level first n : Nat} (h : s.2 t = some (.arrive fuel level first n))
    (hu : InUnits N level (first / min unitNodes (N >>> level))) :
    cstep cx p base uptr N cut Arena fa c t s =
      (putUnit uptr s.1 level (first / min unitNodes (N >>> level))
          (wordOf s.1 (unitAddr uptr level (first / min unitNodes (N >>> level))) 8 + n),
        setLoc s.2 t (some (if wordOf s.1 (unitAddr uptr level (first / min unitNodes (N >>> level))) 8 + n =
            min unitNodes (N >>> level) then
          .node fuel level (first - first % min unitNodes (N >>> level)) (min unitNodes (N >>> level))
          else .done))) := by
  rw [cstep_held h]
  simp only [memStep, ite_eq_left hu]
  congr 3
  by_cases e : wordOf s.1 (unitAddr uptr level (first / min unitNodes (N >>> level))) 8 + n =
      min unitNodes (N >>> level)
  · rw [ite_eq_left ⟨hu, e⟩, ite_eq_left e]
  · rw [ite_eq_right fun h ↦ e h.2, ite_eq_right e]

/-! ## The steps compose -/

/-- Steps of a task the claim holds done are nothing. -/
theorem runSteps_done (h : s.2 t = some .done) :
    ∀ n, runSteps (List.replicate n (cstep cx p base uptr N cut Arena fa c t)) s = s
  | 0 => rfl
  | n + 1 => by rw [List.replicate_succ, runSteps, cstep_done h]; exact runSteps_done h n

/-- **The block's effect is its claim's `131` steps of its task.** -/
theorem merkleEff_steps (a : BitVec 64) (f : Nat) (xs : List K) (d : DataMem) :
    merkleEff cx p base uptr N cut Arena a f xs d =
      (runSteps (List.replicate 131 (cstep cx p base uptr N cut Arena (fun _ ↦ a) (blockClaim (f / 2 ^ cx.sh.b))
        (f / 2 ^ cx.sh.b))) (d, l0 (blockClaim (f / 2 ^ cx.sh.b)))).1 := by
  unfold merkleEff
  rw [show Ctx.mStepsL (cstep cx p base uptr N cut Arena (fun _ ↦ a)) 0 (blockClaim (f / 2 ^ cx.sh.b)) =
      List.replicate 131 (cstep cx p base uptr N cut Arena (fun _ ↦ a) (blockClaim (f / 2 ^ cx.sh.b))
        (f / 2 ^ cx.sh.b)) by
    simp [Ctx.mStepsL, claimLabels, claimTasks, blockClaim]]

/-- Steps run one segment after the other. -/
theorem runSteps_segs {α : Type} :
    ∀ (segs : List (List (α → α))) (s : α), runSteps segs.flatten s = (segs.map runSteps).foldl (fun s f ↦ f s) s
  | [], _ => rfl
  | seg :: segs, s => by
    rw [List.flatten_cons, runSteps_append, List.map_cons, List.foldl_cons]
    exact runSteps_segs segs _

/-- **Any cut of the block's steps into segments composes to its effect**: segments whose steps, in turn, are
the claim's `131` steps of the block's task (`hflat`), run one after the other from the claim's first state. -/
theorem merkleEff_segments (a : BitVec 64) (f : Nat) (xs : List K) (d : DataMem)
    (segs : List (List (DataMem × MLoc → DataMem × MLoc)))
    (hflat : segs.flatten = List.replicate 131 (cstep cx p base uptr N cut Arena (fun _ ↦ a)
      (blockClaim (f / 2 ^ cx.sh.b)) (f / 2 ^ cx.sh.b))) :
    merkleEff cx p base uptr N cut Arena a f xs d =
      ((segs.map runSteps).foldl (fun s g ↦ g s) (d, l0 (blockClaim (f / 2 ^ cx.sh.b)))).1 := by
  rw [merkleEff_steps, ← hflat, runSteps_segs]

/-- **A block's effect is its first `n` steps once they hold its task done**: the `131 - n` steps after are
nothing. -/
theorem merkleEff_of_done (a : BitVec 64) (f : Nat) (xs : List K) (d : DataMem) {n : Nat} (hn : n ≤ 131)
    (h : (runSteps (List.replicate n (cstep cx p base uptr N cut Arena (fun _ ↦ a) (blockClaim (f / 2 ^ cx.sh.b))
      (f / 2 ^ cx.sh.b))) (d, l0 (blockClaim (f / 2 ^ cx.sh.b)))).2 (f / 2 ^ cx.sh.b) = some .done) :
    merkleEff cx p base uptr N cut Arena a f xs d =
      (runSteps (List.replicate n (cstep cx p base uptr N cut Arena (fun _ ↦ a) (blockClaim (f / 2 ^ cx.sh.b))
        (f / 2 ^ cx.sh.b))) (d, l0 (blockClaim (f / 2 ^ cx.sh.b)))).1 := by
  rw [merkleEff_steps, show 131 = n + (131 - n) by omega, List.replicate_add, runSteps_append,
    runSteps_done h]

end

end

#guard_axioms cstep_claim
#guard_axioms cstep_start
#guard_axioms cstep_arrive
#guard_axioms merkleEff_segments
#guard_axioms merkleEff_of_done

end ProverAsm.Runtime.MerkleInst
