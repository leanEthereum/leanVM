module

public import Common.Sponge
public import Common.SimDefs
public import Statement.RandomPermutation
public import Common.Eager
public import Common.Lemmas
public import Common.Keccak
public import Common.Defs
public import VCVio.OracleComp.EvalDist.Sum

/-!
# Calls

In parts:

* A duplex challenge derivation from a seeded state, with branches: the derivation and its simulator
* A duplex challenge derivation from a seeded state, with branches: definitions
* The simulator with lazy challenges is the random function
* The simulator against a fixed table of challenges
* The simulator's invariant
* Without collision, the derived challenges are the table's
* The probability of a collision
* The duplex challenges are a random oracle of the roots, up to collisions
* The simulator's queries of the challenges
-/

@[expose] public section

/-!
## A duplex challenge derivation from a seeded state, with branches: the derivation and its simulator

Each root's derivation starts at a state of its own, `first r iv` from the label's hash `iv`, and
branches from its answer: `y₀ = F (first r iv)`, then `y_j = F (next j y₀)` for `j = 1 … n - 1`,
each branch's state written over the rate of `y₀` and keeping its capacity. LeanDA derives its
challenge so (`membership_challenge`, `verifier/src/da.rs`: the transcript seeded with the label's
hash and the root, then a grind whose nonce `j - 1` is absorbed into a copy of the seeded sponge,
branch `j`). The first states share the capacity of `init iv`. The simulator recognises a root's
first state from the label's hash (`dec iv x`), which it records when the label is hashed, and the
branches of a root once it has programmed the root's first answer.
-/

set_option linter.unusedSectionVars false

open OracleComp OracleSpec Common
open Common.Duplex (GSpec hP gaP)

namespace Common.SeedDuplex

/-- **A duplex challenge derivation** with `n` challenges: the label, a state of the first
states' capacity (`init`), the first state of a root's derivation from the label's hash
(`first`), the state of branch `j` from the first answer (`next j`), the answers as a challenge
and the rest (`build`), the capacity of the rest (`capW`), and the recognition of the first
states (`dec`). -/
structure DuplexSpec (Msg Dg St Root Z W Cp : Type) (n : ℕ) where
  /-- The label whose hash seeds the derivations. -/
  label : Msg
  /-- A state with the capacity of the first states, from the label's hash. -/
  init : Dg → St
  /-- The first state of a root's derivation, from the label's hash. -/
  first : Root → Dg → St
  /-- The state of branch `j` (`0 < j`) from the first answer. -/
  next : Fin n → St → St
  /-- An answer from its challenge and its rest. -/
  build : Z × W ≃ St
  /-- The capacity of a rest. -/
  capW : W → Cp
  /-- The root whose derivation a state starts, from the label's hash, if any. -/
  dec : Dg → St → Option Root
  dec_iff : ∀ d x r, dec d x = some r ↔ first r d = x
  /-- There is at least one challenge. -/
  n_pos : 0 < n
  /-- The first states have the capacity of `init`. -/
  cap_first : ∀ r d, capW (build.symm (first r d)).2 = capW (build.symm (init d)).2
  /-- A branch keeps the first answer's capacity. -/
  cap_next : ∀ j y, capW (build.symm (next j y)).2 = capW (build.symm y).2
  /-- Different branches of one answer have different states. -/
  next_inj : ∀ j j' y, j.val ≠ 0 → j'.val ≠ 0 → next j y = next j' y → j = j'

variable {Msg Dg St Root Z W Cp : Type} {n : ℕ}

namespace DuplexSpec

variable (D : DuplexSpec Msg Dg St Root Z W Cp n)

/-- The capacity of a state. -/
def cap (x : St) : Cp := D.capW (D.build.symm x).2

end DuplexSpec

/-- The two-oracle random-oracle model: coins, `H` and `F`. -/
abbrev Rom2 (Msg Dg St : Type) := unifSpec + hfSpec Msg Dg St

/-- An `H` query. -/
abbrev hQ [DecidableEq Msg] [DecidableEq St] (m : Msg) : OracleComp (Rom2 Msg Dg St) Dg :=
  liftM ((Rom2 Msg Dg St).query (.inr (.inl m)))

/-- The simulator's state: the answered states with their answers and the challenge they were
programmed with, newest first; the registered branches; the state `init`
of the label's hash and the hash, once known; the collision flag. -/
structure SimSt (Dg St Root : Type) (n : ℕ) where
  log : List (St × St × Option (Root × Fin n))
  lab : List (St × (Root × Fin n))
  x0 : Option St
  iv : Option Dg
  bad : Bool

/-- The initial simulator state. -/
def SimSt.init : SimSt Dg St Root n := ⟨[], [], none, none, false⟩

section Sim

variable [DecidableEq St] [DecidableEq Root] [DecidableEq Cp]
  (D : DuplexSpec Msg Dg St Root Z W Cp n)

/-- The recorded answer at a state. -/
def SimSt.answer (s : SimSt Dg St Root n) (x : St) : Option St :=
  (s.log.find? (·.1 = x)).map (·.2.1)

/-- The challenges used for programming. -/
def SimSt.used (s : SimSt Dg St Root n) : List (Root × Fin n) := s.log.filterMap (·.2.2)

/-- The registered challenge of a branch state. -/
def SimSt.labOf (s : SimSt Dg St Root n) (x : St) : Option (Root × Fin n) :=
  (s.lab.find? (·.1 = x)).map (·.2)

/-- **The challenge a fresh state would be programmed with**: `(r, 0)` at `first r iv`; else its
registered one. -/
def efflab (s : SimSt Dg St Root n) (x : St) : Option (Root × Fin n) :=
  match s.iv with
    | some d => match D.dec d x with
      | some r => some (r, ⟨0, D.n_pos⟩)
      | none => s.labOf x
    | none => s.labOf x

/-- The capacities seen: of the answered states, of their answers, and of the first
states. -/
def forb (s : SimSt Dg St Root n) : Finset Cp :=
  (s.log.map (D.cap ·.1) ++ s.log.map (D.cap ·.2.1) ++ s.x0.toList.map D.cap).toFinset

/-- The branches of the root `r` from its first answer `y`, each with its challenge. -/
def children (r : Root) (y : St) : List (St × (Root × Fin n)) :=
  ((List.finRange n).filter fun j ↦ j.val ≠ 0).map fun j ↦ (D.next j y, (r, j))

/-- The state after answering the fresh state `x` with `y`, programmed with `lbl`: programming a
root's first answer registers its branches. -/
def SimSt.record (s : SimSt Dg St Root n) (x y : St) (lbl : Option (Root × Fin n)) :
    SimSt Dg St Root n where
  log := (x, y, lbl) :: s.log
  lab := match lbl with
    | some (r, j) => if j.val = 0 then children D r y ++ s.lab else s.lab
    | none => s.lab
  x0 := s.x0
  iv := s.iv
  bad := s.bad || decide (D.cap y ∈ insert (D.cap x) (forb D s))

variable {ι' : Type} {hs' : OracleSpec ι'} [SampleableType St] [SampleableType W]
  (hQ' : Msg → OracleComp (unifSpec + hs') Dg) (ga : Root → Fin n → OracleComp (unifSpec + hs') Z)

/-- The answer and challenge of a fresh state. -/
noncomputable def freshAns (s : SimSt Dg St Root n) (x : St) :
    OracleComp (unifSpec + hs') (St × Option (Root × Fin n)) :=
  match efflab D s x with
  | some (r, j) =>
    if (r, j) ∈ s.used then (·, none) <$> (liftM ($ᵗ St) : OracleComp (unifSpec + hs') St)
    else do
      let z ← ga r j
      let w ← (liftM ($ᵗ W) : OracleComp (unifSpec + hs') W)
      pure (D.build (z, w), some (r, j))
  | none => (·, none) <$> (liftM ($ᵗ St) : OracleComp (unifSpec + hs') St)

/-- **The simulator** of `F`, forwarding coins and `H` (and recording the label's hash and `init`
of it when the label is hashed). -/
noncomputable def simImpl [DecidableEq Msg] :
    QueryImpl (Rom2 Msg Dg St) (StateT (SimSt Dg St Root n) (OracleComp (unifSpec + hs')))
  | .inl k => liftM (liftM (unifSpec.query k : ProbComp (Fin (k + 1))) :
      OracleComp (unifSpec + hs') (Fin (k + 1)))
  | .inr (.inl m) => StateT.mk fun s ↦ do
      let d ← hQ' m
      pure (d, if m = D.label then { s with x0 := some (D.init d), iv := some d } else s)
  | .inr (.inr x) => StateT.mk fun s ↦
      match s.answer x with
      | some y => pure (y, s)
      | none => do
        let a ← freshAns D ga s x
        pure (a.1, s.record D x a.1 a.2)

end Sim

end Common.SeedDuplex

end

@[expose] public section

/-!
## A duplex challenge derivation from a seeded state, with branches: definitions

A protocol derives the challenges of a root (`chalP`) by a duplex over a random function `F` on
states: `y₀ = F (first r iv)` from the label's hash `iv = H label`, then the branches
`y_j = F (next j y₀)`, `j = 1 … n - 1`, the challenges being `out y₀, …, out y_(n-1)`. LeanDA's
challenge over Keccak-f[1600] is read off the branches, its grind's nonces
(`membership_challenge`), whose `first`, `next`, `out` read and write lanes
of the state.

The **simulator** (`simImpl`) answers `F` for an adversary from a random oracle `G` of the roots
(through `ga r j`, the challenge `j` of root `r`): a fresh query at the state `first r iv`, or at a
state `next j y` registered after programming the answer `y` with the challenge `(r, 0)`, is
answered `build (G r j, w)` for a fresh `w`, and every other fresh query uniformly. It records a
*collision* (`bad`) when a fresh answer's capacity (`cap`) is one of the capacities seen so far
(the first states' among them) or that of the query, which is what can make the derived
challenges differ from `G`.
-/

set_option linter.unusedSectionVars false

open OracleComp OracleSpec
open Common
open Common.Duplex (GSpec hP gaP)

namespace Common.SeedDuplex

theorem ite_pos' {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

theorem ite_neg' {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := by simp [h]

variable {Msg Dg St Root Z W Cp : Type} {n : ℕ}

namespace DuplexSpec

variable (D : DuplexSpec Msg Dg St Root Z W Cp n)

/-- The challenge an answer carries. -/
def out (y : St) : Z := (D.build.symm y).1

end DuplexSpec

section Programs

variable [DecidableEq Msg] [DecidableEq St]

/-- An `F` query. -/
abbrev fQ (x : St) : OracleComp (Rom2 Msg Dg St) St :=
  liftM ((Rom2 Msg Dg St).query (.inr (.inr x)))

variable (D : DuplexSpec Msg Dg St Root Z W Cp n)

/-- The indices of the branches, `1 … n - 1`. -/
def branchIdx (n : ℕ) : List (Fin n) := (List.finRange n).tail

/-- The challenges of the branches `js` from the first answer `y₀`. -/
def branchesP (y₀ : St) : List (Fin n) → OracleComp (Rom2 Msg Dg St) (List Z)
  | [] => pure []
  | j :: js => do
    let y ← fQ (Dg := Dg) (D.next j y₀)
    let zs ← branchesP y₀ js
    pure (D.out y :: zs)

/-- **The challenges of a root**, by the duplex over `F`. -/
def chalP (r : Root) : OracleComp (Rom2 Msg Dg St) (List Z) := do
  let iv ← hQ (St := St) D.label
  let y₀ ← fQ (Dg := Dg) (D.first r iv)
  let zs ← branchesP D y₀ (branchIdx n)
  pure (D.out y₀ :: zs)

end Programs

end Common.SeedDuplex
end

@[expose] public section

/-!
## The simulator with lazy challenges is the random function

With the challenges `G` a random oracle on `(r, j)` (`gaP`), the simulator's fresh answers are
uniform: a programmed answer `build (G r j, w)` uses a challenge never used before, so `G r j` is
fresh, and `build` of two uniform parts is uniform. So running any computation with `F` answered
by the simulator is running it with `F` a random function (`run'_simImpl_evalDistEq`).
-/

set_option linter.unusedSectionVars false

open OracleComp OracleSpec
open Common
open Common.Duplex (GSpec hP gaP)

namespace Common.SeedDuplex

variable {Msg Dg St Root Z W Cp : Type} {n : ℕ}
  [DecidableEq Msg] [DecidableEq St] [DecidableEq Root] [DecidableEq Cp]
  [SampleableType Dg] [SampleableType St] [SampleableType Z] [SampleableType W]
  [Fintype St] [Fintype Z] [Fintype W]
  (D : DuplexSpec Msg Dg St Root Z W Cp n)

/-- The two-oracle cache a simulated state shows: `H` from the cache, `F` from the log. -/
def mergeCache (c : (GSpec Msg Dg Root Z n).QueryCache) (s : SimSt Dg St Root n) :
    (hfSpec Msg Dg St).QueryCache :=
  QueryCache.ofFn fun
    | .inl m => c (.inl m)
    | .inr x => s.answer x

end Common.SeedDuplex

namespace Common.SeedDuplex

variable {Msg Dg St Root Z W Cp : Type} {n : ℕ}
  [DecidableEq Msg] [DecidableEq St] [DecidableEq Root] [DecidableEq Cp]
  [SampleableType Dg] [SampleableType St] [SampleableType Z] [SampleableType W]
  [Fintype St] [Fintype Z] [Fintype W]
  (D : DuplexSpec Msg Dg St Root Z W Cp n)

/-- The projection of the simulated world's state. -/
def projSC (sc : SimSt Dg St Root n × (GSpec Msg Dg Root Z n).QueryCache) :
    (hfSpec Msg Dg St).QueryCache := mergeCache sc.2 sc.1

theorem projSC_log {s s' : SimSt Dg St Root n} (h : s'.log = s.log)
    (c : (GSpec Msg Dg Root Z n).QueryCache) : projSC (s', c) = projSC (s, c) := by
  refine QueryCache.ext fun t ↦ ?_
  rcases t with m | x
  · rfl
  · simp [projSC, mergeCache, SimSt.answer, h]

@[simp] theorem projSC_x0 (s : SimSt Dg St Root n) (o : Option St) (d : Option Dg)
    (c : (GSpec Msg Dg Root Z n).QueryCache) :
    projSC ({ s with x0 := o, iv := d }, c) = projSC (s, c) := projSC_log rfl c

theorem projSC_cacheQuery_inl (s : SimSt Dg St Root n) (c : (GSpec Msg Dg Root Z n).QueryCache)
    (m : Msg) (u : Dg) :
    projSC (s, c.cacheQuery (.inl m) u) = (projSC (s, c)).cacheQuery (.inl m) u := by
  refine QueryCache.ext fun t ↦ ?_
  rcases t with m' | x
  · by_cases h : m' = m
    · subst h; simp [projSC, mergeCache]
    · rw [QueryCache.cacheQuery_of_ne _ _ (by simpa using h)]
      simp [projSC, mergeCache, QueryCache.cacheQuery_of_ne _ _ (show (Sum.inl m' : Msg ⊕ _) ≠ .inl m
        by simpa using h)]
  · rw [QueryCache.cacheQuery_of_ne _ _ (by simp)]
    rfl

theorem projSC_cacheQuery_inr (s : SimSt Dg St Root n) (c : (GSpec Msg Dg Root Z n).QueryCache)
    (rj : Root × Fin n) (z : Z) :
    projSC (s, c.cacheQuery (.inr rj) z) = projSC (s, c) := by
  refine QueryCache.ext fun t ↦ ?_
  rcases t with m' | x
  · simp only [projSC, mergeCache, QueryCache.ofFn_apply]
    rw [QueryCache.cacheQuery_of_ne _ _ (by simp)]
  · rfl

theorem projSC_record (s : SimSt Dg St Root n) (c : (GSpec Msg Dg Root Z n).QueryCache)
    (x y : St) (lbl : Option (Root × Fin n)) :
    projSC (s.record D x y lbl, c) = (projSC (s, c)).cacheQuery (.inr x) y := by
  refine QueryCache.ext fun t ↦ ?_
  rcases t with m' | x'
  · rw [QueryCache.cacheQuery_of_ne _ _ (by simp)]
    rfl
  · by_cases h : x' = x
    · subst h
      simp [projSC, mergeCache, SimSt.answer, SimSt.record]
    · rw [QueryCache.cacheQuery_of_ne _ _ (by simpa using h)]
      simp only [projSC, mergeCache, SimSt.answer, SimSt.record, QueryCache.ofFn_apply]
      rw [List.find?_cons_of_neg (by simpa [eq_comm] using h)]

omit [DecidableEq Msg] [DecidableEq St] [DecidableEq Root] [DecidableEq Cp]
  [SampleableType Dg] [SampleableType St] [SampleableType Z] [SampleableType W]
  [Fintype St] [Fintype Z] [Fintype W] in
theorem unifFwdImpl_run' {ι : Type} (hs : OracleSpec ι) (k : ℕ) (c : hs.QueryCache) :
    (unifFwdImpl hs k).run c = (·, c) <$> (unifSpec.query k : ProbComp (Fin (k + 1))) := by
  simpa using unifFwdImpl.simulateQ_run (hashSpec := hs) (unifSpec.query k : ProbComp _) c

omit [DecidableEq Msg] [DecidableEq St] [DecidableEq Root] [DecidableEq Cp] [Fintype St]
  [Fintype Z] [Fintype W] [SampleableType Dg] in
/-- A uniform challenge and a uniform rest make a uniform answer. -/
theorem uniform_build :
    (do let z ← ($ᵗ Z : ProbComp Z); let w ← ($ᵗ W : ProbComp W); pure (D.build (z, w))) =ᵈ
      ($ᵗ St : ProbComp St) := by
  refine _root_.EvalDistEq.of_forall_prEvent_eq fun p ↦ ?_
  have h := SampleableType.prEvent_uniformSample_pair_of_bijective
    (g := fun z w ↦ D.build (z, w)) (γ := St) (by
      simpa [Function.uncurry_def] using D.build.bijective) p
  simpa [prEvent_norm] using h

/-- The fresh answers of the simulator: the cache changes only in the challenges, and the answer
is uniform when the challenges in the cache are used ones. -/
theorem freshAns_run (s : SimSt Dg St Root n) (x : St) (c : (GSpec Msg Dg Root Z n).QueryCache)
    (hinv : ∀ r j, c (.inr (r, j)) ≠ none → (r, j) ∈ s.used) :
    (fun z ↦ (z.1.1, projSC (s, z.2))) <$>
        (simulateQ (GSpec Msg Dg Root Z n).romImpl (freshAns D gaP s x)).run c =ᵈ
      (fun y ↦ (y, projSC (s, c))) <$> ($ᵗ St : ProbComp St) := by
  unfold freshAns
  split
  · next r j _ =>
    split_ifs with hu
    · simp [simulateQ_map, OracleSpec.simulateQ_romImpl_liftM_run, Functor.map_map]
    · have hc : c (.inr (r, j)) = none := by
        by_contra h; exact hu (hinv r j h)
      simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure,
        OracleSpec.simulateQ_romImpl_liftM_run]
      rw [show (simulateQ (GSpec Msg Dg Root Z n).romImpl (gaP r j)).run c =
        roStep (.inr (r, j)) c from run_hq _ _, roStep_of_none hc]
      simp only [bind_assoc, pure_bind, map_bind, bind_map_left, map_pure, projSC_cacheQuery_inr]
      have := (uniform_build D).map (fun y ↦ (y, projSC (s, c)))
      simpa [map_bind] using this
  · simp [simulateQ_map, OracleSpec.simulateQ_romImpl_liftM_run, Functor.map_map]

theorem sim_step (t : (Rom2 Msg Dg St).Domain) (s : SimSt Dg St Root n)
    (c : (GSpec Msg Dg Root Z n).QueryCache)
    (hinv : ∀ r j, c (.inr (r, j)) ≠ none → (r, j) ∈ s.used) :
    Prod.map id projSC <$> ((foldRO (simImpl D hP gaP)) t).run (s, c) =ᵈ
      ((hfSpec Msg Dg St).romImpl t).run (projSC (s, c)) := by
  rw [foldRO_run]
  rcases t with k | m | x
  · simp only [simImpl]
    simp [unifFwdImpl_run', Functor.map_map]
  · simp only [simImpl, StateT.run_mk, simulateQ_bind, StateT.run_bind, simulateQ_pure,
      StateT.run_pure]
    rw [show ((hfSpec Msg Dg St).romImpl (.inr (.inl m))).run (projSC (s, c)) =
      roStep (.inl m) (projSC (s, c)) from romImpl_inr_run _ _]
    rw [show (simulateQ (GSpec Msg Dg Root Z n).romImpl (hP m)).run c = roStep (.inl m) c from
      run_hq _ _]
    have hp : projSC (s, c) (.inl m) = c (.inl m) := rfl
    rcases h : c (.inl m) with _ | v
    · rw [roStep_of_none h, roStep_of_none (hp.trans h)]
      simp only [bind_assoc, pure_bind, map_bind, map_pure, Prod.map_apply, id_eq]
      refine (EvalDistEq.bind_right _ fun u ↦ ?_)
      split_ifs <;>
        simp [projSC_cacheQuery_inl]
    · rw [roStep_of_some h, roStep_of_some (hp.trans h)]
      simp only [pure_bind, map_pure, Prod.map_apply, id_eq]
      split_ifs <;> simp
  · simp only [simImpl, StateT.run_mk]
    have hp : projSC (s, c) (.inr x) = s.answer x := rfl
    rw [show ((hfSpec Msg Dg St).romImpl (.inr (.inr x))).run (projSC (s, c)) =
      roStep (.inr x) (projSC (s, c)) from romImpl_inr_run _ _]
    rcases h : s.answer x with _ | y
    · rw [roStep_of_none (hp.trans h)]
      simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, map_bind,
        map_pure, Prod.map_apply, id_eq, projSC_record]
      have key := (freshAns_run D s x c hinv).map (fun p ↦ (p.1, p.2.cacheQuery (.inr x) p.1))
      simp only [Functor.map_map] at key
      rw [← bind_pure_comp] at key
      simpa [map_eq_bind_pure_comp] using key
    · rw [roStep_of_some (hp.trans h)]
      simp

end Common.SeedDuplex

namespace Common.SeedDuplex

variable {Msg Dg St Root Z W Cp : Type} {n : ℕ}
  [DecidableEq Msg] [DecidableEq St] [DecidableEq Root] [DecidableEq Cp]
  [SampleableType Dg] [SampleableType St] [SampleableType Z] [SampleableType W]
  [Fintype St] [Fintype Z] [Fintype W]
  (D : DuplexSpec Msg Dg St Root Z W Cp n)

/-- The simulator's invariant: a cached challenge is a used one. -/
def CacheUsed (sc : SimSt Dg St Root n × (GSpec Msg Dg Root Z n).QueryCache) : Prop :=
  ∀ r j, sc.2 (.inr (r, j)) ≠ none → (r, j) ∈ sc.1.used

theorem used_record (s : SimSt Dg St Root n) (x y : St) (lbl : Option (Root × Fin n)) :
    (s.record D x y lbl).used = lbl.toList ++ s.used := by
  cases lbl <;> simp [SimSt.used, SimSt.record]

theorem freshAns_cache (s : SimSt Dg St Root n) (x : St) (c : (GSpec Msg Dg Root Z n).QueryCache)
    {z} (hz : z ∈ support ((simulateQ (GSpec Msg Dg Root Z n).romImpl
      (freshAns D gaP s x)).run c)) (r : Root) (j : Fin n)
    (hrj : z.2 (.inr (r, j)) ≠ none) : c (.inr (r, j)) ≠ none ∨ z.1.2 = some (r, j) := by
  unfold freshAns at hz
  split at hz
  · next r' j' _ =>
    split_ifs at hz
    · simp [simulateQ_map, OracleSpec.simulateQ_romImpl_liftM_run] at hz
      obtain ⟨y, rfl⟩ := hz
      exact Or.inl hrj
    · simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure,
        OracleSpec.simulateQ_romImpl_liftM_run, mem_support_bind_iff, support_map, Set.mem_image,
        support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨v, hv, _, ⟨w, -, rfl⟩, rfl⟩ := hz
      rw [show (simulateQ (GSpec Msg Dg Root Z n).romImpl (gaP r' j')).run c =
        roStep (.inr (r', j')) c from run_hq _ _] at hv
      by_cases he : (r, j) = (r', j')
      · exact Or.inr (by simp [he])
      · left
        rcases hcm : c (.inr (r', j')) with _ | u
        · rw [roStep_of_none hcm] at hv
          simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hv
          obtain ⟨u, -, rfl⟩ := hv
          simpa [QueryCache.cacheQuery_of_ne _ _ (show (Sum.inr (r, j) : Msg ⊕ _) ≠
            .inr (r', j') by simpa using he)] using hrj
        · rw [roStep_of_some hcm] at hv
          simp only [support_pure, Set.mem_singleton_iff] at hv
          subst hv; exact hrj
  · simp [simulateQ_map, OracleSpec.simulateQ_romImpl_liftM_run] at hz
    obtain ⟨y, rfl⟩ := hz
    exact Or.inl hrj

theorem cacheUsed_step (t : (Rom2 Msg Dg St).Domain)
    (sc : SimSt Dg St Root n × (GSpec Msg Dg Root Z n).QueryCache) (h : CacheUsed sc)
    {z} (hz : z ∈ support (((foldRO (simImpl D hP gaP)) t).run sc)) : CacheUsed z.2 := by
  obtain ⟨s, c⟩ := sc
  rw [foldRO_run] at hz
  simp only [support_map, Set.mem_image] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  intro r j hrj
  rcases t with k | m | x
  · simp only [simImpl] at hw
    simp [unifFwdImpl_run'] at hw
    obtain ⟨y, rfl⟩ := hw
    exact h r j hrj
  · simp only [simImpl, StateT.run_mk, simulateQ_bind, StateT.run_bind, simulateQ_pure,
      StateT.run_pure, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    rw [show (simulateQ (GSpec Msg Dg Root Z n).romImpl (hP m)).run c = roStep (.inl m) c from
      run_hq _ _] at hv
    have hc : v.2 (.inr (r, j)) = c (.inr (r, j)) := by
      rcases hcm : c (.inl m) with _ | u
      · rw [roStep_of_none hcm] at hv
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hv
        obtain ⟨u, -, rfl⟩ := hv
        exact QueryCache.cacheQuery_of_ne _ _ (by simp)
      · rw [roStep_of_some hcm] at hv
        simp only [support_pure, Set.mem_singleton_iff] at hv
        subst hv; rfl
    simp only at hrj ⊢
    rw [hc] at hrj
    split_ifs <;> exact h r j hrj
  · simp only [simImpl, StateT.run_mk] at hw
    rcases ha : s.answer x with _ | y
    · simp only [ha, simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure,
        mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
      obtain ⟨v, hv, rfl⟩ := hw
      simp only [used_record]
      rcases freshAns_cache D s x c hv r j hrj with h1 | h1
      · exact List.mem_append_right _ (h r j h1)
      · simp [h1]
    · simp only [ha, simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hw
      subst hw
      exact h r j hrj

/-- **The simulator with lazy challenges is the random function `F`**: running a computation of
the two-oracle model with `F` answered by the simulator (challenges `G` a random oracle on
`(r, j)`) is, in distribution, running it in the two-oracle random-oracle model. -/
theorem run'_simImpl_evalDistEq {α : Type} (X : OracleComp (Rom2 Msg Dg St) α) :
    (simulateQ (GSpec Msg Dg Root Z n).romImpl
        ((simulateQ (simImpl D hP gaP) X).run' SimSt.init)).run' ∅ =ᵈ
      (simulateQ (hfSpec Msg Dg St).romImpl X).run' ∅ := by
  rw [run'_simulateQ_foldRO]
  have h0 : projSC ((SimSt.init : SimSt Dg St Root n), (∅ : (GSpec Msg Dg Root Z n).QueryCache)) =
      ∅ := by
    refine QueryCache.ext fun t ↦ ?_
    rcases t with m | x <;> rfl
  rw [← h0]
  exact run'_simulateQ_evalDistEq_of_inv _ _ CacheUsed projSC
    (fun t sc h z hz ↦ cacheUsed_step D t sc h hz)
    (fun t sc h ↦ by obtain ⟨s, c⟩ := sc; exact sim_step D t s c h) X _
    (fun r j h ↦ absurd rfl h)

end Common.SeedDuplex
end

@[expose] public section

/-!
## The simulator against a fixed table of challenges

With the challenges sampled in advance as a table `g` (`eagerImpl`, `run'_romImpl_evalDistEq_eager`),
the simulator and the random oracle `H` fold into one stateful implementation over `ProbComp`
(`tabImpl`), whose steps are described here (`tab_coin`, `tab_H`, `tab_F`).
-/

set_option linter.unusedSectionVars false

open OracleComp OracleSpec
open Common
open Common.Duplex (GSpec hP gaP)

namespace Common

section FoldWith

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {ι' : Type} {spec' : OracleSpec.{0, 0} ι'}
  {σ τ α : Type}

/-- Fold an outer stateful implementation over `ProbComp` into the state of an implementation. -/
noncomputable def foldWith (outer : QueryImpl spec' (StateT τ ProbComp))
    (impl : QueryImpl spec (StateT σ (OracleComp spec'))) :
    QueryImpl spec (StateT (σ × τ) ProbComp) :=
  (outer.mapStateTBase impl).flattenStateT

theorem foldWith_run (outer : QueryImpl spec' (StateT τ ProbComp))
    (impl : QueryImpl spec (StateT σ (OracleComp spec'))) (t : spec.Domain) (s : σ) (c : τ) :
    ((foldWith outer impl) t).run (s, c) =
      (fun y ↦ (y.1.1, (y.1.2, y.2))) <$> (simulateQ outer ((impl t).run s)).run c :=
  rfl

theorem run_simulateQ_foldWith (outer : QueryImpl spec' (StateT τ ProbComp))
    (impl : QueryImpl spec (StateT σ (OracleComp spec'))) (oa : OracleComp spec α) (s : σ)
    (c : τ) :
    (simulateQ outer ((simulateQ impl oa).run s)).run c =
      (fun z ↦ ((z.1, z.2.1), z.2.2)) <$> (simulateQ (foldWith outer impl) oa).run (s, c) := by
  rw [foldWith, OracleComp.simulateQ_flattenStateT_run, ← QueryImpl.simulateQ_mapStateTBase_run]
  simp

theorem run'_simulateQ_foldWith (outer : QueryImpl spec' (StateT τ ProbComp))
    (impl : QueryImpl spec (StateT σ (OracleComp spec'))) (oa : OracleComp spec α) (s : σ)
    (c : τ) :
    (simulateQ outer ((simulateQ impl oa).run' s)).run' c =
      (simulateQ (foldWith outer impl) oa).run' (s, c) := by
  have h := congrArg (fun x ↦ (fun z ↦ z.1.1) <$> x) (run_simulateQ_foldWith outer impl oa s c)
  simp only [Functor.map_map] at h
  simpa [StateT.run'_eq, simulateQ_map] using h

end FoldWith

end Common

namespace Common.SeedDuplex

variable {Msg Dg St Root Z W Cp : Type} {n : ℕ}
  [DecidableEq Msg] [DecidableEq St] [DecidableEq Root] [DecidableEq Cp]
  [SampleableType Dg] [SampleableType St] [SampleableType Z] [SampleableType W]
  [Fintype St] [Fintype Z] [Fintype W] [Fintype Root] [Nonempty Z]
  (D : DuplexSpec Msg Dg St Root Z W Cp n)

/-- A table of challenges. -/
abbrev Tab (Root Z : Type) (n : ℕ) := Subtype (fun _ : Root × Fin n ↦ True) → Z

/-- The challenge `(r, j)` of a table. -/
def Tab.at (g : Tab Root Z n) (r : Root) (j : Fin n) : Z := g ⟨(r, j), trivial⟩

/-- The challenges a table, `H` a random oracle. -/
noncomputable abbrev tabOuter (g : Tab Root Z n) :=
  eagerImpl (hs := roSpec Msg Dg) (fun _ : Root × Fin n ↦ True) g

/-- **The simulator against the table `g`**, with `H` folded in. -/
noncomputable def tabImpl (g : Tab Root Z n) :
    QueryImpl (Rom2 Msg Dg St)
      (StateT (SimSt Dg St Root n × (GSpec Msg Dg Root Z n).QueryCache) ProbComp) :=
  foldWith (tabOuter g) (simImpl D hP gaP)

/-- The challenge a fresh state is programmed with, if any. -/
def progLbl (s : SimSt Dg St Root n) (x : St) : Option (Root × Fin n) :=
  match efflab D s x with
  | some L => if L ∈ s.used then none else some L
  | none => none

/-- A cache without challenges. -/
def GFree (c : (GSpec Msg Dg Root Z n).QueryCache) : Prop := ∀ d, c (.inr d) = none

theorem tab_coin (g : Tab Root Z n) (k : ℕ) (s : SimSt Dg St Root n)
    (c : (GSpec Msg Dg Root Z n).QueryCache) {z}
    (hz : z ∈ support ((tabImpl D g (.inl k)).run (s, c))) : z.2 = (s, c) := by
  rw [tabImpl, foldWith_run] at hz
  simp only [simImpl, StateT.run_monadLift, monadLift_self, simulateQ_bind, StateT.run_bind,
    simulateQ_pure, StateT.run_pure, simulateQ_eagerImpl_liftM] at hz
  simp at hz
  obtain ⟨a, rfl⟩ := hz
  rfl

theorem tabOuter_hP (g : Tab Root Z n) (m : Msg) (c : (GSpec Msg Dg Root Z n).QueryCache) :
    (simulateQ (tabOuter g) (hP (Root := Root) (Z := Z) (n := n) m)).run c =
      roStep (hs := GSpec Msg Dg Root Z n) (.inl m) c := by
  rw [hP, show (simulateQ (tabOuter g) (liftM ((unifSpec + GSpec Msg Dg Root Z n).query
    (.inr (.inl m))))) = tabOuter g (.inr (.inl m)) from simulateQ_spec_query _ _]
  change ((GSpec Msg Dg Root Z n).randomOracle (.inl m)).run c = _
  rw [randomOracle.run_eq]
  rfl

theorem tabOuter_gaP (g : Tab Root Z n) (r : Root) (j : Fin n)
    (c : (GSpec Msg Dg Root Z n).QueryCache) :
    (simulateQ (tabOuter g) (gaP (Msg := Msg) (Dg := Dg) r j)).run c =
      pure ((c (.inr (r, j))).getD (g.at r j), c) := by
  rw [gaP, show (simulateQ (tabOuter g) (liftM ((unifSpec + GSpec Msg Dg Root Z n).query
    (.inr (.inr (r, j)))))) = tabOuter g (.inr (.inr (r, j))) from simulateQ_spec_query _ _]
  simp [eagerImpl, Tab.at]

theorem tabOuter_G_run (g : Tab Root Z n) (r : Root) (j : Fin n)
    (c : (GSpec Msg Dg Root Z n).QueryCache) :
    (tabOuter (Msg := Msg) (Dg := Dg) g (.inr (.inr (r, j)))).run c =
      pure ((c (.inr (r, j))).getD (g.at r j), c) := by
  simp [eagerImpl, Tab.at]

theorem tab_H (g : Tab Root Z n) (m : Msg) (s : SimSt Dg St Root n)
    (c : (GSpec Msg Dg Root Z n).QueryCache) {z}
    (hz : z ∈ support ((tabImpl D g (.inr (.inl m))).run (s, c))) :
    (z.1, z.2.2) ∈ support (roStep (hs := GSpec Msg Dg Root Z n) (.inl m) c) ∧
      z.2.1 = if m = D.label then { s with x0 := some (D.init z.1), iv := some z.1 } else s := by
  rw [tabImpl, foldWith_run] at hz
  simp only [simImpl, StateT.run_mk, simulateQ_bind, StateT.run_bind, simulateQ_pure,
    StateT.run_pure, tabOuter_hP, support_map, Set.mem_image, mem_support_bind_iff,
    support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨_, ⟨v, hv, rfl⟩, rfl⟩ := hz
  exact ⟨hv, rfl⟩

theorem tab_F (g : Tab Root Z n) (x : St) (s : SimSt Dg St Root n)
    (c : (GSpec Msg Dg Root Z n).QueryCache) (hc : GFree c) {z}
    (hz : z ∈ support ((tabImpl D g (.inr (.inr x))).run (s, c))) :
    (s.answer x = some z.1 ∧ z.2 = (s, c)) ∨
      (s.answer x = none ∧ z.2 = (s.record D x z.1 (progLbl D s x), c) ∧
        ∀ r j, progLbl D s x = some (r, j) → ∃ w, z.1 = D.build (g.at r j, w)) := by
  rw [tabImpl, foldWith_run] at hz
  simp only [simImpl, StateT.run_mk] at hz
  rcases ha : s.answer x with _ | y
  · simp only [ha, simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure,
      support_map, Set.mem_image, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨_, ⟨v, hv, rfl⟩, rfl⟩ := hz
    right
    unfold freshAns at hv
    unfold progLbl
    split at hv
    · next r j hrj =>
      simp only [hrj]
      split_ifs at hv ⊢ with hu
      · simp [simulateQ_map, simulateQ_eagerImpl_liftM] at hv
        obtain ⟨y, rfl⟩ := hv
        simp
      · simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure,
          tabOuter_gaP, simulateQ_eagerImpl_liftM, pure_bind, support_bind, support_map,
          Set.mem_iUnion, Set.mem_image, support_pure, Set.mem_singleton_iff] at hv
        obtain ⟨_, ⟨w, -, rfl⟩, rfl⟩ := hv
        refine ⟨trivial, rfl, ?_⟩
        intro r' j' h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨w, by simp [hc (r, j)]⟩
    · next hrj =>
      simp only [hrj]
      simp [simulateQ_map, simulateQ_eagerImpl_liftM] at hv
      obtain ⟨y, rfl⟩ := hv
      simp
  · simp only [ha, simulateQ_pure, StateT.run_pure, support_map, Set.mem_image, support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨_, rfl, rfl⟩ := hz
    exact Or.inl ⟨rfl, rfl⟩

end Common.SeedDuplex
end

@[expose] public section

/-!
## The simulator's invariant

Without collision, the simulator's records describe the derivations: every programmed answer
carries its challenge (`Inv`), and every branch of a programmed first answer is either answered
with its challenge or would be programmed with it (`NextOK`). A fresh step without collision keeps
this (`inv_record`).
-/

set_option linter.unusedSectionVars false

open OracleComp OracleSpec
open Common
open Common.Duplex (GSpec hP gaP)

namespace Common.SeedDuplex

variable {Msg Dg St Root Z W Cp : Type} {n : ℕ}
  [DecidableEq Msg] [DecidableEq St] [DecidableEq Root] [DecidableEq Cp]
  (D : DuplexSpec Msg Dg St Root Z W Cp n)

/-! ## The records after a step -/

theorem answer_record (s : SimSt Dg St Root n) (x y : St) (lbl : Option (Root × Fin n)) (x' : St) :
    (s.record D x y lbl).answer x' = if x' = x then some y else s.answer x' := by
  by_cases h : x' = x
  · subst h; simp [SimSt.answer, SimSt.record]
  · simp only [SimSt.answer, SimSt.record, h, ↓reduceIte]
    rw [List.find?_cons_of_neg (by simpa [eq_comm] using h)]

theorem log_record (s : SimSt Dg St Root n) (x y : St) (lbl : Option (Root × Fin n)) :
    (s.record D x y lbl).log = (x, y, lbl) :: s.log := rfl

theorem iv_record (s : SimSt Dg St Root n) (x y : St) (lbl : Option (Root × Fin n)) :
    (s.record D x y lbl).iv = s.iv := rfl

theorem mem_children {r : Root} {y : St} {p : St × (Root × Fin n)} :
    p ∈ children D r y ↔ ∃ k : Fin n, k.val ≠ 0 ∧ p = (D.next k y, (r, k)) := by
  simp only [children, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq]
  exact ⟨fun ⟨k, hk, h⟩ ↦ ⟨k, hk, h.symm⟩, fun ⟨k, hk, h⟩ ↦ ⟨k, hk, h.symm⟩⟩

theorem lab_record (s : SimSt Dg St Root n) (x y : St) (lbl : Option (Root × Fin n)) :
    (s.record D x y lbl).lab = s.lab ∨
      ∃ r j, lbl = some (r, j) ∧ j.val = 0 ∧ (s.record D x y lbl).lab = children D r y ++ s.lab := by
  rcases lbl with _ | ⟨r, j⟩
  · exact Or.inl rfl
  · by_cases hj : j.val = 0
    · exact Or.inr ⟨r, j, rfl, hj, by simp [SimSt.record, hj]⟩
    · exact Or.inl (by simp [SimSt.record, hj])

/-- A branch of a programmed first answer is registered with its challenge. -/
theorem labOf_record_branch (s : SimSt Dg St Root n) (x y : St) (r : Root) (j k : Fin n)
    (hj : j.val = 0) (hk : k.val ≠ 0) :
    (s.record D x y (some (r, j))).labOf (D.next k y) = some (r, k) := by
  have e : (s.record D x y (some (r, j))).lab = children D r y ++ s.lab := by
    simp [SimSt.record, hj]
  have hmem : (D.next k y, (r, k)) ∈ children D r y := (mem_children D).mpr ⟨k, hk, rfl⟩
  simp only [SimSt.labOf, e, List.find?_append]
  obtain ⟨p, hp⟩ : ∃ p, (children D r y).find? (fun p ↦ decide (p.1 = D.next k y)) = some p :=
    Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨_, hmem, by simp⟩)
  obtain ⟨k', hk', rfl⟩ := (mem_children D).mp (List.mem_of_find?_eq_some hp)
  have h1 := List.find?_some hp
  simp only [decide_eq_true_eq] at h1
  rw [D.next_inj k' k y hk' hk h1] at hp
  rw [hp]
  rfl

/-- Away from the branches of the answer `y`, a step keeps the registered challenges. -/
theorem labOf_record_ne (s : SimSt Dg St Root n) (x y : St) (P : Option (Root × Fin n)) {x' : St}
    (hne : ∀ k : Fin n, x' ≠ D.next k y) : (s.record D x y P).labOf x' = s.labOf x' := by
  rcases lab_record D s x y P with h | ⟨r, j, -, -, h⟩
  · simp only [SimSt.labOf, h]
  · simp only [SimSt.labOf, h, List.find?_append]
    have hnone : (children D r y).find? (fun p ↦ decide (p.1 = x')) = none := by
      rw [List.find?_eq_none]
      intro p hp hpx
      obtain ⟨k, -, rfl⟩ := (mem_children D).mp hp
      exact hne k (of_decide_eq_true hpx).symm
    rw [hnone]
    rfl

theorem mem_forb_of_key {s : SimSt Dg St Root n} {e} (he : e ∈ s.log) :
    D.cap e.1 ∈ forb D s := by
  simp only [forb, List.mem_toFinset, List.mem_append, List.mem_map]
  exact Or.inl (Or.inl ⟨e, he, rfl⟩)

theorem mem_forb_of_val {s : SimSt Dg St Root n} {e} (he : e ∈ s.log) :
    D.cap e.2.1 ∈ forb D s := by
  simp only [forb, List.mem_toFinset, List.mem_append, List.mem_map]
  exact Or.inl (Or.inr ⟨e, he, rfl⟩)

theorem mem_forb_of_x0 {s : SimSt Dg St Root n} {x0} (h : s.x0 = some x0) :
    D.cap x0 ∈ forb D s := by
  simp [forb, h]

theorem answer_eq_some {s : SimSt Dg St Root n} {x y : St} (h : s.answer x = some y) :
    ∃ e ∈ s.log, e.1 = x ∧ e.2.1 = y := by
  simp only [SimSt.answer, Option.map_eq_some_iff] at h
  obtain ⟨e, he, rfl⟩ := h
  exact ⟨e, List.mem_of_find?_eq_some he, by simpa using List.find?_some he, rfl⟩

theorem answer_eq_none {s : SimSt Dg St Root n} {x : St} (h : s.answer x = none) :
    ∀ e ∈ s.log, e.1 ≠ x := by
  simp only [SimSt.answer, Option.map_eq_none_iff, List.find?_eq_none] at h
  exact fun e he hx ↦ h e he (by simpa using hx)

theorem cap_first' (r : Root) (d : Dg) : D.cap (D.first r d) = D.cap (D.init d) := D.cap_first r d

theorem cap_next' (j : Fin n) (y : St) : D.cap (D.next j y) = D.cap y := D.cap_next j y

theorem out_build (z : Z) (w : W) : D.out (D.build (z, w)) = z := by
  simp [DuplexSpec.out]

/-! ## The invariant -/

/-- A branch state is answered with its challenge, or would be programmed with it. -/
def NextOK (s : SimSt Dg St Root n) (x : St) (L : Root × Fin n) : Prop :=
  (s.answer x = none → efflab D s x = some L) ∧ ∀ e ∈ s.log, e.1 = x → e.2.2 = some L

/-- **The simulator's invariant** for the label's hash `iv` and the table `g`. -/
structure Inv (g : Tab Root Z n) (iv : Dg) (s : SimSt Dg St Root n) : Prop where
  x0 : s.x0 = some (D.init iv)
  nodup : (s.log.map (·.1)).Nodup
  ivEq : s.iv = some iv
  out : ∀ e ∈ s.log, ∀ r j, e.2.2 = some (r, j) → D.out e.2.1 = g.at r j
  place : ∀ e ∈ s.log, ∀ r (j : Fin n), e.2.2 = some (r, j) →
    (j.val = 0 → e.1 = D.first r iv) ∧
    (j.val ≠ 0 → ∃ e' ∈ s.log, e'.2.2 = some (r, ⟨0, D.n_pos⟩) ∧ e.1 = D.next j e'.2.1)
  lab : ∀ p ∈ s.lab, p.2.2.val ≠ 0 ∧
    ∃ e' ∈ s.log, e'.2.2 = some (p.2.1, ⟨0, D.n_pos⟩) ∧ p.1 = D.next p.2.2 e'.2.1
  nxt : ∀ e ∈ s.log, ∀ r, e.2.2 = some (r, ⟨0, D.n_pos⟩) → ∀ j : Fin n, j.val ≠ 0 →
    NextOK D s (D.next j e.2.1) (r, j)
  fst : ∀ r, NextOK D s (D.first r iv) (r, ⟨0, D.n_pos⟩)
  uniq : ∀ e ∈ s.log, ∀ e' ∈ s.log, e.2.2 = e'.2.2 → e.2.2 ≠ none → e = e'

variable {D}

theorem answer_ne_none_of_mem {s : SimSt Dg St Root n} {e} (he : e ∈ s.log) :
    s.answer e.1 ≠ none := fun h ↦ answer_eq_none h e he rfl

theorem mem_used_iff {s : SimSt Dg St Root n} {L : Root × Fin n} :
    L ∈ s.used ↔ ∃ e ∈ s.log, e.2.2 = some L := by
  simp [SimSt.used, List.mem_filterMap]

/-- A used first challenge: its state is answered. -/
theorem Inv.used_zero {g : Tab Root Z n} {iv : Dg} {s : SimSt Dg St Root n} (hI : Inv D g iv s)
    (r : Root) (hu : (r, ⟨0, D.n_pos⟩) ∈ s.used) :
    s.answer (D.first r iv) ≠ none := by
  obtain ⟨e, he, hl⟩ := mem_used_iff.mp hu
  have hx := (hI.place e he r _ hl).1 rfl
  rw [← hx]
  exact answer_ne_none_of_mem he

/-- A used branch challenge: its state is answered. -/
theorem Inv.used_branch {g : Tab Root Z n} {iv : Dg} {s : SimSt Dg St Root n} (hI : Inv D g iv s)
    {e} (he : e ∈ s.log) {r : Root} (hl : e.2.2 = some (r, ⟨0, D.n_pos⟩)) {j : Fin n}
    (hj : j.val ≠ 0) (hu : (r, j) ∈ s.used) : s.answer (D.next j e.2.1) ≠ none := by
  obtain ⟨e'', he'', hl''⟩ := mem_used_iff.mp hu
  obtain ⟨e', he', hl', hx⟩ := (hI.place e'' he'' r _ hl'').2 hj
  have : e' = e := hI.uniq e' he' e he (by rw [hl', hl]) (by simp [hl'])
  subst this
  rw [← hx]
  exact answer_ne_none_of_mem he''

theorem progLbl_of {s : SimSt Dg St Root n} {x : St} {L : Root × Fin n}
    (h : efflab D s x = some L) (hu : L ∉ s.used) : progLbl D s x = some L := by
  simp [progLbl, h, hu]

/-! ## A fresh step without collision keeps the invariant -/

section Step

variable {g : Tab Root Z n} {iv : Dg} {s : SimSt Dg St Root n} {x y : St}

theorem not_mem_insert_forb (hcol : D.cap y ∉ insert (D.cap x) (forb D s)) :
    D.cap y ≠ D.cap x ∧ (∀ e ∈ s.log, D.cap y ≠ D.cap e.1) ∧
      (∀ e ∈ s.log, D.cap y ≠ D.cap e.2.1) ∧ (∀ x0, s.x0 = some x0 → D.cap y ≠ D.cap x0) := by
  simp only [Finset.mem_insert, not_or] at hcol
  refine ⟨hcol.1, fun e he h ↦ hcol.2 (h ▸ mem_forb_of_key D he),
    fun e he h ↦ hcol.2 (h ▸ mem_forb_of_val D he), fun x0 h0 h ↦ hcol.2 (h ▸ mem_forb_of_x0 D h0)⟩

/-- A state whose capacity is that of the fresh answer is not answered. -/
theorem answer_of_cap (hk : ∀ e ∈ s.log, D.cap y ≠ D.cap e.1) {x' : St}
    (hx' : D.cap x' = D.cap y) : s.answer x' = none := by
  simp only [SimSt.answer, Option.map_eq_none_iff, List.find?_eq_none, decide_eq_true_eq]
  intro e he hex
  exact hk e he (hex ▸ hx').symm

theorem efflab_record_of (P : Option (Root × Fin n)) {x' : St}
    (hl : (s.record D x y P).labOf x' = s.labOf x') :
    efflab D (s.record D x y P) x' = efflab D s x' := by
  simp only [efflab, iv_record, hl]

theorem efflab_spec {r : Root} {j : Fin n} (h : efflab D s x = some (r, j)) :
    (∃ d, s.iv = some d ∧ D.first r d = x ∧ j.val = 0) ∨
      (∃ p ∈ s.lab, p.1 = x ∧ p.2 = (r, j)) := by
  unfold efflab at h
  have hlab : s.labOf x = some (r, j) → ∃ p ∈ s.lab, p.1 = x ∧ p.2 = (r, j) := fun hl ↦ by
    simp only [SimSt.labOf, Option.map_eq_some_iff] at hl
    obtain ⟨p, hp, hpe⟩ := hl
    exact ⟨p, List.mem_of_find?_eq_some hp, by simpa using List.find?_some hp, hpe⟩
  rcases hiv : s.iv with _ | d
  · simp only [hiv] at h
    exact Or.inr (hlab h)
  · simp only [hiv] at h
    rcases hd : D.dec d x with _ | r'
    · simp only [hd] at h
      exact Or.inr (hlab h)
    · simp only [hd, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inl ⟨d, rfl, (D.dec_iff d x r').mp hd, rfl⟩

theorem progLbl_not_used {L : Root × Fin n} (h : progLbl D s x = some L) : L ∉ s.used := by
  unfold progLbl at h
  split at h
  · split_ifs at h with hu
    cases h; exact hu
  · cases h

theorem progLbl_efflab {L : Root × Fin n} (h : progLbl D s x = some L) :
    efflab D s x = some L := by
  unfold progLbl at h
  split at h
  · next L' hL' => split_ifs at h; cases h; exact hL'
  · cases h

/-- The branch states stay described after a step elsewhere. -/
theorem nextOK_record (hx : s.answer x = none) {x' : St} {L : Root × Fin n}
    (hok : NextOK D s x' L) (hne : ∀ k : Fin n, x' ≠ D.next k y)
    (hprog : x' = x → progLbl D s x = some L) :
    NextOK D (s.record D x y (progLbl D s x)) x' L := by
  by_cases hxx : x' = x
  · subst hxx
    refine ⟨fun h ↦ by simp [answer_record] at h, fun e he hk ↦ ?_⟩
    rcases List.mem_cons.mp he with rfl | he
    · exact hprog rfl
    · exact absurd hk (answer_eq_none hx e he)
  · refine ⟨fun ha ↦ ?_, fun e he hk ↦ ?_⟩
    · rw [answer_record, ite_neg' hxx] at ha
      rw [efflab_record_of _ (labOf_record_ne D s x y _ hne)]
      exact hok.1 ha
    · rcases List.mem_cons.mp he with rfl | he
      · exact absurd hk.symm hxx
      · exact hok.2 e he hk

/-- **A step without collision** keeps the invariant. -/
theorem inv_record (hI : Inv D g iv s) (hx : s.answer x = none)
    (hy : ∀ r j, progLbl D s x = some (r, j) → D.out y = g.at r j)
    (hcol : D.cap y ∉ insert (D.cap x) (forb D s)) :
    Inv D g iv (s.record D x y (progLbl D s x)) := by
  obtain ⟨hcx, hck, hcv, hc0⟩ := not_mem_insert_forb hcol
  have hsx0 := hI.x0
  -- a state with another capacity than `y`'s is no branch of `y`
  have hbr : ∀ {x' : St}, D.cap x' ≠ D.cap y → ∀ k : Fin n, x' ≠ D.next k y :=
    fun h k h' ↦ h (by rw [h', cap_next'])
  constructor
  · exact hsx0
  · simp only [log_record, List.map_cons, List.nodup_cons]
    exact ⟨fun h ↦ by
      obtain ⟨e, he, hex⟩ := List.mem_map.mp h
      exact answer_eq_none hx e he hex, hI.nodup⟩
  · exact hI.ivEq
  · intro e he r j hl
    rcases List.mem_cons.mp he with rfl | he
    · exact hy r j hl
    · exact hI.out e he r j hl
  · intro e he r j hl
    rcases List.mem_cons.mp he with rfl | he
    · -- the new entry: its challenge came from `efflab`
      simp only at hl
      have hL : efflab D s x = some (r, j) := progLbl_efflab hl
      rcases efflab_spec hL with ⟨d, hd, hfd, hj⟩ | ⟨p, hp, hpx, hpl⟩
      · rw [hI.ivEq] at hd
        cases hd
        exact ⟨fun _ ↦ hfd.symm, fun hj' ↦ absurd hj hj'⟩
      · obtain ⟨hp0, e', he', hl', hx'⟩ := hI.lab p hp
        rw [hpl] at hp0 hl' hx'
        refine ⟨fun hj ↦ absurd hj hp0, fun _ ↦ ?_⟩
        exact ⟨e', List.mem_cons_of_mem _ he', hl', hpx ▸ hx'⟩
    · obtain ⟨h1, h2⟩ := hI.place e he r j hl
      exact ⟨h1, fun hj ↦ by
        obtain ⟨e', he', hl', hx'⟩ := h2 hj
        exact ⟨e', List.mem_cons_of_mem _ he', hl', hx'⟩⟩
  · intro p hp
    have hold : p ∈ s.lab → p.2.2.val ≠ 0 ∧ ∃ e' ∈ (s.record D x y (progLbl D s x)).log,
        e'.2.2 = some (p.2.1, ⟨0, D.n_pos⟩) ∧ p.1 = D.next p.2.2 e'.2.1 := fun hp ↦ by
      obtain ⟨h0, e', he', hl', hx'⟩ := hI.lab p hp
      exact ⟨h0, e', List.mem_cons_of_mem _ he', hl', hx'⟩
    rcases lab_record D s x y (progLbl D s x) with h | ⟨r0, j0, hP, hj0, h⟩
    · rw [h] at hp
      exact hold hp
    · rw [h] at hp
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨k, hk, rfl⟩ := (mem_children D).mp hp
        have hj0' : j0 = ⟨0, D.n_pos⟩ := Fin.ext hj0
        refine ⟨hk, (x, y, progLbl D s x), List.mem_cons_self, ?_, rfl⟩
        rw [hP, hj0']
      · exact hold hp
  · intro e he r hl j hj
    rcases List.mem_cons.mp he with rfl | he
    · simp only at hl ⊢
      have hny : D.next j y ≠ x := fun h' ↦ hcx (by rw [← cap_next' D j y, h'])
      have hans : s.answer (D.next j y) = none := answer_of_cap hck (cap_next' D j y)
      have hans' : (s.record D x y (progLbl D s x)).answer (D.next j y) = none := by
        rw [answer_record, ite_neg' hny, hans]
      refine ⟨fun _ ↦ ?_, fun e2 he2 hk ↦ absurd hans'
        (by rw [← hk]; exact answer_ne_none_of_mem he2)⟩
      have hd : D.dec iv (D.next j y) = none := by
        rcases hdd : D.dec iv (D.next j y) with _ | r'
        · rfl
        · have := (D.dec_iff _ _ _).mp hdd
          exact absurd (by rw [← cap_next' D j y, ← this, cap_first']) (hc0 _ hsx0)
      unfold efflab
      rw [iv_record, hI.ivEq]
      simp only [hd]
      rw [hl, labOf_record_branch D s x y r _ j rfl hj]
    · have hok := hI.nxt e he r hl j hj
      have hus : (r, j) ∈ s.used → s.answer (D.next j e.2.1) ≠ none := hI.used_branch he hl hj
      exact nextOK_record hx hok
        (hbr (fun h' ↦ hcv e he (by rw [← h', cap_next'])))
        (fun hxx ↦ by
          subst hxx
          exact progLbl_of (hok.1 hx) (fun hu ↦ hus hu hx))
  · intro r
    exact nextOK_record hx (hI.fst r)
      (hbr (fun h' ↦ hc0 _ hsx0 (by rw [← h', cap_first'])))
      (fun hxx ↦ by
        subst hxx
        exact progLbl_of ((hI.fst r).1 hx) (fun hu ↦ hI.used_zero r hu hx))
  · intro e he e' he' hll hn
    rcases List.mem_cons.mp he with rfl | he <;> rcases List.mem_cons.mp he' with rfl | he'
    · rfl
    · exfalso
      obtain ⟨L, hL⟩ := Option.ne_none_iff_exists'.mp hn
      exact progLbl_not_used (hL ▸ rfl : progLbl D s x = some L)
        (mem_used_iff.mpr ⟨e', he', hll ▸ hL⟩)
    · exfalso
      obtain ⟨L, hL⟩ := Option.ne_none_iff_exists'.mp hn
      exact progLbl_not_used (hll.symm.trans hL : progLbl D s x = some L)
        (mem_used_iff.mpr ⟨e, he, hL⟩)
    · exact hI.uniq e he e' he' hll hn

end Step

end Common.SeedDuplex

namespace Common.SeedDuplex

variable {Msg Dg St Root Z W Cp : Type} {n : ℕ}
  [DecidableEq Msg] [DecidableEq St] [DecidableEq Root] [DecidableEq Cp]
  [SampleableType Dg] [SampleableType St] [SampleableType Z] [SampleableType W]
  [Fintype St] [Fintype Z] [Fintype W] [Fintype Root] [Nonempty Z]
  {D : DuplexSpec Msg Dg St Root Z W Cp n}

/-! ## The steps of the table world -/

/-- The table world's state is good: the invariant, a cache without challenges, the label's
hash cached. -/
structure Good (D : DuplexSpec Msg Dg St Root Z W Cp n) (g : Tab Root Z n) (iv : Dg)
    (sc : SimSt Dg St Root n × (GSpec Msg Dg Root Z n).QueryCache) : Prop where
  inv : Inv D g iv sc.1
  gfree : GFree sc.2
  label : sc.2 (.inl D.label) = some iv

theorem bad_record (s : SimSt Dg St Root n) (x y : St) (lbl : Option (Root × Fin n)) :
    (s.record D x y lbl).bad = (s.bad || decide (D.cap y ∈ insert (D.cap x) (forb D s))) := rfl

theorem tab_bad_mono (g : Tab Root Z n) (t : (Rom2 Msg Dg St).Domain) (s : SimSt Dg St Root n)
    (c : (GSpec Msg Dg Root Z n).QueryCache) (hc : GFree c) (hs : s.bad = true) {z}
    (hz : z ∈ support ((tabImpl D g t).run (s, c))) : z.2.1.bad = true := by
  rcases t with k | m | x
  · rw [tab_coin D g k s c hz]; exact hs
  · obtain ⟨-, h⟩ := tab_H D g m s c hz
    rw [h]; split_ifs <;> exact hs
  · rcases tab_F D g x s c hc hz with ⟨-, h⟩ | ⟨-, h, -⟩
    · rw [h]; exact hs
    · rw [h]; simp [bad_record, hs]

theorem record_x0_self (s : SimSt Dg St Root n) {x0 : St} {d : Dg} (h : s.x0 = some x0)
    (h' : s.iv = some d) : ({ s with x0 := some x0, iv := some d } : SimSt Dg St Root n) = s := by
  cases s; simp_all

/-- **A step without collision keeps the table world good.** -/
theorem good_step (g : Tab Root Z n) (iv : Dg) (t : (Rom2 Msg Dg St).Domain)
    (sc : SimSt Dg St Root n × (GSpec Msg Dg Root Z n).QueryCache) (hG : Good D g iv sc)
    {z} (hz : z ∈ support ((tabImpl D g t).run sc)) (hb : z.2.1.bad = false) :
    Good D g iv z.2 := by
  obtain ⟨s, c⟩ := sc
  rcases t with k | m | x
  · rw [tab_coin D g k s c hz]; exact hG
  · obtain ⟨hv, h⟩ := tab_H D g m s c hz
    have hc : (z.1, z.2.2) ∈ support (roStep (hs := GSpec Msg Dg Root Z n) (.inl m) c) := hv
    have hz2 : z.2.2 = c ∨ ∃ u, z.2.2 = c.cacheQuery (.inl m) u ∧ c (.inl m) = none := by
      rcases hcm : c (.inl m) with _ | u
      · rw [roStep_of_none hcm] at hc
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hc
        obtain ⟨u, -, hu⟩ := hc
        exact Or.inr ⟨u, (Prod.mk.inj hu).2, rfl⟩
      · rw [roStep_of_some hcm] at hc
        simp only [support_pure, Set.mem_singleton_iff] at hc
        exact Or.inl (Prod.mk.inj hc).2
    have hs : z.2.1 = s := by
      rw [h]
      split_ifs with hm
      · subst hm
        rw [roStep_of_some hG.label] at hc
        simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hc
        rw [hc.1]
        exact record_x0_self s hG.inv.x0 hG.inv.ivEq
      · rfl
    refine ⟨hs ▸ hG.inv, ?_, ?_⟩
    · rcases hz2 with h2 | ⟨u, h2, -⟩
      · rw [h2]; exact hG.gfree
      · intro d; rw [h2, QueryCache.cacheQuery_of_ne _ _ (by simp)]; exact hG.gfree d
    · rcases hz2 with h2 | ⟨u, h2, hn⟩
      · rw [h2]; exact hG.label
      · rw [h2]
        by_cases hm : m = D.label
        · subst hm; rw [hG.label] at hn; cases hn
        · rw [QueryCache.cacheQuery_of_ne _ _ (by simpa [eq_comm] using hm)]; exact hG.label
  · rcases tab_F D g x s c hG.gfree hz with ⟨-, h⟩ | ⟨hx, h, hy⟩
    · rw [h]; exact hG
    · rw [h] at hb ⊢
      have hcol : D.cap z.1 ∉ insert (D.cap x) (forb D s) := by
        intro hm
        simp [bad_record, hm] at hb
      refine ⟨inv_record hG.inv hx (fun r j hl ↦ ?_) hcol, hG.gfree, hG.label⟩
      obtain ⟨w, hw⟩ := hy r j hl
      rw [hw, out_build]

end Common.SeedDuplex
end

@[expose] public section

/-!
## Without collision, the derived challenges are the table's

From a good state of the table world, running the challenge derivation `chalP` over the
simulator ends, unless a collision occurs, with the table's challenges of the root, the cache
unchanged (`chal_ok`): the first state and every branch are answered, or programmed, with its challenge.
-/

set_option linter.unusedSectionVars false

open OracleComp OracleSpec
open Common
open Common.Duplex (GSpec hP gaP)

namespace Common.SeedDuplex

variable {Msg Dg St Root Z W Cp : Type} {n : ℕ}
  [DecidableEq Msg] [DecidableEq St] [DecidableEq Root] [DecidableEq Cp]
  [SampleableType Dg] [SampleableType St] [SampleableType Z] [SampleableType W]
  [Fintype St] [Fintype Z] [Fintype W] [Fintype Root] [Nonempty Z]
  {D : DuplexSpec Msg Dg St Root Z W Cp n}

theorem gfree_step (g : Tab Root Z n) (t : (Rom2 Msg Dg St).Domain)
    (sc : SimSt Dg St Root n × (GSpec Msg Dg Root Z n).QueryCache) (hc : GFree sc.2) {z}
    (hz : z ∈ support ((tabImpl D g t).run sc)) : GFree z.2.2 := by
  obtain ⟨s, c⟩ := sc
  rcases t with k | m | x
  · rw [tab_coin D g k s c hz]; exact hc
  · obtain ⟨hv, -⟩ := tab_H D g m s c hz
    rcases hcm : c (.inl m) with _ | u
    · rw [roStep_of_none hcm] at hv
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hv
      obtain ⟨u, -, hu⟩ := hv
      intro d
      rw [(Prod.mk.inj hu).2, QueryCache.cacheQuery_of_ne _ _ (by simp)]
      exact hc d
    · rw [roStep_of_some hcm] at hv
      simp only [support_pure, Set.mem_singleton_iff] at hv
      rw [(Prod.mk.inj hv).2]; exact hc
  · rcases tab_F D g x s c hc hz with ⟨-, h⟩ | ⟨-, h, -⟩ <;> rw [h] <;> exact hc

/-- Along a run of the table world, a collision stays recorded. -/
theorem tab_run_bad {α : Type} (g : Tab Root Z n) (X : OracleComp (Rom2 Msg Dg St) α)
    (sc : SimSt Dg St Root n × (GSpec Msg Dg Root Z n).QueryCache) (hc : GFree sc.2)
    (hb : sc.1.bad = true) {z} (hz : z ∈ support ((simulateQ (tabImpl D g) X).run sc)) :
    z.2.1.bad = true :=
  (simulateQ_run_preserves_inv_of_query (tabImpl D g) (fun sc ↦ GFree sc.2 ∧ sc.1.bad = true)
    (fun t sc h _ hz ↦ ⟨gfree_step g t sc h.1 hz, tab_bad_mono g t sc.1 sc.2 h.1 h.2 hz⟩)
    X _ ⟨hc, hb⟩ z hz).2

/-- A step at a state described by the invariant: its answer carries the challenge `L`. -/
theorem fstep_label (g : Tab Root Z n) (iv : Dg) (x : St) (L : Root × Fin n)
    (s : SimSt Dg St Root n) (c : (GSpec Msg Dg Root Z n).QueryCache) (hG : Good D g iv (s, c))
    (hok : NextOK D s x L) (hfp : s.answer x = none → progLbl D s x = some L) {z}
    (hz : z ∈ support ((tabImpl D g (.inr (.inr x))).run (s, c))) (hb : z.2.1.bad = false) :
    Good D g iv z.2 ∧ z.2.2 = c ∧ ∃ e ∈ z.2.1.log, e.2.1 = z.1 ∧ e.2.2 = some L := by
  have hG' := good_step g iv _ _ hG hz hb
  refine ⟨hG', ?_⟩
  rcases tab_F D g x s c hG.gfree hz with ⟨ha, h⟩ | ⟨ha, h, -⟩
  · rw [h]
    obtain ⟨e, he, hk, hv⟩ := answer_eq_some ha
    exact ⟨rfl, e, he, hv, hok.2 e he hk⟩
  · rw [h]
    refine ⟨rfl, (x, z.1, progLbl D s x), List.mem_cons_self, rfl, hfp ha⟩

theorem run_fQ_bind {β : Type} (g : Tab Root Z n) (x : St)
    (f : St → OracleComp (Rom2 Msg Dg St) β)
    (sc : SimSt Dg St Root n × (GSpec Msg Dg Root Z n).QueryCache) :
    (simulateQ (tabImpl D g) (fQ (Dg := Dg) x >>= f)).run sc =
      (tabImpl D g (.inr (.inr x))).run sc >>= fun w ↦ (simulateQ (tabImpl D g) (f w.1)).run w.2 := by
  rw [simulateQ_bind, StateT.run_bind,
    show simulateQ (tabImpl D g) (fQ (Dg := Dg) x) = tabImpl D g (.inr (.inr x)) from
      simulateQ_spec_query _ _]
  rfl

/-- A call of `F` keeps the log's entries. -/
theorem log_mono_F (g : Tab Root Z n) (x : St) (s : SimSt Dg St Root n)
    (c : (GSpec Msg Dg Root Z n).QueryCache) (hc : GFree c) {z}
    (hz : z ∈ support ((tabImpl D g (.inr (.inr x))).run (s, c))) {e} (he : e ∈ s.log) :
    e ∈ z.2.1.log := by
  rcases tab_F D g x s c hc hz with ⟨-, h⟩ | ⟨-, h, -⟩
  · rw [h]; exact he
  · rw [h, log_record]; exact List.mem_cons_of_mem _ he

/-- **The branches of a root** are the table's challenges. -/
theorem branches_ok (g : Tab Root Z n) (iv : Dg) (r : Root) (e₀ : St × St × Option (Root × Fin n))
    (hl : e₀.2.2 = some (r, ⟨0, D.n_pos⟩)) :
    ∀ (js : List (Fin n)) (_ : ∀ j ∈ js, j.val ≠ 0) (s : SimSt Dg St Root n)
      (c : (GSpec Msg Dg Root Z n).QueryCache), Good D g iv (s, c) → e₀ ∈ s.log →
      ∀ z ∈ support ((simulateQ (tabImpl D g) (branchesP D e₀.2.1 js)).run (s, c)),
        z.2.1.bad = false → z.2.2 = c ∧ z.1 = js.map (g.at r) := by
  intro js
  induction js with
  | nil =>
    intro _ s c _ _ z hz _
    simp only [branchesP, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨rfl, rfl⟩
  | cons j js ih =>
    intro hjs s c hG he₀ z hz hb
    have hj := hjs j List.mem_cons_self
    rw [branchesP, run_fQ_bind] at hz
    simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff, simulateQ_pure,
      StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := hz
    have hb₁ : w₁.2.1.bad = false := by
      cases h : w₁.2.1.bad
      · rfl
      · exfalso
        have := tab_run_bad g _ w₁.2 (gfree_step g _ _ hG.gfree hw₁) h hw₂
        simp_all
    have hok := hG.inv.nxt e₀ he₀ r hl j hj
    obtain ⟨hG₁, hc₁, e₁, he₁, he₁y, he₁l⟩ := fstep_label g iv _ _ s c hG hok
      (fun ha ↦ progLbl_of (hok.1 ha) (fun hu ↦ hG.inv.used_branch he₀ hl hj hu ha)) hw₁ hb₁
    obtain ⟨hc₂, hz₂⟩ := ih (fun j' hj' ↦ hjs j' (List.mem_cons_of_mem _ hj')) w₁.2.1 w₁.2.2 hG₁
      (log_mono_F g _ s c hG.gfree hw₁ he₀) w₂ hw₂ hb
    refine ⟨hc₂.trans hc₁, ?_⟩
    simp only [List.map_cons, hz₂]
    rw [← he₁y, hG₁.inv.out e₁ he₁ r j he₁l]

theorem branchIdx_length : (branchIdx n).length = n - 1 := by
  simp [branchIdx]

theorem branchIdx_getElem (i : ℕ) (hi : i < (branchIdx n).length) :
    (branchIdx n)[i] = ⟨i + 1, by have := branchIdx_length (n := n); omega⟩ := by
  simp [branchIdx]

theorem branchIdx_ne_zero : ∀ j ∈ branchIdx n, j.val ≠ 0 := by
  intro j hj
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hj
  rw [branchIdx_getElem]
  exact Nat.succ_ne_zero i

theorem run_hQ_bind {β : Type} (g : Tab Root Z n) (m : Msg)
    (f : Dg → OracleComp (Rom2 Msg Dg St) β)
    (sc : SimSt Dg St Root n × (GSpec Msg Dg Root Z n).QueryCache) :
    (simulateQ (tabImpl D g) (hQ (St := St) m >>= f)).run sc =
      (tabImpl D g (.inr (.inl m))).run sc >>= fun w ↦ (simulateQ (tabImpl D g) (f w.1)).run w.2 := by
  rw [simulateQ_bind, StateT.run_bind,
    show simulateQ (tabImpl D g) (hQ (St := St) m) = tabImpl D g (.inr (.inl m)) from
      simulateQ_spec_query _ _]
  rfl

/-- **Without collision, the derived challenges of a root are the table's**, and the cache is
unchanged. -/
theorem chal_ok (g : Tab Root Z n) (iv : Dg) (r : Root) (s : SimSt Dg St Root n)
    (c : (GSpec Msg Dg Root Z n).QueryCache) (hG : Good D g iv (s, c))
    {z} (hz : z ∈ support ((simulateQ (tabImpl D g) (chalP D r)).run (s, c)))
    (hb : z.2.1.bad = false) :
    z.2.2 = c ∧ ∃ _ : z.1.length = n, ∀ i (hi : i < z.1.length), z.1[i] = g.at r ⟨i, by omega⟩ := by
  unfold chalP at hz
  rw [run_hQ_bind] at hz
  simp only [mem_support_bind_iff] at hz
  obtain ⟨w₀, hw₀, hz⟩ := hz
  obtain ⟨hv₀, hs₀⟩ := tab_H D g D.label s c hw₀
  rw [roStep_of_some hG.label] at hv₀
  simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hv₀
  obtain ⟨hiv, hc₀⟩ := hv₀
  rw [ite_pos' rfl, hiv, record_x0_self s hG.inv.x0 hG.inv.ivEq] at hs₀
  have hw₀2 : w₀.2 = (s, c) := Prod.ext hs₀ hc₀
  rw [hiv, hw₀2, run_fQ_bind] at hz
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff, simulateQ_pure,
    StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨w₂, hw₂, w₃, hw₃, rfl⟩ := hz
  -- no collision along the way
  have hb₃ : w₃.2.1.bad = false := hb
  have hb₂ : w₂.2.1.bad = false := by
    cases h : w₂.2.1.bad
    · rfl
    · exfalso
      have := tab_run_bad g _ w₂.2 (gfree_step g _ _ hG.gfree hw₂) h hw₃
      simp_all
  -- the first state
  have hok := hG.inv.fst r
  obtain ⟨hG₂, hc₂, e₂, he₂, he₂y, he₂l⟩ := fstep_label g iv _ _ s c hG hok
    (fun ha ↦ progLbl_of (hok.1 ha) (fun hu ↦ hG.inv.used_zero r hu ha)) hw₂ hb₂
  rw [← he₂y] at hw₃
  obtain ⟨hc₃, hz₃⟩ := branches_ok g iv r e₂ he₂l (branchIdx n) branchIdx_ne_zero w₂.2.1 w₂.2.2
    hG₂ he₂ w₃ hw₃ hb₃
  refine ⟨hc₃.trans hc₂, by simp [hz₃, branchIdx_length]; have := D.n_pos; omega, fun i hi ↦ ?_⟩
  cases i with
  | zero =>
    simp only [List.getElem_cons_zero]
    rw [← he₂y, hG₂.inv.out e₂ he₂ r _ he₂l]
  | succ i =>
    simp only [List.getElem_cons_succ]
    simp only [hz₃, List.getElem_map, branchIdx_getElem]

end Common.SeedDuplex
end

@[expose] public section

/-!
## The probability of a collision

A fresh answer of the simulator is uniform, or a fixed challenge with a uniform rest; its
capacity hits one of the at most `2 · #log + 2` capacities seen with probability at most that many
times `εc`, the largest probability of a capacity (`pr_fresh_cap_le`). Over a run with at most `N`
calls of `F`, a collision occurs with probability at most `N · (2N · εc)` (`prob_bad_le`).
-/

set_option linter.unusedSectionVars false

open OracleComp OracleSpec
open Common
open Common.Duplex (GSpec hP gaP)
open scoped ENNReal

namespace Common.SeedDuplex

variable {Msg Dg St Root Z W Cp : Type} {n : ℕ}
  [DecidableEq Msg] [DecidableEq St] [DecidableEq Root] [DecidableEq Cp]
  [SampleableType Dg] [SampleableType St] [SampleableType Z] [SampleableType W]
  [Fintype St] [Fintype Z] [Fintype W] [Fintype Root] [Nonempty Z]
  {D : DuplexSpec Msg Dg St Root Z W Cp n}

/-- The distribution of a fresh answer against the table `g`. -/
noncomputable def freshDist (D : DuplexSpec Msg Dg St Root Z W Cp n) (g : Tab Root Z n)
    (s : SimSt Dg St Root n) (x : St) : ProbComp St :=
  match progLbl D s x with
  | some (r, j) => (fun w ↦ D.build (g.at r j, w)) <$> ($ᵗ W : ProbComp W)
  | none => ($ᵗ St : ProbComp St)

theorem tab_F_run_fresh (g : Tab Root Z n) (x : St) (s : SimSt Dg St Root n)
    (c : (GSpec Msg Dg Root Z n).QueryCache) (hc : GFree c) (hx : s.answer x = none) :
    (tabImpl D g (.inr (.inr x))).run (s, c) =
      (fun y ↦ (y, (s.record D x y (progLbl D s x), c))) <$> freshDist D g s x := by
  rw [tabImpl, foldWith_run]
  simp only [simImpl, StateT.run_mk, hx, simulateQ_bind, StateT.run_bind, simulateQ_pure,
    StateT.run_pure]
  unfold freshAns freshDist progLbl
  split
  · next r j hrj =>
    simp only [hrj]
    split_ifs with hu
    · simp [simulateQ_eagerImpl_liftM, map_eq_bind_pure_comp]
    · simp only [map_eq_bind_pure_comp]
      simp
      rw [tabOuter_G_run]
      simp only [hc (r, j), Option.getD_none, pure_bind]
      rw [simulateQ_eagerImpl_liftM]
      simp [Functor.map_map]
  · next hrj =>
    simp only [hrj]
    simp [simulateQ_eagerImpl_liftM, map_eq_bind_pure_comp]

theorem pr_capW_mem_le {εc : ℝ≥0∞}
    (hcap : ∀ c, Pr{let w ← ($ᵗ W : ProbComp W)}[D.capW w = c] ≤ εc) (F : Finset Cp) :
    Pr{let w ← ($ᵗ W : ProbComp W)}[D.capW w ∈ F] ≤ F.card * εc := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a F ha ih =>
    calc Pr{let w ← ($ᵗ W : ProbComp W)}[D.capW w ∈ insert a F]
        = Pr{let w ← ($ᵗ W : ProbComp W)}[D.capW w = a ∨ D.capW w ∈ F] := by
          simp [Finset.mem_insert]
      _ ≤ εc + F.card * εc := (prEvent_or_le _ _ _).trans (add_le_add (hcap a) ih)
      _ = (insert a F).card * εc := by
          rw [Finset.card_insert_of_notMem ha]; push_cast; ring

/-- The capacity of a fresh answer hits a finite set with probability at most its size times
`εc`. -/
theorem pr_fresh_cap_le {εc : ℝ≥0∞}
    (hcap : ∀ c, Pr{let w ← ($ᵗ W : ProbComp W)}[D.capW w = c] ≤ εc) (g : Tab Root Z n)
    (s : SimSt Dg St Root n) (x : St) (F : Finset Cp) :
    Pr{let y ← freshDist D g s x}[D.cap y ∈ F] ≤ F.card * εc := by
  unfold freshDist
  split
  · rw [prEvent_map]
    simpa [Function.comp_def, DuplexSpec.cap] using pr_capW_mem_le hcap F
  · have h := (uniform_build D).prEvent_eq (fun y ↦ D.cap y ∈ F)
    rw [← h]
    simp only [prEvent_norm]
    have e : ∀ a w, D.cap (D.build (a, w)) = D.capW w := fun a w ↦ by simp [DuplexSpec.cap]
    simp only [e]
    rw [OracleComp.prEvent_bind_const]
    exact pr_capW_mem_le hcap F

/-- Calls of `F`, one each. -/
def fCalls : (Rom2 Msg Dg St).Domain → ℕ
  | .inr (.inr _) => 1
  | _ => 0

theorem card_forb_le (s : SimSt Dg St Root n) : (forb D s).card ≤ 2 * s.log.length + 1 := by
  unfold forb
  refine (List.toFinset_card_le _).trans ?_
  simp only [List.length_append, List.length_map]
  rcases s.x0 <;> simp <;> omega

/-- **The collision budget**: a run of the table world with at most `N` calls of `F` ends with
a collision with probability at most `N · (2N · εc)`. -/
theorem prob_bad_le {εc : ℝ≥0∞}
    (hcap : ∀ c, Pr{let w ← ($ᵗ W : ProbComp W)}[D.capW w = c] ≤ εc) (g : Tab Root Z n)
    {α : Type} (X : OracleComp (Rom2 Msg Dg St) α) (N : ℕ)
    (hX : QueryCostAtMost X (fCalls (Msg := Msg) (Dg := Dg) (St := St)) N) :
    Pr{let z ← (simulateQ (tabImpl D g) X).run
        ((SimSt.init : SimSt Dg St Root n), (∅ : (GSpec Msg Dg Root Z n).QueryCache))}[
        z.2.1.bad = true] ≤ N * (2 * N * εc) := by
  classical
  have h := prEvent_run_bad_le (tabImpl D g) (fun sc ↦ sc.1.bad = true) (fun sc ↦ GFree sc.2)
    fCalls (fun sc ↦ sc.1.log.length) N (2 * N * εc)
    (fun t sc h z hz ↦ gfree_step g t sc h hz) ?_ ?_ X N hX
    ((SimSt.init : SimSt Dg St Root n), (∅ : (GSpec Msg Dg Root Z n).QueryCache))
    (fun _ ↦ rfl) (by simp [SimSt.init])
  · simpa [SimSt.init] using h
  · intro t sc hc z hz
    obtain ⟨s, c⟩ := sc
    rcases t with k | m | x
    · rw [tab_coin D g k s c hz]; simp
    · obtain ⟨-, h⟩ := tab_H D g m s c hz
      rw [h]; split_ifs <;> simp
    · rcases tab_F D g x s c hc hz with ⟨-, h⟩ | ⟨-, h, -⟩
      · rw [h]; simp
      · rw [h]; simp [log_record, fCalls]
  · intro t sc hc hb hN
    obtain ⟨s, c⟩ := sc
    simp only at hb hN
    rcases t with k | m | x
    · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz ↦ ?_) zero_le
      rw [tab_coin D g k s c hz]; simpa using hb
    · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz ↦ ?_) zero_le
      obtain ⟨-, h⟩ := tab_H D g m s c hz
      rw [h]; split_ifs <;> simpa using hb
    · rcases ha : s.answer x with _ | y
      · rw [tab_F_run_fresh g x s c hc ha, prEvent_map]
        simp only [bad_record, Bool.not_eq_true] at hb ⊢
        simp only [hb, Bool.false_or, decide_eq_true_eq]
        refine (pr_fresh_cap_le hcap g s x _).trans ?_
        have h2 : s.log.length + 1 ≤ N := hN
        have hcard : (insert (D.cap x) (forb D s)).card ≤ 2 * N := by
          have := card_forb_le (D := D) s
          have := Finset.card_insert_le (D.cap x) (forb D s)
          omega
        have hcard' : ((insert (D.cap x) (forb D s)).card : ℝ≥0∞) ≤ 2 * N := by
          exact_mod_cast hcard
        simp only [fCalls, Nat.cast_one, one_mul]
        gcongr
      · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz ↦ ?_) zero_le
        rcases tab_F D g x s c hc hz with ⟨-, h⟩ | ⟨ha', -, -⟩
        · rw [h]; simpa using hb
        · rw [ha] at ha'; cases ha'

end Common.SeedDuplex
end

@[expose] public section

/-!
## The duplex challenges are a random oracle of the roots, up to collisions

**Duplex lemma** (`duplex_le`). In the two-oracle random-oracle model (`H` a random oracle, `F` a
random function on states), consider a computation `B` making at most `N_B` calls of `F`, followed
by the challenges `chalP` of a root it chose, derived by the duplex over `F`, and a computation
`post` of the root's challenges using only coins and `H`. Its probability of success is at most
that of the computation where `B`'s calls of `F` are answered by the simulator and `post` receives
the challenges `G (r, j)` of a random oracle `G`, plus `N · (2N · εc)` with `N = N_B + n + 1` and
`εc` the largest probability of a capacity.

The proof: the simulator with lazily sampled challenges is the random function `F`
(`run'_simImpl_evalDistEq`); with the challenges sampled in advance as a table `g`
(`run'_romImpl_evalDistEq_eager`), and unless a collision of capacities occurs, the derived
challenges are the table's (`chal_ok`), and a collision occurs with probability at most
`N · (2N · εc)` (`prob_bad_le`).
-/

set_option linter.unusedSectionVars false

open OracleComp OracleSpec MeasureTheory
open Common
open Common.Duplex (GSpec hP gaP)
open scoped ENNReal

namespace Common

/-- **A pointwise union bound** over a shared prefix. -/
theorem prEvent_bind_le_add {α β γ δ : Type} (mx : ProbComp α) (f : α → ProbComp β)
    (g : α → ProbComp γ) (h : α → ProbComp δ) (P : β → Prop) (Q : γ → Prop) (R : δ → Prop)
    (hp : ∀ x ∈ support mx, Pr{let y ← f x}[P y] ≤ Pr{let y ← g x}[Q y] + Pr{let y ← h x}[R y]) :
    Pr{let y ← mx >>= f}[P y] ≤ Pr{let y ← mx >>= g}[Q y] + Pr{let y ← mx >>= h}[R y] := by
  simp only [OracleComp.prEvent_bind_eq_tsum]
  rw [← tsum_add]
  refine tsum_le_tsum fun x ↦ ?_
  by_cases hx : x ∈ support mx
  · rw [← mul_add]; gcongr; exact hp x hx
  · simp [prEvent_eq_zero_of_not_mem_support mx hx]

/-- **A bound outside a bad event** of the prefix. -/
theorem prEvent_bind_le_of_good {α β : Type} (mx : ProbComp α) (f : α → ProbComp β)
    (B : α → Prop) (P : β → Prop) (a : ℝ≥0∞)
    (h : ∀ x ∈ support mx, ¬B x → Pr{let y ← f x}[P y] ≤ a) :
    Pr{let y ← mx >>= f}[P y] ≤ Pr{let x ← mx}[B x] + a := by
  classical
  let : MeasurableSpace α := ⊤
  rw [prEvent_bind_eq_lintegral_of_discrete]
  calc ∫⁻ x, Pr{let y ← f x}[P y] ∂𝒟[mx]
      ≤ ∫⁻ x, ((if B x then 1 else 0) + a) ∂𝒟[mx] := by
        apply lintegral_mono_ae
        filter_upwards [ae_evalDist_of_forall_mem_support (p := fun x ↦
          Pr{let y ← f x}[P y] ≤ (if B x then 1 else 0) + a) _ fun x hx ↦ by
            by_cases hb : B x
            · simp only [hb, ↓reduceIte]; exact (prEvent_le_one _).trans le_self_add
            · simp only [hb, ↓reduceIte, zero_add]; exact h x hx hb] with x hx using hx
    _ ≤ Pr{let x ← mx}[B x] + a := by
        rw [lintegral_add_right _ measurable_const, lintegral_const]
        refine add_le_add (le_of_eq ?_) (mul_le_of_le_one_right' (evalDist_apply_univ_le_one _))
        rw [prEvent_eq_evalDist_of_discrete, ← lintegral_indicator_one MeasurableSet.of_discrete]
        exact lintegral_congr fun x ↦ by by_cases hb : B x <;> simp [hb, Set.indicator]

/-- **A pointwise bound with a constant**, averaged over a prefix. -/
theorem prEvent_bind_le_add_const {α β γ : Type} (mx : ProbComp α) (f : α → ProbComp β)
    (g : α → ProbComp γ) (P : β → Prop) (Q : γ → Prop) (a : ℝ≥0∞)
    (hp : ∀ x, Pr{let y ← f x}[P y] ≤ Pr{let y ← g x}[Q y] + a) :
    Pr{let y ← mx >>= f}[P y] ≤ Pr{let y ← mx >>= g}[Q y] + a := by
  simp only [OracleComp.prEvent_bind_eq_tsum]
  calc ∑' x, Pr{let z ← mx}[z = x] * Pr{let y ← f x}[P y]
      ≤ ∑' x, (Pr{let z ← mx}[z = x] * Pr{let y ← g x}[Q y] + Pr{let z ← mx}[z = x] * a) :=
        tsum_le_tsum fun x ↦ by rw [← mul_add]; gcongr; exact hp x
    _ = (∑' x, Pr{let z ← mx}[z = x] * Pr{let y ← g x}[Q y]) +
          (∑' x, Pr{let z ← mx}[z = x]) * a := by rw [tsum_add, ENNReal.tsum_mul_right]
    _ ≤ _ := add_le_add le_rfl (mul_le_of_le_one_left' (OracleComp.tsum_prEvent_le_one mx))

/-- **A pointwise bound with a constant on the support**, averaged over a prefix. -/
theorem prEvent_bind_le_add_const_of_support {α β γ : Type} (mx : ProbComp α)
    (f : α → ProbComp β) (g : α → ProbComp γ) (P : β → Prop) (Q : γ → Prop) (a : ℝ≥0∞)
    (hp : ∀ x ∈ support mx, Pr{let y ← f x}[P y] ≤ Pr{let y ← g x}[Q y] + a) :
    Pr{let y ← mx >>= f}[P y] ≤ Pr{let y ← mx >>= g}[Q y] + a := by
  simp only [OracleComp.prEvent_bind_eq_tsum]
  calc ∑' x, Pr{let z ← mx}[z = x] * Pr{let y ← f x}[P y]
      ≤ ∑' x, (Pr{let z ← mx}[z = x] * Pr{let y ← g x}[Q y] + Pr{let z ← mx}[z = x] * a) :=
        tsum_le_tsum fun x ↦ by
          by_cases hx : x ∈ support mx
          · rw [← mul_add]; gcongr; exact hp x hx
          · simp [prEvent_eq_zero_of_not_mem_support mx hx]
    _ = (∑' x, Pr{let z ← mx}[z = x] * Pr{let y ← g x}[Q y]) +
          (∑' x, Pr{let z ← mx}[z = x]) * a := by rw [tsum_add, ENNReal.tsum_mul_right]
    _ ≤ _ := add_le_add le_rfl (mul_le_of_le_one_left' (OracleComp.tsum_prEvent_le_one mx))

/-- **A discarded first hash query is invisible** in the random oracle model. -/
theorem run'_hq_bind_evalDistEq {ι : Type} [DecidableEq ι] {hs : OracleSpec.{0, 0} ι}
    [∀ t : hs.Domain, SampleableType (hs.Range t)] {α : Type} (t : ι)
    (oa : OracleComp (unifSpec + hs) α) (c : hs.QueryCache) :
    (simulateQ hs.romImpl (hq t >>= fun _ ↦ oa)).run' c =ᵈ (simulateQ hs.romImpl oa).run' c := by
  have h := (run_query_bind_evalDistEq t oa c).map Prod.fst
  rw [← StateT.run'_eq] at h
  refine h.trans ?_
  rw [simulateQ_bind, StateT.run_bind, map_bind, StateT.run'_eq, map_eq_bind_pure_comp]
  refine EvalDistEq.bind_right _ fun z ↦ ?_
  simp only [simulateQ_bind, StateT.run_bind, run_hq, simulateQ_pure, StateT.run_pure,
    map_bind, map_pure, Function.comp_apply]
  exact EvalDistEq.bind_const _ _

end Common

namespace Common.SeedDuplex

variable {Msg Dg St Root Z W Cp : Type} {n : ℕ}
  [DecidableEq Msg] [DecidableEq St] [DecidableEq Root] [DecidableEq Cp]
  [SampleableType Dg] [SampleableType St] [SampleableType Z] [SampleableType W]
  [Fintype St] [Fintype Z] [Fintype W] [Fintype Root] [Nonempty Z]
  {D : DuplexSpec Msg Dg St Root Z W Cp n}

/-- A computation with coins and `H`, in the two-oracle model. -/
def embH : QueryImpl (unifSpec + roSpec Msg Dg) (OracleComp (Rom2 Msg Dg St))
  | .inl k => liftM ((Rom2 Msg Dg St).query (.inl k))
  | .inr m => hQ m

/-- A computation with coins and `H`, in the simulated world. -/
def embG : QueryImpl (unifSpec + roSpec Msg Dg) (OracleComp (unifSpec + GSpec Msg Dg Root Z n))
  | .inl k => liftM ((unifSpec + GSpec Msg Dg Root Z n).query (.inl k))
  | .inr m => hP m

theorem tab_coin_run (g : Tab Root Z n) (k : ℕ) (s : SimSt Dg St Root n)
    (c : (GSpec Msg Dg Root Z n).QueryCache) :
    (tabImpl D g (.inl k)).run (s, c) =
      (fun u ↦ (u, (s, c))) <$> (unifSpec.query k : ProbComp (Fin (k + 1))) := by
  rw [tabImpl, foldWith_run]
  simp only [simImpl, StateT.run_monadLift, monadLift_self, simulateQ_bind, StateT.run_bind,
    simulateQ_pure, StateT.run_pure]
  rw [simulateQ_eagerImpl_liftM]
  simp [Functor.map_map]

theorem tab_H_run (g : Tab Root Z n) (m : Msg) (s : SimSt Dg St Root n)
    (c : (GSpec Msg Dg Root Z n).QueryCache) :
    (tabImpl D g (.inr (.inl m))).run (s, c) =
      (fun dc ↦ (dc.1, ((if m = D.label then { s with x0 := some (D.init dc.1), iv := some dc.1 } else s), dc.2))) <$>
        roStep (hs := GSpec Msg Dg Root Z n) (.inl m) c := by
  rw [tabImpl, foldWith_run]
  simp only [simImpl, StateT.run_mk, simulateQ_bind, StateT.run_bind, simulateQ_pure,
    StateT.run_pure, tabOuter_hP, map_bind, map_pure]
  rw [map_eq_bind_pure_comp]
  rfl

theorem tabOuter_coin_run (g : Tab Root Z n) (k : ℕ) (c : (GSpec Msg Dg Root Z n).QueryCache) :
    (tabOuter (Msg := Msg) (Dg := Dg) g (.inl k)).run c =
      (fun u ↦ (u, c)) <$> (unifSpec.query k : ProbComp (Fin (k + 1))) :=
  unifFwdImpl_run' _ k c

/-- **A computation with coins and `H` sees only the cache.** -/
theorem post_indep (g : Tab Root Z n) {γ : Type} (P : OracleComp (unifSpec + roSpec Msg Dg) γ)
    (s : SimSt Dg St Root n) (c : (GSpec Msg Dg Root Z n).QueryCache) :
    (fun z ↦ (z.1, z.2.2)) <$> (simulateQ (tabImpl D g) (simulateQ embH P)).run (s, c) =ᵈ
      (simulateQ (tabOuter g) (simulateQ embG P)).run c := by
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
  have := map_run_simulateQ_evalDistEq_of_inv (tabImpl D g ∘ₛ embH) (tabOuter g ∘ₛ embG)
    (fun _ ↦ True) Prod.snd (fun _ _ _ _ _ ↦ trivial) (fun t sc _ ↦ ?_) P (s, c) trivial
  · exact this
  · obtain ⟨s, c⟩ := sc
    rcases t with k | m
    · simp only [QueryImpl.apply_compose, embH, embG, simulateQ_spec_query]
      rw [tab_coin_run, tabOuter_coin_run, Functor.map_map]
      exact EvalDistEq.rfl
    · simp only [QueryImpl.apply_compose, embH, embG]
      rw [show simulateQ (tabImpl D g) (hQ (St := St) m) = tabImpl D g (.inr (.inl m)) from
        simulateQ_spec_query _ _, tab_H_run, Functor.map_map]
      rw [show (simulateQ (tabOuter g) (hP (Root := Root) (Z := Z) (n := n) m)).run c =
        roStep (.inl m) c from tabOuter_hP g m c]
      simp only [Prod.map]
      simp only [id_eq, Prod.mk.eta]
      exact (id_map (roStep (hs := GSpec Msg Dg Root Z n) (.inl m) c)).symm ▸ EvalDistEq.rfl

/-! ## Weights -/

theorem isWeightBound_hQ (m : Msg) :
    QueryCostAtMost (hQ (Dg := Dg) (St := St) m) (fCalls (Msg := Msg) (Dg := Dg) (St := St)) 0 :=
  isWeightBound_query (spec := Rom2 Msg Dg St) _ (.inr (.inl m))

theorem isWeightBound_fQ (x : St) :
    QueryCostAtMost (fQ (Msg := Msg) (Dg := Dg) x) (fCalls (Msg := Msg) (Dg := Dg) (St := St)) 1 :=
  isWeightBound_query (spec := Rom2 Msg Dg St) _ (.inr (.inr x))

theorem isWeightBound_branchesP (y₀ : St) (js : List (Fin n)) :
    QueryCostAtMost (branchesP D y₀ js) (fCalls (Msg := Msg) (Dg := Dg) (St := St)) js.length := by
  induction js with
  | nil => exact isWeightBound_pure _ _ _
  | cons j js ih =>
    unfold branchesP
    exact ((isWeightBound_fQ (Msg := Msg) (Dg := Dg) (D.next j y₀)).bind fun y ↦
      ih.bind fun zs ↦ isWeightBound_pure (D.out y :: zs) _ 0).mono (by simp; omega)

theorem isWeightBound_chalP (r : Root) :
    QueryCostAtMost (chalP D r) (fCalls (Msg := Msg) (Dg := Dg) (St := St)) (n + 1) := by
  unfold chalP
  have := D.n_pos
  exact ((isWeightBound_hQ (Dg := Dg) (St := St) D.label).bind fun iv ↦
    (isWeightBound_fQ (Msg := Msg) (Dg := Dg) (D.first r iv)).bind fun y₀ ↦
      (isWeightBound_branchesP (D := D) y₀ (branchIdx n)).bind fun zs ↦
        isWeightBound_pure (D.out y₀ :: zs) _ 0).mono (by simp [branchIdx]; omega)

/-! ## The challenges read from the table -/

/-- The challenges of a root, read from `G`. -/
def readVec [Inhabited Z] (r : Root) : OracleComp (unifSpec + GSpec Msg Dg Root Z n) (Fin n → Z) :=
  (fun l j ↦ l.getD j default) <$> (List.finRange n).mapM (gaP (Msg := Msg) (Dg := Dg) r)

/-- The challenges of a list. -/
def toVec [Inhabited Z] (zs : List Z) : Fin n → Z := fun j ↦ zs.getD j default

theorem mapM_gaP_run (g : Tab Root Z n) (r : Root) (l : List (Fin n))
    (c : (GSpec Msg Dg Root Z n).QueryCache) (hc : GFree c) :
    (simulateQ (tabOuter g) (l.mapM (gaP (Msg := Msg) (Dg := Dg) r))).run c =
      pure (l.map (g.at r), c) := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.mapM_cons]
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure]
    rw [show simulateQ (tabOuter g) (gaP (Msg := Msg) (Dg := Dg) r j) =
      tabOuter g (.inr (.inr (r, j))) from simulateQ_spec_query _ _, tabOuter_G_run]
    simp only [hc (r, j), Option.getD_none, pure_bind]
    rw [ih]
    simp

theorem readVec_run [Inhabited Z] (g : Tab Root Z n) (r : Root)
    (c : (GSpec Msg Dg Root Z n).QueryCache) (hc : GFree c) :
    (simulateQ (tabOuter g) (readVec (Msg := Msg) (Dg := Dg) r)).run c = pure (g.at r, c) := by
  rw [readVec, simulateQ_map, StateT.run_map, mapM_gaP_run g r _ c hc]
  simp only [map_pure]
  congr 2
  funext j
  simp

/-! ## The table world, the label hashed first -/

theorem good_init (g : Tab Root Z n) (iv : Dg) :
    Good D g iv (({ (SimSt.init : SimSt Dg St Root n) with x0 := some (D.init iv), iv := some iv }),
      (∅ : (GSpec Msg Dg Root Z n).QueryCache).cacheQuery (.inl D.label) iv) := by
  refine ⟨⟨rfl, by simp [SimSt.init], rfl, by simp [SimSt.init],
    by simp [SimSt.init], by simp [SimSt.init], by simp [SimSt.init],
    fun r ↦ ⟨fun _ ↦ by simp [efflab, (D.dec_iff iv _ r).mpr rfl], by simp [SimSt.init]⟩,
    by simp [SimSt.init]⟩, fun d ↦ ?_, by simp⟩
  rw [QueryCache.cacheQuery_of_ne _ _ (by simp)]
  rfl

/-- Along the computation, the label hashed first: no collision, or a good state. -/
theorem prefix_inv (g : Tab Root Z n) {β : Type} (B : OracleComp (Rom2 Msg Dg St) β) :
    ∀ w ∈ support ((simulateQ (tabImpl D g) (hQ (St := St) D.label >>= fun _ ↦ B)).run
      ((SimSt.init : SimSt Dg St Root n), (∅ : (GSpec Msg Dg Root Z n).QueryCache))),
      GFree w.2.2 ∧ (w.2.1.bad = true ∨ ∃ iv, Good D g iv w.2) := by
  intro w hw
  rw [run_hQ_bind] at hw
  simp only [mem_support_bind_iff] at hw
  obtain ⟨w₀, hw₀, hw⟩ := hw
  rw [tab_H_run] at hw₀
  simp only [support_map, Set.mem_image] at hw₀
  obtain ⟨dc, hdc, rfl⟩ := hw₀
  rw [roStep_of_none (by rfl)] at hdc
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hdc
  obtain ⟨iv, -, rfl⟩ := hdc
  simp only [↓reduceIte] at hw
  refine simulateQ_run_preserves_inv_of_query (tabImpl D g)
    (fun sc ↦ GFree sc.2 ∧ (sc.1.bad = true ∨ ∃ iv, Good D g iv sc))
    (fun t sc h z hz ↦ ⟨gfree_step g t sc h.1 hz, ?_⟩) B _
    ⟨(good_init (D := D) g iv).gfree, Or.inr ⟨iv, good_init g iv⟩⟩ w hw
  rcases h.2 with hb | ⟨iv', hG⟩
  · exact Or.inl (tab_bad_mono g t sc.1 sc.2 h.1 hb hz)
  · cases hzb : z.2.1.bad
    · exact Or.inr ⟨iv', good_step g iv' t sc hG hz hzb⟩
    · exact Or.inl rfl

theorem toVec_of_chal [Inhabited Z] (g : Tab Root Z n) (r : Root) (zs : List Z)
    (hlen : zs.length = n) (hval : ∀ i (hi : i < zs.length), zs[i] = g.at r ⟨i, by omega⟩) :
    toVec zs = g.at r := by
  funext j
  simp only [toVec]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
    hval j (by omega)]

/-- The first part of a run, through the simulator then the table, is the table world's. -/
theorem run_prefix {β : Type} (g : Tab Root Z n) (P : OracleComp (Rom2 Msg Dg St) β) :
    (simulateQ (tabOuter g) ((simulateQ (simImpl D hP gaP) P).run' SimSt.init)).run ∅ =
      (fun z ↦ (z.1, z.2.2)) <$> (simulateQ (tabImpl D g) P).run (SimSt.init, ∅) := by
  rw [StateT.run'_eq, simulateQ_map, StateT.run_map, run_simulateQ_foldWith, Functor.map_map]
  rfl

/-- **The table world**: the derived challenges against the table's, up to a collision. -/
theorem tab_le [Inhabited Z] {εc : ℝ≥0∞}
    (hcap : ∀ c, Pr{let w ← ($ᵗ W : ProbComp W)}[D.capW w = c] ≤ εc) (g : Tab Root Z n)
    {β : Type} (B : OracleComp (Rom2 Msg Dg St) β) (NB : ℕ)
    (hB : QueryCostAtMost B (fCalls (Msg := Msg) (Dg := Dg) (St := St)) NB) (root : β → Root)
    (post : β → (Fin n → Z) → OracleComp (unifSpec + roSpec Msg Dg) Bool) :
    Pr{let b ← (simulateQ (tabImpl D g) ((hQ (St := St) D.label >>= fun _ ↦ B) >>= fun b ↦
        chalP D (root b) >>= fun zs ↦ simulateQ embH (post b (toVec zs)))).run'
        ((SimSt.init : SimSt Dg St Root n), (∅ : (GSpec Msg Dg Root Z n).QueryCache))}[b = true] ≤
      Pr{let b ← (simulateQ (tabOuter g) ((simulateQ (simImpl D hP gaP)
        (hQ (St := St) D.label >>= fun _ ↦ B)).run' SimSt.init >>= fun b ↦
          readVec (Msg := Msg) (Dg := Dg) (root b) >>= fun l ↦ simulateQ embG (post b l))).run' ∅}[
          b = true] +
        (NB + n + 1 : ℕ) * (2 * (NB + n + 1 : ℕ) * εc) := by
  have hL : (simulateQ (tabImpl D g) ((hQ (St := St) D.label >>= fun _ ↦ B) >>= fun b ↦
        chalP D (root b) >>= fun zs ↦ simulateQ embH (post b (toVec zs)))).run' ((SimSt.init : SimSt Dg St Root n), (∅ : (GSpec Msg Dg Root Z n).QueryCache)) =
      Prod.fst <$> (((simulateQ (tabImpl D g) (hQ (St := St) D.label >>= fun _ ↦ B)).run ((SimSt.init : SimSt Dg St Root n), (∅ : (GSpec Msg Dg Root Z n).QueryCache))) >>= fun p ↦ (simulateQ (tabImpl D g) (chalP D (root p.1) >>= fun zs ↦
        simulateQ embH (post p.1 (toVec zs)))).run p.2) := by
    rw [StateT.run'_eq, simulateQ_bind, StateT.run_bind]
  have hR : (simulateQ (tabOuter g) ((simulateQ (simImpl D hP gaP) (hQ (St := St) D.label >>= fun _ ↦ B)).run' SimSt.init >>= fun b ↦
          readVec (Msg := Msg) (Dg := Dg) (root b) >>= fun l ↦ simulateQ embG (post b l))).run' ∅ =
      Prod.fst <$> (((simulateQ (tabImpl D g) (hQ (St := St) D.label >>= fun _ ↦ B)).run ((SimSt.init : SimSt Dg St Root n), (∅ : (GSpec Msg Dg Root Z n).QueryCache))) >>= fun p ↦ (simulateQ (tabOuter g) (readVec (Msg := Msg) (Dg := Dg)
        (root p.1) >>= fun l ↦ simulateQ embG (post p.1 l))).run p.2.2) := by
    rw [StateT.run'_eq, simulateQ_bind, StateT.run_bind, run_prefix, bind_map_left]
  have hBad : Pr{let z ← ((simulateQ (tabImpl D g) (hQ (St := St) D.label >>= fun _ ↦ B)).run ((SimSt.init : SimSt Dg St Root n), (∅ : (GSpec Msg Dg Root Z n).QueryCache))) >>= fun p ↦ (simulateQ (tabImpl D g) (chalP D (root p.1))).run p.2}[
      z.2.1.bad = true] ≤ (NB + n + 1 : ℕ) * (2 * (NB + n + 1 : ℕ) * εc) := by
    have hX : QueryCostAtMost ((hQ (St := St) D.label >>= fun _ ↦ B) >>= fun b ↦ chalP D (root b))
        (fCalls (Msg := Msg) (Dg := Dg) (St := St)) (NB + n + 1) :=
      (((isWeightBound_hQ (Dg := Dg) (St := St) D.label).bind fun _ ↦ hB).bind fun b ↦
        isWeightBound_chalP (D := D) (root b)).mono (by omega)
    have := prob_bad_le hcap g _ _ hX
    rwa [simulateQ_bind, StateT.run_bind] at this
  rw [hL, hR, prEvent_map, prEvent_map]
  refine le_trans ?_ (add_le_add le_rfl hBad)
  refine prEvent_bind_le_add _ _ _ _ _ _ _ fun p hp ↦ ?_
  obtain ⟨hgf, hpb⟩ := prefix_inv g B p hp
  rw [simulateQ_bind, StateT.run_bind, add_comm]
  refine prEvent_bind_le_of_good (P := fun x : Bool × _ ↦ x.1 = true)
    ((simulateQ (tabImpl D g) (chalP D (root p.1))).run p.2) _ (fun z ↦ z.2.1.bad = true) _
    fun q hq hqb ↦ ?_
  simp only [Bool.not_eq_true] at hqb
  rcases hpb with hb | ⟨iv, hG⟩
  · have := tab_run_bad g _ p.2 hgf hb hq
    rw [hqb] at this; cases this
  obtain ⟨hc, hlen, hval⟩ := chal_ok g iv (root p.1) p.2.1 p.2.2 hG hq hqb
  rw [toVec_of_chal g (root p.1) q.1 hlen hval, simulateQ_bind, StateT.run_bind,
    readVec_run g _ _ hgf, pure_bind]
  have h := (post_indep (D := D) g (post p.1 (g.at (root p.1))) q.2.1 q.2.2).prEvent_eq
    (fun z ↦ z.1 = true)
  rw [prEvent_map] at h
  rw [h, ← hc]

/-- **The duplex lemma.** In the two-oracle random-oracle model, a computation `B` with at most
`NB` calls of `F`, then the duplex challenges `chalP` of a root it chose, then a computation
`post` of the challenges with coins and `H`: its success probability is at most that of the
simulated world, where `B` runs against the simulator (which first queries `H` at the label) and
`post` gets the challenges `G (r, ·)` of a random oracle `G`, plus `N · (2N · εc)` for
`N = NB + n + 1` and `εc` the largest probability of a capacity. -/
theorem duplex_le [Inhabited Z] {εc : ℝ≥0∞}
    (hcap : ∀ c, Pr{let w ← ($ᵗ W : ProbComp W)}[D.capW w = c] ≤ εc)
    {β : Type} (B : OracleComp (Rom2 Msg Dg St) β) (NB : ℕ)
    (hB : QueryCostAtMost B (fCalls (Msg := Msg) (Dg := Dg) (St := St)) NB) (root : β → Root)
    (post : β → (Fin n → Z) → OracleComp (unifSpec + roSpec Msg Dg) Bool) :
    Pr{let b ← (simulateQ (hfSpec Msg Dg St).romImpl (B >>= fun b ↦
        chalP D (root b) >>= fun zs ↦ simulateQ embH (post b (toVec zs)))).run' ∅}[b = true] ≤
      Pr{let b ← (simulateQ (GSpec Msg Dg Root Z n).romImpl ((simulateQ (simImpl D hP gaP)
        (hQ (St := St) D.label >>= fun _ ↦ B)).run' SimSt.init >>= fun b ↦
          readVec (Msg := Msg) (Dg := Dg) (root b) >>= fun l ↦ simulateQ embG (post b l))).run' ∅}[
          b = true] +
        (NB + n + 1 : ℕ) * (2 * (NB + n + 1 : ℕ) * εc) := by
  have h0 := (run'_hq_bind_evalDistEq (hs := hfSpec Msg Dg St) (.inl D.label) (B >>= fun b ↦
        chalP D (root b) >>= fun zs ↦ simulateQ embH (post b (toVec zs))) ∅).prEvent_eq
    (fun b ↦ b = true)
  rw [← h0]
  have h1 := (run'_simImpl_evalDistEq (D := D) (Root := Root) (Z := Z)
    ((hQ (St := St) D.label >>= fun _ ↦ B) >>= fun b ↦
        chalP D (root b) >>= fun zs ↦ simulateQ embH (post b (toVec zs)))).prEvent_eq
    (fun b ↦ b = true)
  rw [show (hq (hs := hfSpec Msg Dg St) (.inl D.label) >>= fun _ ↦ B >>= fun b ↦
        chalP D (root b) >>= fun zs ↦ simulateQ embH (post b (toVec zs))) =
      ((hQ (St := St) D.label >>= fun _ ↦ B) >>= fun b ↦
        chalP D (root b) >>= fun zs ↦ simulateQ embH (post b (toVec zs))) by
    simp only [bind_assoc]; rfl, ← h1]
  rw [(run'_romImpl_evalDistEq_eager (fun _ : Root × Fin n ↦ True) _ ∅).prEvent_eq,
    (run'_romImpl_evalDistEq_eager (fun _ : Root × Fin n ↦ True) _ ∅).prEvent_eq]
  refine prEvent_bind_le_add_const _ _ _ _ _ _ fun g ↦ ?_
  rw [run'_simulateQ_foldWith]
  exact tab_le hcap g B NB hB root post

end Common.SeedDuplex
end

@[expose] public section

/-!
## The simulator's queries of the challenges

Each step of the duplex lemma's simulator (`simImpl`) makes at most one query of the challenges
`G`, and only for a call of `F` (`isWeightBound_simImpl`): with `gCalls` counting the queries of
`G`, the simulated adversary queries `G` at most as often as the real one calls `F`.
-/

set_option linter.unusedSectionVars false

open OracleComp OracleSpec
open Common
open Common.Duplex (GSpec hP gaP)
open scoped ENNReal

namespace Common.SeedDuplex

variable {Msg Dg Root Z : Type} {n : ℕ}
  [DecidableEq Msg] [DecidableEq Root] [SampleableType Dg] [SampleableType Z]
  [Fintype Z] [Fintype Root] [Nonempty Z]

section Weights

variable {St W Cp : Type} [DecidableEq St] [DecidableEq Cp] [SampleableType St]
  [SampleableType W] [Fintype St] [Fintype W]
  {D : DuplexSpec Msg Dg St Root Z W Cp n}

/-- Queries of the challenges `G`, one each. -/
def gCalls : (unifSpec + GSpec Msg Dg Root Z n).Domain → ℕ
  | .inr (.inr _) => 1
  | _ => 0

/-- **Each step of the simulator makes at most one query of `G`**, and only for a call of `F`. -/
theorem isWeightBound_simImpl (t : (Rom2 Msg Dg St).Domain) (s : SimSt Dg St Root n) :
    QueryCostAtMost ((simImpl D hP gaP t).run s) (gCalls (Msg := Msg) (Dg := Dg) (Root := Root)
      (Z := Z) (n := n)) (fCalls (Msg := Msg) (Dg := Dg) (St := St) t) := by
  have hu : ∀ {β : Type} (p : ProbComp β),
      QueryCostAtMost (liftM p : OracleComp (unifSpec + GSpec Msg Dg Root Z n) β) gCalls 0 :=
    fun p ↦ isWeightBound_liftM_probComp gCalls (fun _ ↦ rfl) p
  rcases t with k | m | x
  · simp only [simImpl, StateT.run_monadLift, monadLift_self]
    exact (hu _).bind fun _ ↦ isWeightBound_pure _ _ 0
  · simp only [simImpl, StateT.run_mk]
    exact ((isWeightBound_query gCalls (.inr (.inl m))).bind fun _ ↦
      isWeightBound_pure _ _ 0)
  · simp only [simImpl, StateT.run_mk]
    split
    · trivial
    · refine (QueryCostAtMost.bind (b := 0) ?_ fun _ ↦ isWeightBound_pure _ _ 0)
      unfold freshAns
      split
      · split
        · exact (isWeightBound_map _ (hu _)).mono (Nat.zero_le _)
        · exact ((isWeightBound_query gCalls (.inr (.inr _))).bind fun _ ↦
            (hu _).bind fun _ ↦ isWeightBound_pure _ _ 0)
      · exact (isWeightBound_map _ (hu _)).mono (Nat.zero_le _)

end Weights

end Common.SeedDuplex
end
