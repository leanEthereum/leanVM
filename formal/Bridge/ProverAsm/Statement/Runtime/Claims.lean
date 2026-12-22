module

/-!
# A dispatch's claims

What a dispatch of the thread pool does to the tasks `[0, n)`, with no machine in sight:

- a claim (`Claim`) is a range of tasks that one worker runs;
- a tiling (`Tiles`) cuts the tasks into claims in index order, each run by one of `T` workers, so
  each of its claims is nonempty, inside the tasks and run by one of the workers (`ClaimOf`);
- an order that keeps each worker's claims in order (`Reorder`) is what the concurrent run looks
  like as a sequential one;
- `runClaims` runs claims one after the other, and two claims of different workers on disjoint
  ranges are concurrent (`Concurrent`); their effects may commute (`Commute`), or commute up to a
  relation (`CommuteUpTo`);
- a claim may be cut into steps at its atomic read-modify-writes (`runSteps`), each on the shared
  state and the claim's own local state (what it holds in registers across a step, such as a
  read-modify-write's result: `liftStep`), and the workers' steps interleave (`Interleaving`,
  `workerSteps`); a job is linearizable from some states (`Linearizable`) when every interleaving of
  its steps from them is, up to a relation, the run of whole claims in some order.

The pool's contract (`Runtime/Pool.lean`) is stated with them. This module imports nothing, so the
determinism schemas (`ProverAsm.Runtime`'s `ProverAsmRuntimeSchemas`) read it without Kraken.
-/

namespace ProverAsm.Runtime

@[expose] public section

/-- A claim: worker `worker` runs the job on the tasks `start` to `stop`, `stop` excluded. -/
structure Claim where
  start : Nat
  stop : Nat
  worker : Nat
  deriving DecidableEq

/-- `cs` tiles the tasks from `c` to `n` in index order: each claim is nonempty, starts where the
previous one stops, and is run by one of `T` workers. -/
def Tiles (T : Nat) : Nat → Nat → List Claim → Prop
  | c, n, [] => n ≤ c
  | c, n, k :: ks => k.start = c ∧ c < k.stop ∧ k.stop ≤ n ∧ k.worker < T ∧ Tiles T k.stop n ks

/-- A claim that a dispatch of `n` tasks among `T` workers makes: nonempty, ending by the last
task, and run by one of the workers. -/
def ClaimOf (T n : Nat) (c : Claim) : Prop := c.start < c.stop ∧ c.stop ≤ n ∧ c.worker < T

/-- `π` is `cs` with adjacent claims of different workers swapped, any number of times: an order
that keeps each worker's claims in their order in `cs`. -/
inductive Reorder : List Claim → List Claim → Prop
  | refl (cs : List Claim) : Reorder cs cs
  | swap {l r π : List Claim} {a b : Claim} (h : a.worker ≠ b.worker)
      (rest : Reorder (l ++ b :: a :: r) π) : Reorder (l ++ a :: b :: r) π

/-- The claims run one after the other, each by `step`. -/
def runClaims {σ : Type} (step : Claim → σ → σ) : List Claim → σ → σ
  | [], d => d
  | c :: cs, d => runClaims step cs (step c d)

/-- Two claims on ranges that are apart, as the claims of one tiling are. -/
def RangesApart (a b : Claim) : Prop := a.stop ≤ b.start ∨ b.stop ≤ a.start

/-- Two claims that can run at once: different workers, disjoint ranges. -/
def Concurrent (c c' : Claim) : Prop :=
  c.worker ≠ c'.worker ∧ (c.stop ≤ c'.start ∨ c'.stop ≤ c.start)

/-- Concurrent claims commute. -/
def Commute {σ : Type} (eff : Claim → σ → σ) : Prop :=
  ∀ c c', Concurrent c c' → ∀ d, eff c' (eff c d) = eff c (eff c' d)

/-- Concurrent claims commute up to `Same`. -/
def CommuteUpTo {σ : Type} (Same : σ → σ → Prop) (eff : Claim → σ → σ) : Prop :=
  ∀ c c', Concurrent c c' → ∀ d, Same (eff c' (eff c d)) (eff c (eff c' d))

/-- Steps run one after the other. -/
def runSteps {σ : Type} : List (σ → σ) → σ → σ
  | [], d => d
  | f :: fs, d => runSteps fs (f d)

/-- `ι` interleaves the lists `ls`: it takes, one at a time, the first element left of one of them,
until none is left. -/
inductive Interleaving {α : Type} : List (List α) → List α → Prop
  | nil {ls : List (List α)} (h : ∀ l ∈ ls, l = []) : Interleaving ls []
  | step {ls : List (List α)} {ι : List α} (i : Nat) {x : α} {rest : List α}
      (hi : ls[i]? = some (x :: rest)) (h : Interleaving (ls.set i rest) ι) :
      Interleaving ls (x :: ι)

/-- A step of claim `c`, on the shared state and `c`'s local state, run on the shared state and
every claim's local state: it reads and writes `c`'s alone. -/
def liftStep {σ L : Type} (c : Claim) (f : σ × L → σ × L) (s : σ × (Claim → L)) :
    σ × (Claim → L) :=
  let r := f (s.1, s.2 c)
  (r.1, fun c' ↦ if c' = c then r.2 else s.2 c')

/-- The steps that each of `T` workers runs, given the tiling `cs`: worker `w`'s claims, in index
order, each cut into its steps, each step on its claim's local state. -/
def workerSteps {σ L : Type} (steps : Claim → List (σ × L → σ × L)) (T : Nat) (cs : List Claim) :
    List (List (σ × (Claim → L) → σ × (Claim → L))) :=
  (List.range T).map fun w ↦ (cs.filter (·.worker == w)).flatMap fun c ↦ (steps c).map (liftStep c)

/-- **A linearizable job from the states `Pre`.** Each claim is cut into steps (`steps`) on the
shared state and its own local state, which starts at `l0 c`; its steps run one after the other are
the claim's effect on the shared state; a step ends at one of the job's atomic accesses. From
every state with `Pre`, every interleaving of the workers' steps, each claim's on its own local
state, for every tiling of the tasks from `c` to `n` among `T` workers, ends, up to `Same`, where
the whole claims run one after the other in some order end. `Pre` is what the job needs of the
memory it starts from (a fresh builder, for a job whose atomics count arrivals from zero). -/
def Linearizable {σ L : Type} (Pre : σ → Prop) (Same : σ → σ → Prop)
    (steps : Claim → List (σ × L → σ × L)) (l0 : Claim → L) (eff : Claim → σ → σ) (T : Nat) :
    Prop :=
  (∀ c d, (runSteps (steps c) (d, l0 c)).1 = eff c d) ∧
    ∀ c n cs, Tiles T c n cs → ∀ ι, Interleaving (workerSteps steps T cs) ι → ∀ d, Pre d →
      ∃ π, π.Perm cs ∧ Same (runSteps ι (d, l0)).1 (runClaims eff π d)

end

end ProverAsm.Runtime
