module

/-!
# A dispatch's claims

What a dispatch of the thread pool does to the tasks `[0, n)`, with no machine in sight:

- a claim (`Claim`) is a range of tasks that one worker runs;
- a tiling (`Tiles`) cuts the tasks into claims in index order, each run by one of `T` workers;
- an order that keeps each worker's claims in order (`Reorder`) is what the concurrent run looks
  like as a sequential one;
- `runClaims` runs claims one after the other, and two claims of different workers on disjoint
  ranges are concurrent (`Concurrent`); their effects may commute (`Commute`), or commute up to a
  relation (`CommuteUpTo`).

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

/-- `cs` tiles the tasks from `c` to `n` in index order: each claim is nonempty, starts where the
previous one stops, and is run by one of `T` workers. -/
def Tiles (T : Nat) : Nat → Nat → List Claim → Prop
  | c, n, [] => n ≤ c
  | c, n, k :: ks => k.start = c ∧ c < k.stop ∧ k.stop ≤ n ∧ k.worker < T ∧ Tiles T k.stop n ks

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

/-- Two claims that can run at once: different workers, disjoint ranges. -/
def Concurrent (c c' : Claim) : Prop :=
  c.worker ≠ c'.worker ∧ (c.stop ≤ c'.start ∨ c'.stop ≤ c.start)

/-- Concurrent claims commute. -/
def Commute {σ : Type} (eff : Claim → σ → σ) : Prop :=
  ∀ c c', Concurrent c c' → ∀ d, eff c' (eff c d) = eff c (eff c' d)

/-- Concurrent claims commute up to `Same`. -/
def CommuteUpTo {σ : Type} (Same : σ → σ → Prop) (eff : Claim → σ → σ) : Prop :=
  ∀ c c', Concurrent c c' → ∀ d, Same (eff c' (eff c d)) (eff c (eff c' d))

end

end ProverAsm.Runtime
