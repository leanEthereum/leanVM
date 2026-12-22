module

public import ProverAsm.Model.Ntt.Fused

/-!
# The plan of an encode

`crates/prover/pcs/src/ntt/plan.rs`: where the layers `start, …, log_d - 1` of an encode split
between the gathered passes (`start, …, deep_start - 1`, at most `max_g` layers a pass) and the deep
pass (`deep_start, …, log_d - 1`), and the task sizes of the deep pass and of the hand-over. The
x86 constants: `L2_WORDS = 2^17`, `L3_WORDS = 2^18`, `LOG_SUBS_PER_WORKER = 0`.

The pool's size `threads` (`parallel::num_threads()`) is a parameter: it moves `deep_start` and the
task sizes (`par_log`, `log_handover_rows`), and the drivers' results are proved for every value.
-/

@[expose] public section

namespace ProverAsm.Model.Ntt

/-- `L2_WORDS`. -/
def l2Words : Nat := 2 ^ 17

/-- `L3_WORDS`. -/
def l3Words : Nat := 2 ^ 18

/-- `BATCH`: the residues a lane-major first pass takes at once, one cache line of a lane block. -/
def batch : Nat := 8

/-- `fit(words, num_ntts)`: the log of the rows a cache budget of `words` holds, at least `1`. -/
def fit (words numNtts : Nat) : Nat := Nat.log2 (max (words / numNtts) 2)

/-- `log2_strict(n.next_power_of_two())`. -/
def logNextPow (n : Nat) : Nat := Nat.log2 n.nextPowerOfTwo

/-- `par_log(log_d)` with `threads` workers: from `2^12` rows on, a deep pass cuts at least one
sub-block per worker. -/
def parLog (threads logD : Nat) : Nat :=
  if 12 ≤ logD then min (logNextPow threads) (logD - 8) else 0

/-- `deep_start(log_d, num_ntts, start)`: one L3 sub-block of layers if every layer fits one, else
one L2 sub-block. -/
def deepStart (threads logD numNtts start : Nat) : Nat :=
  let deep := if logD - start ≤ fit l3Words numNtts then fit l3Words numNtts else fit l2Words numNtts
  max (max (logD - deep) (parLog threads logD)) start

/-- `Plan`. -/
structure Plan where
  logD : Nat
  numNtts : Nat
  start : Nat
  deepStart : Nat
  maxG : Nat

namespace Plan

/-- `Plan::new(log_d, num_ntts, start)` with `threads` workers. -/
def new (threads logD numNtts start : Nat) : Plan :=
  ⟨logD, numNtts, start, Ntt.deepStart threads logD numNtts start, fit l2Words numNtts⟩

/-- `reads_lanes`. -/
def readsLanes (p : Plan) : Bool :=
  let g := min (p.deepStart - p.start) p.maxG
  decide (p.start < p.deepStart) && p.numNtts % 8 == 0 && decide (3 ≤ p.logD - p.start - g)

/-- `single_gathered_pass`. -/
def singleGatheredPass (p : Plan) : Bool :=
  decide (p.start < p.deepStart) && decide (p.deepStart - p.start ≤ p.maxG)

/-- `rebuilds_from_lanes`. -/
def rebuildsFromLanes (p : Plan) : Bool := p.readsLanes && p.singleGatheredPass

/-- `has_deep`. -/
def hasDeep (p : Plan) : Bool := decide (p.deepStart < p.logD)

/-- `fuses_rows`. -/
def fusesRows (p : Plan) : Bool := decide (0 < p.deepStart) && decide (p.deepStart < p.logD)

/-- `log_sub`. -/
def logSub (p : Plan) : Nat := p.logD - p.deepStart

/-- `log_task` with `threads` workers. -/
def logTask (threads : Nat) (p : Plan) : Nat := max p.logSub (min p.maxG (p.logD - parLog threads p.logD))

/-- `log_handover_rows` with `threads` workers. -/
def logHandoverRows (threads : Nat) (p : Plan) : Nat := p.logD - min (logNextPow (4 * threads)) p.logD

/-- The gathered passes from layer `layer`, `fuel` at most, as `(layer, g)`. -/
def gatheredFrom (p : Plan) : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | fuel + 1, layer =>
    if layer < p.deepStart then
      let g := min (p.deepStart - layer) p.maxG
      (layer, g) :: gatheredFrom p fuel (layer + g)
    else []

/-- `gathered`: the gathered passes as `(layer, g)`, each running layers `layer, …, layer + g - 1`. -/
def gathered (p : Plan) : List (Nat × Nat) := gatheredFrom p (p.deepStart - p.start) p.start

theorem start_le_deepStart (threads logD numNtts start : Nat) :
    start ≤ (new threads logD numNtts start).deepStart := by
  simp only [new, Ntt.deepStart]; omega

theorem deepStart_le (threads logD numNtts start : Nat) (h : start ≤ logD) :
    (new threads logD numNtts start).deepStart ≤ logD := by
  simp only [new, Ntt.deepStart, parLog]; split_ifs <;> omega

theorem one_le_fit (words numNtts : Nat) : 1 ≤ fit words numNtts := by
  unfold fit
  have h : 2 ≤ max (words / numNtts) 2 := Nat.le_max_right _ _
  rw [Nat.le_log2 (by omega)]; omega

theorem logSub_le_logTask (threads : Nat) (p : Plan) : p.logSub ≤ p.logTask threads :=
  Nat.le_max_left _ _

/-- A gathered pass from `layer` runs `layers` then the passes from `layer + g`: their layers
together are `layer, …, deep_start - 1`. -/
theorem gatheredFrom_cover (p : Plan) (hg : 1 ≤ p.maxG) :
    ∀ fuel layer, p.deepStart - layer ≤ fuel →
      ∀ x ∈ p.gatheredFrom fuel layer, layer ≤ x.1 ∧ 1 ≤ x.2 ∧ x.1 + x.2 ≤ p.deepStart
  | 0, _, _, x, hx => by simp [gatheredFrom] at hx
  | fuel + 1, layer, h, x, hx => by
    simp only [gatheredFrom] at hx
    split at hx
    · rcases List.mem_cons.1 hx with rfl | hx
      · simp only; omega
      · have := gatheredFrom_cover p hg fuel _ (by omega) x hx
        omega
    · simp at hx

end Plan

end ProverAsm.Model.Ntt

end
