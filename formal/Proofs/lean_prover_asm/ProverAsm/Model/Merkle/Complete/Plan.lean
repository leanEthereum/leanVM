module

public import Init

/-!
# The blocks the encode hands the Merkle builder

The encode (`crates/prover/pcs/src/ntt/{plan,encode,deep}.rs`) hands its rows to the builder's
`absorb` (`on_rows`) either from the deep pass, one task of `2^log_task` rows at a time
(`DeepPass::run`, `f(task << log_task, ..)`), when the plan fuses rows (`0 < deep_start < log_d`),
or else after the transform in blocks of `2^log_handover_rows` (`hand_over`). A cut tree needs
blocks of at least `2^CUT` leaves (`absorb_bytes`' assertion), and `log_handover_rows` drops below
`CUT` with enough threads; this module proves the hand-over never runs for the builder's callers.

Both callers (`whir::commit_keeping` through `encode_lane_major`, `ligero_commit_ext` through
`encode_interleaved_with`) transform from layer `start = log_inv_rate`, at least `1`
(`commit_keeping`'s assertion, and `derive_config`'s rates never decrease), and below `log_d`: the
message has at least two rows (`commit_keeping` asserts `log_n > INITIAL_FOLDING_FACTOR`; a later
level keeps at least `2` of its variables after its fold of `4`, as `derive_config` folds only
while more than `RESIDUAL_MAX_LOG = 5` remain). Its rows are at most `64` words (`row_words <=
2^INITIAL_FOLDING_FACTOR`, and `3 * 2^SUBSEQUENT_FOLDING_FACTOR = 48`). Under these, `plan_blocks`:
the plan fuses rows, so `hand_over` never takes the sink, and every block is `2^log_task` rows with
`8 <= log_task <= log_d` once the tree is cut (`log_d >= 12`), whatever the thread count.
-/

@[expose] public section

namespace ProverAsm.Model.Merkle.Plan

/-- `L2_WORDS` (x86). -/
abbrev l2Words : Nat := 2 ^ 17

/-- `L3_WORDS`. -/
abbrev l3Words : Nat := 2 ^ 18

/-- `fit(words, num_ntts)`: the rows, as a log, a budget of `words` holds, at least `2^1`. -/
def fit (words numNtts : Nat) : Nat := Nat.log2 (max (words / numNtts) 2)

/-- `par_log(log_d)` (`LOG_SUBS_PER_WORKER = 0` on x86): from `2^12` rows, a sub-block per worker. -/
def parLog (threads logD : Nat) : Nat :=
  if logD ≥ 12 then min (Nat.log2 threads.nextPowerOfTwo) (logD - 8) else 0

/-- `deep_start(log_d, num_ntts, start)`. -/
def deepStart (threads logD numNtts start : Nat) : Nat :=
  let deep := if logD - start ≤ fit l3Words numNtts then fit l3Words numNtts else fit l2Words numNtts
  max (max (logD - deep) (parLog threads logD)) start

/-- `Plan::log_task`: the rows of one deep task, as a log. -/
def logTask (threads logD numNtts start : Nat) : Nat :=
  max (logD - deepStart threads logD numNtts start) (min (fit l2Words numNtts) (logD - parLog threads logD))

/-- `Plan::fuses_rows`: the deep pass hands the rows over itself. -/
def FusesRows (threads logD numNtts start : Nat) : Prop :=
  0 < deepStart threads logD numNtts start ∧ deepStart threads logD numNtts start < logD

theorem one_le_fit (words numNtts : Nat) : 1 ≤ fit words numNtts :=
  (Nat.le_log2 (by omega)).mpr (Nat.le_max_right _ _)

theorem eleven_le_fit_l2 {numNtts : Nat} (h0 : 0 < numNtts) (h : numNtts ≤ 64) : 11 ≤ fit l2Words numNtts := by
  refine (Nat.le_log2 (by omega)).mpr (Nat.le_trans ?_ (Nat.le_max_left _ _))
  rw [Nat.le_div_iff_mul_le h0]
  show 2048 * numNtts ≤ 131072
  omega

theorem parLog_le (threads logD : Nat) (h : 12 ≤ logD) : parLog threads logD ≤ logD - 8 := by
  rw [parLog, ite_eq_left h]; exact Nat.min_le_right _ _

/-- **The encode hands a cut tree only deep tasks of at least `2^8` rows**: from a layer
`1 <= start < log_d`, rows of at most `64` words and a cut tree's `2^12` rows or more, the plan fuses
rows (`hand_over` gets no sink), and a task is `2^log_task` rows with `8 <= log_task <= log_d`, for
every thread count. -/
theorem plan_blocks (threads logD numNtts start : Nat) (hd : 12 ≤ logD) (hs : 1 ≤ start)
    (hs' : start < logD) (hn : 0 < numNtts) (hn' : numNtts ≤ 64) :
    FusesRows threads logD numNtts start ∧ 8 ≤ logTask threads logD numNtts start ∧
      logTask threads logD numNtts start ≤ logD := by
  have h3 := one_le_fit l3Words numNtts
  have h2 := eleven_le_fit_l2 hn hn'
  have hp := parLog_le threads logD hd
  unfold FusesRows logTask deepStart
  dsimp only
  generalize fit l3Words numNtts = f3 at *
  generalize fit l2Words numNtts = f2 at *
  generalize parLog threads logD = p at *
  split <;> omega

end ProverAsm.Model.Merkle.Plan

end
