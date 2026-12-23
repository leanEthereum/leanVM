module

public import Bridge.ProverAsm.Statement.Commit.Layout

/-!
# What the commitment's entry points compute, on the specification

The values the entry points of `pcs::ntt` and `pcs::merkle` leave, as functions of the specification's
transform (`Spec/Prover/Ntt.lean`) and tree (`Spec/Prover/Run.lean`):

- `twiddleOf dim layer block`: the twiddle of block `block` at layer `layer` of a transform on `2^dim`
  positions, `Ŵ_i(x_(block·2^(i+1)))` with `i = dim - layer - 1`, the stage `nttStage` runs with it.
- `stagesBetween N lo hi a`: the stages `hi - 1` down to `lo` of the transform on `2^N` positions, each
  `nttStage` with its `stageTwiddles`. The Rust counts layers from the top: layer `ℓ` is stage `N - ℓ - 1`, so
  layers `ℓ0 .. ℓ1` are `stagesBetween N (N - ℓ1) (N - ℓ0)`.
- `laneMsg`: the message of lane `t` of an encode of a lane-major message (`Source::Lanes`, `transpose_lane_major`):
  zero for the `rowWords - nLanes` padding lanes in front, else block `rowWords - 1 - t` of the message.
- `codewordAt`: entry `r` of lane `l` of the codeword, the message of `2^(N - start)` entries repeated
  `2^start` times and every stage run: the specification's `ntt`.
- `beforeDeepAt`: the same before the layers from `deep` on.
- `stagesBetweenIn dim N lo hi a`: `stagesBetween`'s stages on `2^N` positions, each with the twiddles of the
  same layer of a transform on `2^dim` positions (`dim ≥ N`): layer `ℓ` is stage `N - ℓ - 1` of the `2^N`
  positions and takes `stageTwiddles dim (dim - ℓ - 1)`, `twiddleOf dim ℓ`'s (`AdditiveNttF64::twiddle` reads
  the table of `standard(dim)` whatever the call's `log_d`). `stagesBetweenIn N N` is `stagesBetween N`.
- `runLayersAt`: row `r` of lane `l` of one sub-block of `2^(N - outer)` rows after layers `first ..` (`first ≥
  outer`), the sub-block put at its place in the domain of `2^N` positions, with the twiddles of `standard(dim)`.
-/

namespace ProverAsm.Statement.Commit

open LeanVM.Parameters LeanVM.Prover

@[expose] public section

/-- The twiddle of block `block` at layer `layer` of a transform on `2^dim` positions: `Ŵ_i` at the block's
first position, `i = dim - layer - 1` (`stageTwiddles dim i`'s entry `block`). -/
def twiddleOf (dim layer block : Nat) : K := hatAt (dim - layer - 1) (block * 2 ^ (dim - layer))

/-- The stages `hi - 1` down to `lo` of a transform on `2^N` positions, with the twiddles of a transform on `2^dim`
positions: stage `k` (layer `N - k - 1`) takes `stageTwiddles dim (k + (dim - N))`. -/
def stagesBetweenIn (dim N lo : Nat) : Nat → Array K → Array K
  | 0, a => a
  | k + 1, a => if k < lo then a else stagesBetweenIn dim N lo k (nttStage N k (stageTwiddles dim (k + (dim - N))) a)

/-- The stages `hi - 1` down to `lo` of the transform on `2^N` positions: `stagesBetweenIn` with the table's
dimension the domain's. -/
def stagesBetween (N lo : Nat) : Nat → Array K → Array K := stagesBetweenIn N N lo

/-- Lane `t` of a row of `rowWords` words, of an encode of the lane-major message `msg` of `nLanes` blocks of
`rows` words: zero for the padding lanes in front, else block `rowWords - 1 - t`. -/
def laneMsg (msg : List K) (nLanes rowWords rows t : Nat) : Array K :=
  Array.ofFn (n := rows) fun r ↦
    if t < rowWords - nLanes then 0 else msg.getD ((rowWords - 1 - t) * rows + r.val) 0

/-- The message of `2^(N - start)` entries repeated over the `2^N` positions. -/
def replicated (N start : Nat) (lane : Array K) : Array K :=
  Array.ofFn (n := 2 ^ N) fun p ↦ lane.getD (p.val % 2 ^ (N - start)) 0

/-- **Entry `r` of lane `l` of the codeword** of the lanes' messages `lane`, each `2^(N - start)` entries, on
`2^N` positions: the specification's `ntt` of lane `l`. -/
def codewordAt (N start : Nat) (lane : Nat → Array K) (r l : Nat) : K :=
  (ntt (nttTwiddles N (N - start)) (N - start) start (lane l)).getD r 0

/-- Entry `r` of lane `l` of the codeword before its layers from `deep` on: layers `start .. deep`. -/
def beforeDeepAt (N start deep : Nat) (lane : Nat → Array K) (r l : Nat) : K :=
  (stagesBetween N (N - deep) (N - start) (replicated N start (lane l))).getD r 0

/-- Row `r` of lane `l` of sub-block `sub` of `2^(N - outer)` rows after the layers `first ..`, with the twiddles
of `standard(dim)`: the words `buf`, `numNtts` a row, put at the sub-block's place in the domain of `2^N`
positions, zero elsewhere. -/
def runLayersAt (dim N numNtts first outer sub : Nat) (buf : List K) (r l : Nat) : K :=
  let rows := 2 ^ (N - outer)
  let col : Array K := Array.ofFn (n := 2 ^ N) fun p ↦
    if p.val / rows = sub then buf.getD ((p.val % rows) * numNtts + l) 0 else 0
  (stagesBetweenIn dim N 0 (N - first) col).getD (sub * rows + r) 0

/-! ## The encode's plan (`crates/prover/pcs/src/ntt/plan.rs`)

`Plan::new(log_d = N, num_ntts, start)` on a pool of `T` threads (`parallel::num_threads()`), with the x86
constants `L2_WORDS = 2^17`, `L3_WORDS = 2^18`, `LOG_SUBS_PER_WORKER = 0`: what the window `transform` takes and
the block size it hands the sink depend on. -/

/-- `fit(words, num_ntts)`: the log of the rows a cache budget of `words` holds, at least `1`. -/
def planFit (words numNtts : Nat) : Nat := Nat.log2 (max (words / numNtts) 2)

/-- `par_log(log_d)`: from `2^12` rows on, a deep pass cuts at least one sub-block a worker, of `2^8` rows or
more. -/
def planParLog (T N : Nat) : Nat := if 12 ≤ N then min (Nat.log2 T.nextPowerOfTwo) (N - 8) else 0

/-- `deep_start(log_d, num_ntts, start)`: one L3 sub-block of layers if every layer fits one, else one L2
sub-block. -/
def planDeepStart (T N numNtts start : Nat) : Nat :=
  let deep := if N - start ≤ planFit (2 ^ 18) numNtts then planFit (2 ^ 18) numNtts else planFit (2 ^ 17) numNtts
  max (max (N - deep) (planParLog T N)) start

/-- `Plan::rebuilds_from_lanes` (`reads_lanes` and `single_gathered_pass`, `max_g = fit(L2_WORDS, num_ntts)`):
one gathered pass, from the lanes, of lane blocks of eight, leaving at least three layers. -/
def RebuildsFromLanes (T N numNtts start : Nat) : Prop :=
  let ds := planDeepStart T N numNtts start
  let maxG := planFit (2 ^ 17) numNtts
  start < ds ∧ numNtts % 8 = 0 ∧ 3 ≤ N - start - min (ds - start) maxG ∧ ds - start ≤ maxG

/-- The log of the rows of a block `transform` hands the sink: `log_task` (`max(log_sub, min(max_g, log_d -
par_log))`) if the deep pass hands rows over itself (`fuses_rows`: `0 < deep_start < log_d`), else
`log_handover_rows` (`log_d - min(log2((4 T).next_power_of_two()), log_d)`). -/
def chosenLog (T N numNtts start : Nat) : Nat :=
  let ds := planDeepStart T N numNtts start
  if 0 < ds ∧ ds < N then max (N - ds) (min (planFit (2 ^ 17) numNtts) (N - planParLog T N))
  else N - min (Nat.log2 (4 * T).nextPowerOfTwo) N

end

end ProverAsm.Statement.Commit
