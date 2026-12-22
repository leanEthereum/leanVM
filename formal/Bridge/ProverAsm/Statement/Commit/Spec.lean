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
- `runLayersAt`: row `r` of lane `l` of one sub-block of `2^(N - outer)` rows after layers `first ..` (`first ≥
  outer`), the sub-block put at its place in the domain.
-/

namespace ProverAsm.Statement.Commit

open LeanVM.Parameters LeanVM.Prover

@[expose] public section

/-- The twiddle of block `block` at layer `layer` of a transform on `2^dim` positions: `Ŵ_i` at the block's
first position, `i = dim - layer - 1` (`stageTwiddles dim i`'s entry `block`). -/
def twiddleOf (dim layer block : Nat) : K := hatAt (dim - layer - 1) (block * 2 ^ (dim - layer))

/-- The stages `hi - 1` down to `lo` of the transform on `2^N` positions. -/
def stagesBetween (N lo : Nat) : Nat → Array K → Array K
  | 0, a => a
  | k + 1, a => if k < lo then a else stagesBetween N lo k (nttStage N k (stageTwiddles N k) a)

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

/-- Row `r` of lane `l` of sub-block `sub` of `2^(N - outer)` rows after the layers `first ..`: the words `buf`,
`numNtts` a row, put at the sub-block's place in the domain, zero elsewhere. -/
def runLayersAt (N numNtts first outer sub : Nat) (buf : List K) (r l : Nat) : K :=
  let rows := 2 ^ (N - outer)
  let col : Array K := Array.ofFn (n := 2 ^ N) fun p ↦
    if p.val / rows = sub then buf.getD ((p.val % rows) * numNtts + l) 0 else 0
  (stagesBetween N 0 (N - first) col).getD (sub * rows + r) 0

end

end ProverAsm.Statement.Commit
