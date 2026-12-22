import ProverAsm.Model.Whir.StackOpen.Open
import ProverAsm.Model.Whir.StackOpen.Lift
import ProverAsm.Model.Whir.StackOpen.Project
import ProverAsm.Fast

/-!
# The stacked opening's terms on concrete inputs

`initial_basis` on a ring claim, column claims and an out-of-domain claim, against the
specification's `basisNat`: `Σ_t A(l, t)·K_t(x)` is the batched weight at the stack position
`l·2^laneVars + x`. `Terms::project` and `Terms::lift` against the sums over the kernels on a stack
of `2^6` words in four lanes of one block, and `Terms::project` on one lane of `2^16` words, `64`
blocks of `2^10` in two ranges of `32` (`per = max(64 / 8, SWEEP)` at one thread), with runs of
equal blocks, one across the ranges. A lane of one block has one range at every thread count.
-/

fast_copy_modules_complete ProverAsm.Model.Whir.StackOpen

namespace ProverAsm.Model.Whir.StackOpen.Check

open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Verifier

def scalar (k : Nat) : E := E.ofLimbs (K.ofBits (k * 0x9e3779b97f4a7c15 + 3)) (K.ofBits (k * 31 + 1)) (K.ofBits (k ^ 5 + 7))

def pt (seed n : Nat) : List E := (List.range n).map fun i ↦ scalar (seed * 100 + i)

/-- A layout of `2^μ` words: the given placements, `q_keccak`'s at column `5`. -/
def layoutOf (μ : Nat) (placements : List (Option Placement)) : Layout :=
  { logMemory := 0, logBytecode := 0, bytecode := [], push := [], pull := [], count := [],
    placements, stackLog := μ, stackLanes := 0, tableLogHeights := [] }

/-- The specification's claims and the Rust's: the ring claim, column claims, the out-of-domain
claim. -/
structure Case where
  μ : Nat
  laneVars : Nat
  placements : List (Option Placement)
  columns : List ColumnClaim
  ringPoint : List E

def Case.layout (c : Case) : Layout := layoutOf c.μ c.placements

def Case.f : List E := pt 7 ringMapWidth
def Case.g : List E := pt 8 ringMapWidth
def Case.z (c : Case) : List E := pt 9 c.μ

def Case.descs (c : Case) : List ClaimDesc :=
  .ring c.layout 0 c.ringPoint Case.f Case.g :: c.columns.map (.column c.layout) ++ [.ood c.z 0]

def Case.points (c : Case) : List PointClaim :=
  c.columns.map (fun cl ↦
    let pl := c.layout.placement cl.column
    ⟨blockOff c.μ pl.variableCount pl.index, cl.point, cl.value⟩) ++ [⟨0, c.z, 0⟩]

def Case.ringOffset (c : Case) : Nat :=
  let pl := c.layout.placement qkeccak
  blockOff c.μ pl.variableCount pl.index

def lam : E := scalar 4242

/-- `initial_basis` with the ring map's coordinate weights `weights`. -/
def Case.basisWith (c : Case) (stack : Array K) (weights : Array E) : InitialBasis :=
  let lambdas := powers lam (1 + c.points.length)
  initialBasis stack c.μ c.laneVars c.points (lambdas.drop 1) c.ringOffset
    [⟨weights.map (lambdas.headD 0 * ·), c.ringPoint⟩]

/-- `initial_basis` as the opening calls it. -/
def Case.basis (c : Case) (stack : Array K) : InitialBasis :=
  c.basisWith stack (buildCoordinateWeights (Case.f ++ Case.g))

/-- The terms alone, which do not read the ring map's weights: `initial_basis` with arbitrary ones,
not the `192` evaluations of `Φ` that `buildCoordinateWeights` takes. -/
def Case.terms (c : Case) (stack : Array K) : Terms :=
  (c.basisWith stack (Array.ofFn (n := degreeE) fun w ↦ scalar (w.val + 500))).terms

/-- The offsets checked in a lane: every `stride`-th, and the last. -/
def offsets (laneVars stride : Nat) : List Nat :=
  ((List.range ((2 ^ laneVars + stride - 1) / stride)).map (· * stride)) ++ [2 ^ laneVars - 1]

/-- The terms checked: every claim's, and some of each ring's. -/
def Case.someTerms (T : Terms) : List Nat :=
  List.range T.ranges.length ++ T.rings.zipIdx.flatMap fun (_, i) ↦
    [0, 1, 63, 64, 127, 128, 191].map (T.ranges.length + 192 * i + ·)

/-- `Σ_t A(l, t)·K_t(x)` is `basisNat` at `l·2^laneVars + x`, at every `stride`-th offset. -/
def Case.weightOk (c : Case) (stack : Array K) (stride : Nat) : Bool :=
  let B := c.basis stack
  let T := B.terms
  let N := basisNat c.μ (powers lam (1 + c.points.length)) c.descs
  (List.range (2 ^ (c.μ - c.laneVars))).all fun l ↦ (offsets c.laneVars stride).all fun x ↦
    sumRange T.nTerms (fun t ↦ B.a.getD (l * T.nTerms + t) 0 * T.kernel t x) ==
      N.getD (l * 2 ^ c.laneVars + x) 0

/-- `project` at `threads` is `Σ_x lane(l, x)·K_t(x)`, on some terms. -/
def Case.projectOk (c : Case) (stack : Array K) (threads : Nat) : Bool :=
  let T := c.terms stack
  let P := T.project threads stack
  P.size == stack.size / 2 ^ c.laneVars * T.nTerms &&
  (List.range (stack.size / 2 ^ c.laneVars)).all fun l ↦
    let word := fun x ↦ stack.getD (l * 2 ^ c.laneVars + x) 0
    let nonzero := (List.range (2 ^ c.laneVars)).filter fun x ↦ word x != 0
    (Case.someTerms T).all fun t ↦
      P.getD (l * T.nTerms + t) 0 == nonzero.foldl (fun acc x ↦ acc + ofK (word x) * T.kernel t x) 0

/-- `lift a` is `Σ_t a[t]·K_t(x)`, at every `stride`-th offset. -/
def Case.liftOk (c : Case) (stack : Array K) (stride : Nat) : Bool :=
  let T := c.terms stack
  let a := Array.ofFn (n := T.nTerms) fun t ↦ if t.val % 3 = 1 then 0 else scalar (t.val + 77)
  let b := T.lift a
  b.size == 2 ^ c.laneVars &&
  (offsets c.laneVars stride).all fun x ↦
    b.getD x 0 == sumRange T.nTerms fun t ↦ a.getD t 0 * T.kernel t x

/-- `2^6` words, lanes of `2^4`: a column inside a lane, one spanning lanes, two sharing low
factors, and `q_keccak` spanning two lanes. -/
def small : Case where
  μ := 6
  laneVars := 4
  placements := [some ⟨2, 4⟩, some ⟨5, 32⟩, some ⟨2, 20⟩, some ⟨3, 8⟩, none, some ⟨5, 0⟩]
  columns := [⟨0, pt 1 2, 0⟩, ⟨1, pt 2 5, 0⟩, ⟨2, pt 1 2, 0⟩, ⟨3, pt 3 3, 0⟩]
  ringPoint := pt 5 5

/-- The committed lanes, `lanes` of them, of `2^laneVars` words. -/
def stackOf (laneVars lanes : Nat) : Array K :=
  Array.ofFn (n := lanes * 2 ^ laneVars) fun i ↦ K.ofBits (i.val * 0x5851f42d4c957f2d + 11)

/-- `2^16` words, one lane of `64` blocks of `2^10`, two ranges of `32` blocks: a column over block
`0`, one over blocks `32..35`, `q_keccak` over blocks `40, 41`. -/
def wide : Case where
  μ := 16
  laneVars := 16
  placements := [some ⟨10, 0⟩, some ⟨12, 32768⟩, none, none, none, some ⟨11, 40960⟩]
  columns := [⟨0, pt 1 10, 0⟩, ⟨1, pt 2 12, 0⟩]
  ringPoint := pt 5 11

/-- Runs of equal blocks: `0, 1`; `31, 32`, across the ranges; `40..42`; the others zero. A
block's words are zero but every `128`-th, so that the sums over the lane are few. -/
def wideStack : Array K :=
  Array.ofFn (n := 2 ^ 16) fun i ↦
    let b := i.val / 1024
    let s := if b < 2 then 1 else if b = 31 ∨ b = 32 then 2 else if 40 ≤ b ∧ b < 43 then 3 else 0
    if s = 0 ∨ i.val % 128 ≠ 5 then 0 else K.ofBits (s * 0x5851f42d4c957f2d + i.val % 1024 + 1)

#guard small.weightOk (stackOf 4 3) 1
#guard small.projectOk (stackOf 4 3) 1
#guard small.liftOk (stackOf 4 3) 1
#guard wide.projectOk wideStack 1

end ProverAsm.Model.Whir.StackOpen.Check
