import ProverAsm.Model.Whir.StackOpen.Open
import ProverAsm.Model.Whir.StackOpen.Lift
import ProverAsm.Model.Whir.StackOpen.Project
import Fast.FieldCopy
import Fast.Copy

/-!
# The stacked opening's terms on concrete inputs

`initial_basis` on a ring claim, column claims and an out-of-domain claim, against the
specification's `basisNat`: `Σ_t A(l, t)·K_t(x)` is the batched weight at the stack position
`l·2^laneVars + x`. `Terms::project` at several thread counts and `Terms::lift` against the sums
over the kernels. Two shapes: a stack of `2^8` words in four lanes of one block, and one of
`2^12` words in two lanes of two blocks of `2^10`, with runs of equal blocks.
-/

fast_copy_modules_complete Spec.Verifier.Multilinear Spec.Verifier.RingSwitch Spec.Prover.Mle
  Spec.Prover.Whir ProverAsm.Model.Whir.StackOpen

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

def Case.basis (c : Case) (stack : Array K) : InitialBasis :=
  let lambdas := powers lam (1 + c.points.length)
  let weights := buildCoordinateWeights (Case.f ++ Case.g)
  initialBasis stack c.μ c.laneVars c.points (lambdas.drop 1) c.ringOffset
    [⟨weights.map (lambdas.headD 0 * ·), c.ringPoint⟩]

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
  let T := (c.basis stack).terms
  let P := T.project threads stack
  P.size == stack.size / 2 ^ c.laneVars * T.nTerms &&
  (List.range (stack.size / 2 ^ c.laneVars)).all fun l ↦ (Case.someTerms T).all fun t ↦
    P.getD (l * T.nTerms + t) 0 ==
      sumRange (2 ^ c.laneVars) fun x ↦ ofK (stack.getD (l * 2 ^ c.laneVars + x) 0) * T.kernel t x

/-- `lift a` is `Σ_t a[t]·K_t(x)`, at every `stride`-th offset. -/
def Case.liftOk (c : Case) (stack : Array K) (stride : Nat) : Bool :=
  let T := (c.basis stack).terms
  let a := Array.ofFn (n := T.nTerms) fun t ↦ if t.val % 3 = 1 then 0 else scalar (t.val + 77)
  let b := T.lift a
  b.size == 2 ^ c.laneVars &&
  (offsets c.laneVars stride).all fun x ↦
    b.getD x 0 == sumRange T.nTerms fun t ↦ a.getD t 0 * T.kernel t x

/-- `2^8` words, lanes of `2^6`: a column inside a lane, one spanning lanes, two sharing low
factors, and `q_keccak` spanning two lanes. -/
def small : Case where
  μ := 8
  laneVars := 6
  placements := [some ⟨3, 8⟩, some ⟨7, 128⟩, some ⟨3, 72⟩, some ⟨4, 16⟩, none, some ⟨7, 0⟩]
  columns := [⟨0, pt 1 3, 0⟩, ⟨1, pt 2 7, 0⟩, ⟨2, pt 1 3, 0⟩, ⟨3, pt 3 4, 0⟩]
  ringPoint := pt 5 7

/-- The committed lanes, `lanes` of them, of `2^laneVars` words. -/
def stackOf (laneVars lanes : Nat) : Array K :=
  Array.ofFn (n := lanes * 2 ^ laneVars) fun i ↦ K.ofBits (i.val * 0x5851f42d4c957f2d + 11)

/-- `2^12` words, lanes of `2^11` (two blocks of `2^10`): `q_keccak` inside the second block of
lane `0`, a column over the first block, one over the whole of lane `1`. -/
def big : Case where
  μ := 12
  laneVars := 11
  placements := [some ⟨10, 0⟩, some ⟨11, 2048⟩, some ⟨5, 32⟩, none, none, some ⟨10, 1024⟩]
  columns := [⟨0, pt 1 10, 0⟩, ⟨1, pt 2 11, 0⟩, ⟨2, pt 3 5, 0⟩]
  ringPoint := pt 5 10

/-- Two lanes whose blocks repeat: block `1` equals block `0`, block `3` block `2`. -/
def bigStack : Array K :=
  Array.ofFn (n := 2 * 2 ^ 11) fun i ↦ K.ofBits ((i.val / 2048) * 0x5851f42d4c957f2d + i.val % 1024 + 1)

#guard small.weightOk (stackOf 6 3) 1
#guard [1, 2, 5, 64].all (small.projectOk (stackOf 6 3))
#guard small.liftOk (stackOf 6 3) 1
#guard big.weightOk bigStack 97
#guard [1, 32].all (big.projectOk bigStack)
#guard big.liftOk bigStack 97

end ProverAsm.Model.Whir.StackOpen.Check
