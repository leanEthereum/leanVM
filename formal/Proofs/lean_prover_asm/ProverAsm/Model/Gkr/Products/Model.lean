module

public import ProverAsm.Model.Gkr.Vertical.Base

/-!
# The batched grand products' prover, as the Rust runs it

`gkr::prove_products_with` (`crates/prover/lean_vm_core/src/gkr.rs`) on the `x86v3clmul` tier
(AVX2 and VPCLMULQDQ, no AVX-512, so no `two_rounds`): the levels of the three trees
(`build_layers`, `next_level`, `products_into`), stored as prefixes of the logical levels, every
entry past them the identity; then per layer the combiner, and either the binary root layer or a
radix-four layer's sumcheck on `QuaternaryLayerState`s (`LayerState`), whose round messages and
folds skip the runs of identity rows (`coarsen`, `runs`) and weight their pairs by a split
equality table (`SplitEq::sum`).

The vertical kernels (`gkr::vertical`, eight pairs of rows at a time, transposed) are a callee,
`VerticalKernels`, given by its contract `VerticalKernels.Sound`. The thread count enters only
through the window sizes (`windowRows`), a parameter `threads` of every kernel.

Each `parallel::*` site is modeled as the sequential loop over its tasks in order:
* `sum_tasks` (`sumTasks`): the tasks' messages are combined by `add4`, a sum in characteristic
  two (XOR of the limbs), associative and commutative, so the pool's reduction order is immaterial;
* `next_level` and `fold_scalar` (`parallel::chunks_mut`): each task writes only its own chunk of
  the output, the chunks disjoint and covering;
* `fold_and_message_scalar`: each task writes rows `2·first .. end_row` of the output, disjoint
  across tasks and covering, and returns its message, combined as `sum_tasks`'.

An unreduced product (`F192Unreduced`) is modeled by its reduction: the reduction is additive and
multiplicative, so a sum of unreduced products reduces to the sum of the products.
-/

@[expose] public section

namespace ProverAsm.Model.Gkr

open LeanVM.Parameters LeanVM.Prover

/-! ## Constants and windows -/

/-- `PAR_THRESHOLD`. -/
def parThreshold : Nat := 2 ^ 11

/-- `VERTICAL_ROWS`: below this logical height a layer runs the scalar kernels. -/
def verticalRows : Nat := 2 ^ 10

/-- `window_rows`: `⌈total / (16·threads)⌉`, clamped to `64 ..= 1024`. -/
def windowRows (threads total : Nat) : Nat :=
  max 64 (min (2 ^ 10) ((total + 16 * threads - 1) / (16 * threads)))

theorem windowRows_pos (threads total : Nat) : 0 < windowRows threads total := by
  unfold windowRows; omega

/-! ## Levels -/

/-- The product of entries `4i … 4i + 3`, as `mul2` then one product: `(c₀·c₁)·(c₂·c₃)`. -/
def prod4 (c : Array E) (i : Nat) : E :=
  c.getD (4 * i) 0 * c.getD (4 * i + 1) 0 * (c.getD (4 * i + 2) 0 * c.getD (4 * i + 3) 0)

/-- The vertical kernels (`gkr::vertical`), a callee of this model. `Grp` is a group of eight
pairs of rows as the fold writes it. -/
structure VerticalKernels where
  Grp : Type
  /-- `vertical::products_into(current, out)`, `out` of `current.size / 4` slots: the products it
  wrote, the first `done` slots. -/
  productsInto : Array E → Array E
  /-- `vertical::message(values, ones, eq)`. -/
  message : Array E → List (Nat × Nat) → SplitEq → Msg
  /-- `vertical::fold` on the three trees' inputs (rows, or groups the previous fold wrote; with
  their runs of identity rows): the messages and the groups written. -/
  fold : (Fin 3 → (Array E ⊕ Array Grp) × List (Nat × Nat)) → E → SplitEq →
    (Fin 3 → Msg) × (Fin 3 → Array Grp)
  /-- `vertical::to_rows(groups, ones)`. -/
  toRows : Array Grp → List (Nat × Nat) → Array E

/-- The rows an input of the vertical fold holds: its row table, or the rows of its groups. -/
def VerticalKernels.rowsOf (V : VerticalKernels) (d : Array E ⊕ Array V.Grp)
    (ones : List (Nat × Nat)) : Array E :=
  match d with
  | .inl v => v
  | .inr g => V.toRows g ones

/-- **The vertical kernels' contract**, what this model assumes of its callee:
* `products_into` writes a prefix of the products of the four-tuples;
* `message` on a row table that represents `T` (`Rep`) is `T`'s message;
* `fold` on three inputs that represent `Tₜ` writes groups whose rows represent the folded tables,
  their identity runs coarsened, and returns the folded tables' messages;
* `to_rows` of no groups is no rows (`leave_groups` reads no groups as the row table).
The layer has `2^(|vars| + 1)` pairs for `message` and `2^(|vars| + 2)` for `fold`, and at least
three variables weight a pair (the kernels run from `VERTICAL_ROWS` logical rows). -/
structure VerticalKernels.Sound (V : VerticalKernels) : Prop where
  productsInto : ∀ c : Array E, (V.productsInto c).size ≤ c.size / 4 ∧
    ∀ i < (V.productsInto c).size, (V.productsInto c).getD i 0 = prod4 c i
  message : ∀ (v : Array E) (ones : List (Nat × Nat)) (vars : List E) (x : E),
    Rep v ones (2 * 2 ^ vars.length) → Sorted ones → 3 ≤ vars.length →
    V.message v ones (SplitEq.new vars) = msg4 (treeRound (fullT v (2 * 2 ^ vars.length)) (x :: vars))
  toRows_empty : ∀ ones, V.toRows #[] ones = #[]
  fold : ∀ (inputs : Fin 3 → (Array E ⊕ Array V.Grp) × List (Nat × Nat)) (r : E) (vars : List E)
    (x : E), (∀ t, Rep (V.rowsOf (inputs t).1 (inputs t).2) (inputs t).2 (4 * 2 ^ vars.length) ∧
      Sorted (inputs t).2) → 3 ≤ vars.length → ∀ t,
    let T := foldStride 2 r (fullT (V.rowsOf (inputs t).1 (inputs t).2) (4 * 2 ^ vars.length))
    let R := V.toRows ((V.fold inputs r (SplitEq.new vars)).2 t) (coarsen (inputs t).2 1)
    Rep R (coarsen (inputs t).2 1) (2 * 2 ^ vars.length) ∧ fullT R (2 * 2 ^ vars.length) = T ∧
      (V.fold inputs r (SplitEq.new vars)).1 t = msg4 (treeRound T (x :: vars))

/-- `products_into`: the vertical kernel's leading products, the rest one row at a time. -/
def productsInto (V : VerticalKernels) (current : Array E) : Array E :=
  let done := V.productsInto current
  done ++ Array.ofFn (n := current.size / 4 - done.size) fun k ↦ prod4 current (done.size + k.1)

/-- `next_level`'s rows per task. -/
def nextLevelRows : Nat := 2 ^ 9

/-- `next_level`: the product of each four-tuple, an incomplete last one padded with the identity.
From `PAR_THRESHOLD` full rows, in tasks of `2^9` rows (`parallel::chunks_mut`), each staged
(`products_into`) then copied to its chunk. -/
def nextLevel (V : VerticalKernels) (current : Array E) : Array E :=
  let fullRows := current.size / 4
  let body :=
    if parThreshold ≤ fullRows then
      (List.range ((fullRows + nextLevelRows - 1) / nextLevelRows)).foldl (fun acc task ↦
        let start := 4 * nextLevelRows * task
        let len := min nextLevelRows (fullRows - nextLevelRows * task)
        acc ++ productsInto V (current.extract start (start + 4 * len))) #[]
    else productsInto V (current.extract 0 (4 * fullRows))
  if current.size % 4 = 0 then body
  else
    let child := fun i ↦ current.getD (4 * fullRows + i) 1
    body.push (child 0 * child 1 * (child 2 * child 3))

/-- A tree's leaves (`Leaves`): the values, the two levels above them as the leaf builder formed
them, and the runs of identity leaves. -/
structure Leaves where
  values : Array E
  fours : Array E
  sixteens : Array E
  ones : List (Nat × Nat)

/-- `build_layers`'s climb: `next_level` two levels at a time while two more fit below `mu`, within
`fuel` steps. -/
def climbLayers (V : VerticalKernels) (mu : Nat) :
    Nat → Array (Array E) → Nat → Array (Array E) × Nat
  | 0, layers, level => (layers, level)
  | fuel + 1, layers, level =>
    if level + 2 ≤ mu then
      climbLayers V mu fuel (layers.set! (level + 2) (nextLevel V (layers.getD level #[]))) (level + 2)
    else (layers, level)

/-- `build_layers`: levels `0, 2, 4, …` (the leaf builder's two first), and the root level `mu`
when `mu` is odd, from the one or two nodes below it. Every other level stays empty. -/
def buildLayers (V : VerticalKernels) (l : Leaves) (mu : Nat) : Array (Array E) :=
  let layers := (Array.replicate (mu + 1) #[]).set! 0 l.values
  let given := [(2, l.fours), (4, l.sixteens)].foldl (fun (acc : Array (Array E) × Nat) gb ↦
    if gb.1 ≤ mu then (acc.1.set! gb.1 gb.2, gb.1) else acc) (layers, 0)
  let (layers, level) := climbLayers V mu mu given.1 given.2
  if level < mu then
    let below := layers.getD level #[]
    -- `[root]` or `[left, right]`; the Rust panics otherwise, which a level of at most two nodes
    -- never is.
    layers.set! mu (if below.size = 1 then #[below.getD 0 0] else #[below.getD 0 0 * below.getD 1 0])
  else layers

/-! ## Runs of identity rows -/

/-- `runs`' iteration from row `pos`, with the runs of `ones` not yet passed. -/
def runsFrom (stop : Nat) : Nat → Nat → List (Nat × Nat) → List ((Nat × Nat) × Bool)
  | 0, _, _ => []
  | fuel + 1, pos, ones =>
    if stop ≤ pos then []
    else match ones with
      | r :: rs =>
        if r.1 ≤ pos then ((pos, min r.2 stop), true) :: runsFrom stop fuel (min r.2 stop) rs
        else ((pos, min r.1 stop), false) :: runsFrom stop fuel (min r.1 stop) (r :: rs)
      | [] => [((pos, stop), false)]

/-- `runs(range, ones)`: `range` split at the edges of `ones` into maximal runs, each tagged with
whether `ones` covers it; the runs of `ones` ending before the range skipped
(`partition_point`). The fuel bounds the iterations: each passes a run of `ones` or reaches the
next one's start. -/
def runs (range : Nat × Nat) (ones : List (Nat × Nat)) : List ((Nat × Nat) × Bool) :=
  let ones := ones.dropWhile fun r ↦ r.2 ≤ range.1
  runsFrom range.2 (ones.length + (range.2 - range.1) + 1) range.1 ones

/-- `Σ` of `f` over the runs `ones` does not cover. -/
def sumOpenRuns (range : Nat × Nat) (ones : List (Nat × Nat)) (f : Nat × Nat → Msg) : Msg :=
  ((runs range ones).filter fun r ↦ !r.2).foldl (fun acc r ↦ add4 acc (f r.1)) 0

/-! ## The split equality table's sums -/

/-- `SplitEq::sum`'s blocks from `start`: per block of `2^loBits` entries, the low-weighted terms
summed, then scaled by the block's high factor; within `fuel` blocks. -/
def SplitEq.sumFrom (eq : SplitEq) (stop : Nat) (term : Nat → E → Msg) : Nat → Nat → Msg
  | 0, _ => 0
  | fuel + 1, start =>
    if start < stop then
      let block := start / 2 ^ eq.loBits
      let stop' := min stop ((block + 1) * 2 ^ eq.loBits)
      let blockSum := (List.range' start (stop' - start)).foldl
        (fun acc p ↦ add4 acc (term p (eq.lo.getD (p % 2 ^ eq.loBits) 0))) 0
      add4 (fun i ↦ eq.hi.getD block 0 * blockSum i) (eq.sumFrom stop term fuel stop')
    else 0

/-- `SplitEq::sum(range, term)`: `Σ_{p ∈ range} eq(p)·f(p)`, `term(p, w)` being `f(p)` weighted by
the low factor `w`. -/
def SplitEq.sum (eq : SplitEq) (range : Nat × Nat) (term : Nat → E → Msg) : Msg :=
  eq.sumFrom range.2 term (range.2 - range.1) range.1

/-! ## A pair's message terms -/

/-- `quartic_summand(lines, equality)`: the `eq`-weighted message terms of a pair of rows, from
each child's line `(value at 0, slope)`; the weight scales child 0's line. -/
def quarticSummand (lines : Fin 4 → E × E) (equality : E) : Msg :=
  let g0 := (lines 0).1; let s0 := (lines 0).2; let g1 := (lines 1).1; let s1 := (lines 1).2
  let g2 := (lines 2).1; let s2 := (lines 2).2; let g3 := (lines 3).1; let s3 := (lines 3).2
  let a0 := equality * g0; let d0 := equality * s0
  let right0 := g2 * g3; let right2 := s2 * s3
  let left0 := a0 * g1; let left2 := d0 * s1
  let leftAtOne := (a0 + d0) * (g1 + s1); let rightAtOne := (g2 + s2) * (g3 + s3)
  let left1 := leftAtOne + left0 + left2
  let right1 := rightAtOne + right0 + right2
  let c0 := left0 * right0; let c4 := left2 * right2
  let middle := left1 * right1; let atOne := leftAtOne * rightAtOne
  let crossEven := (left0 + left2) * (right0 + right2)
  let crossHigh := (left1 + left2) * (right1 + right2)
  ![c0 + atOne, crossEven + c0 + c4 + middle, crossHigh + middle + c4, c4]

/-- `batch`: `Σ_t λ^t message_t`, by Horner from the last tree. -/
def batch (messages : Fin 3 → Msg) (lambda : E) : Msg :=
  fun k ↦ [messages 0, messages 1, messages 2].foldr (fun m acc ↦ m k + lambda * acc) 0

/-! ## A radix-four layer -/

/-- `QuaternaryLayerState`: the rows' four children interleaved (`values`, a prefix of the
logical table, the identity past it), or the groups the vertical fold wrote (`groups`, when
nonempty), the logical row count, and the runs of rows known to be the identity. -/
structure LayerState (V : VerticalKernels) where
  values : Array E
  logicalRows : Nat
  groups : Array V.Grp
  ones : List (Nat × Nat)

namespace LayerState

variable {V : VerticalKernels}

/-- `QuaternaryLayerState::new`: the incomplete last four-tuple padded with the identity (one row
at least). -/
def new (values : Array E) (width : Nat) : LayerState V :=
  ⟨values ++ Array.replicate (4 * ((max values.size 1 + 3) / 4) - values.size) 1, width, #[], []⟩

/-- `leave_groups`: the rows back from the groups, for the scalar kernels. -/
def leaveGroups (st : LayerState V) : LayerState V :=
  if st.groups.isEmpty then st else { st with values := V.toRows st.groups st.ones, groups := #[] }

/-- The children lines of pair `pair`: `(value at 0, slope)` of each of its two rows' children,
the second row read by `hi`. -/
def lines (v : Array E) (pair : Nat) (hi : Nat → E) : Fin 4 → E × E :=
  fun c ↦ let g := v.getD (8 * pair + c.1) 0; (g, g + hi c.1)

/-- `round_message_scalar`: per window of `window_rows` full pairs (`sum_tasks`), the pairs not
in a run of identity pairs, weighted by `eq`; then an odd last row against the identity. -/
def roundMessageScalar (threads : Nat) (eq : SplitEq) (st : LayerState V) : Msg :=
  let v := st.values
  let storedRows := v.size / 4
  let fullPairs := storedRows / 2
  let summand := fun pair w ↦ quarticSummand (lines v pair fun c ↦ v.getD (8 * pair + 4 + c) 0) w
  let identity := coarsen st.ones 1
  let rows := windowRows threads fullPairs
  let window := fun index ↦
    sumOpenRuns (index * rows, min (index * rows + rows) fullPairs) identity fun run ↦
      eq.sum run summand
  let message := sumTasks ((fullPairs + rows - 1) / rows) window
  if storedRows % 2 = 0 then message
  else add4 message (eq.sum (fullPairs, fullPairs + 1) fun pair w ↦
    quarticSummand (lines v pair fun _ ↦ 1) w)

/-- `round_message`: the vertical kernel from `VERTICAL_ROWS` logical rows. -/
def roundMessage (threads : Nat) (eq : SplitEq) (st : LayerState V) : Msg :=
  if verticalRows ≤ st.logicalRows then V.message st.values st.ones eq
  else roundMessageScalar threads eq st

/-- Row `row` folded by `r`: child `c` is `v[c] + r·(v[c] + v[4 + c])`; the identity in a run of
`ones`. -/
def foldRow (v : Array E) (r : E) (row : Nat) (one : Bool) : Array E :=
  if one then #[1, 1, 1, 1]
  else Array.ofFn (n := 4) fun c ↦
    v.getD (8 * row + c) 0 + (v.getD (8 * row + c) 0 + v.getD (8 * row + 4 + c) 0) * r

/-- The rows `f row one` of `range`, in order, `one` whether a run of `identity` holds `row`: the
runs of `identity` found in one walk (`runs`), each run's rows written to its slice in turn. -/
def rowsOfRuns (f : Nat → Bool → Array E) (range : Nat × Nat) (identity : List (Nat × Nat)) :
    Array E :=
  (runs range identity).foldl (fun acc run ↦
    (List.range' run.1.1 (run.1.2 - run.1.1)).foldl (fun acc row ↦ acc ++ f row run.2) acc) #[]

/-- The folded rows `base .. base + n`. -/
def foldedRows (v : Array E) (r : E) (identity : List (Nat × Nat)) (base n : Nat) : Array E :=
  rowsOfRuns (foldRow v r) (base, base + n) identity

/-- `fold_scalar`: the full pairs of rows folded, from `PAR_THRESHOLD` of them in windows of
`window_rows` rows (`parallel::chunks_mut`; each window staged two rows at a time and published by
streaming stores), then an odd last row against the identity. -/
def foldScalar (threads : Nat) (r : E) (st : LayerState V) : LayerState V :=
  let v := st.values
  let storedRows := v.size / 4
  let fullRows := storedRows / 2
  let identity := coarsen st.ones 1
  let body :=
    if parThreshold ≤ fullRows then
      let rows := windowRows threads fullRows
      (List.range ((fullRows + rows - 1) / rows)).foldl (fun acc index ↦
        acc ++ foldedRows v r identity (index * rows) (min rows (fullRows - index * rows))) #[]
    else foldedRows v r identity 0 fullRows
  let tail :=
    if storedRows % 2 = 0 then #[]
    else Array.ofFn (n := 4) fun c ↦
      v.getD (8 * fullRows + c) 0 + (v.getD (8 * fullRows + c) 0 + 1) * r
  { st with values := body ++ tail, logicalRows := st.logicalRows / 2, ones := identity }

/-- `fold`: out of the groups, then the scalar fold. -/
def fold (threads : Nat) (r : E) (st : LayerState V) : LayerState V :=
  foldScalar threads r st.leaveGroups

/-- `fold_and_message_scalar`'s pairs per task. -/
def pairsPerTask : Nat := 16

/-- Row `row` folded by `r` into the stage: its second row the identity past the stored rows; the
identity in a run of `ones`. -/
def foldRowStaged (v : Array E) (r : E) (row : Nat) (one : Bool) : Array E :=
  if one then #[1, 1, 1, 1]
  else Array.ofFn (n := 4) fun c ↦
    let left := v.getD (8 * row + c) 0
    let right := if 8 * row + 8 ≤ v.size then v.getD (8 * row + 4 + c) 0 else 1
    left + (left + right) * r

/-- A task of `fold_and_message_scalar`: its rows `2·first .. end_row` folded into a stage of
sixteen pairs (each run of the identity written as its slice in turn, so the rows land in order
from the stage's start; the rest of the stage zero), then the next round's summands of its pairs
`first .. end` read from the stage, the identity pairs skipped. The rows it publishes, and its
message. -/
def foldAndMessageTask (r : E) (eq : SplitEq) (v : Array E) (rows pairs : Nat)
    (identity identityPairs : List (Nat × Nat)) (index : Nat) : Array E × Msg :=
  let first := index * pairsPerTask
  let stop := min (first + pairsPerTask) pairs
  let endRow := min (2 * stop) rows
  let written := rowsOfRuns (foldRowStaged v r) (2 * first, endRow) identity
  let stage := written ++ Array.replicate (8 * pairsPerTask - written.size) 0
  let summand := fun pair w ↦
    let lo := 8 * (pair - first)
    quarticSummand (lines stage (pair - first) fun c ↦
      if 2 * pair + 1 < rows then stage.getD (lo + 4 + c) 0 else 1) w
  let message := sumOpenRuns (first, stop) identityPairs fun run ↦ eq.sum run summand
  (stage.extract 0 (4 * (endRow - 2 * first)), message)

/-- `fold_and_message_scalar`: the fold and the next round's message in one pass, by tasks of
sixteen pairs of the folded rows (`sum_tasks`). -/
def foldAndMessageScalar (r : E) (eq : SplitEq) (st : LayerState V) :
    LayerState V × Msg :=
  let v := st.values
  let rows := (v.size / 4 + 1) / 2
  let identity := coarsen st.ones 1
  let identityPairs := coarsen identity 1
  let pairs := (rows + 1) / 2
  let tasks := (List.range ((pairs + pairsPerTask - 1) / pairsPerTask)).map
    (foldAndMessageTask r eq v rows pairs identity identityPairs)
  let next := tasks.foldl (fun acc t ↦ acc ++ t.1) #[]
  let message := sumTasks tasks.length fun i ↦ (tasks.getD i (#[], 0)).2
  ({ st with values := next, logicalRows := st.logicalRows / 2, ones := identity }, message)

/-- `children`: the four children of the last row. -/
def children (st : LayerState V) : Fin 4 → E := fun c ↦ st.values.getD c.1 1

end LayerState

/-- `split`: the vertical fold's view of the trees' rows, a row table or the groups the previous
fold wrote, with their runs of identity rows. -/
def verticalInputs {V : VerticalKernels} (trees : Fin 3 → LayerState V) :
    Fin 3 → (Array E ⊕ Array V.Grp) × List (Nat × Nat) := fun t ↦
  ((if (trees t).groups.isEmpty then .inl (trees t).values else .inr (trees t).groups), (trees t).ones)

/-- `fold_and_message`: the vertical fold of the three trees from `VERTICAL_ROWS` logical rows
(the first tree's), their rows left in groups; otherwise out of the groups and the scalar kernels,
tree by tree. -/
def foldAndMessage (V : VerticalKernels) (trees : Fin 3 → LayerState V) (r : E)
    (eq : SplitEq) : (Fin 3 → LayerState V) × (Fin 3 → Msg) :=
  if verticalRows ≤ (trees 0).logicalRows then
    let out := V.fold (verticalInputs trees) r eq
    (fun t ↦ ⟨#[], (trees t).logicalRows / 2, out.2 t, coarsen (trees t).ones 1⟩, out.1)
  else
    let res := fun t ↦ ((trees t).leaveGroups).foldAndMessageScalar r eq
    (fun t ↦ (res t).1, fun t ↦ (res t).2)

/-! ## The prover -/

/-- The result: the shared point and the leaves' values there (`Products`). -/
structure Products where
  point : List E
  values : Fin 3 → E

/-- `interp(lo, hi, t)`. -/
def interp (lo hi t : E) : E := lo + t * (lo + hi)

/-- `log2_ceil_usize`. -/
def log2Ceil (n : Nat) : Nat := if n ≤ 1 then 0 else Nat.log2 (n - 1) + 1

/-- A radix-four layer's sumcheck rounds from round `round` of `roundCount`: the batched message
on the wire (`c1` in place of `q(0) + q(1)`), the challenge, then the fused fold and next
messages, or the fold alone after the last round. The trees and the challenges. -/
def rounds (V : VerticalKernels) (threads : Nat) (point : List E) (lambda : E) (roundCount : Nat) :
    Nat → (Fin 3 → LayerState V) → (Fin 3 → Msg) → Script ((Fin 3 → LayerState V) × List E)
  | 0, trees, _ => .ret (trees, [])
  | left + 1, trees, messages =>
    let round := roundCount - (left + 1)
    let coeffs := batch messages lambda
    (Script.sendList [coeffs 0 + coeffs 1 + coeffs 2 + coeffs 3, coeffs 1, coeffs 2, coeffs 3]).bind
      fun _ ↦ Script.sampleE.bind fun challenge ↦
    let next :=
      if round + 1 < roundCount then
        foldAndMessage V trees challenge (SplitEq.new (point.drop (2 + round)))
      else (fun t ↦ (trees t).fold threads challenge, messages)
    (rounds V threads point lambda roundCount left next.1 next.2).bind fun res ↦
      .ret (res.1, challenge :: res.2)

/-- The binary root layer `layer` (odd): the combiner, each tree's two children (the second the
identity when the level stores one), one challenge; the point and the values there. -/
def binaryLayer (layers : Fin 3 → Array (Array E)) (layer : Nat) : Script (List E × (Fin 3 → E)) :=
  Script.sampleE.bind fun _ ↦
  let tails := fun t ↦
    let below := (layers t).getD (layer - 1) #[]
    if below.size = 2 then (below.getD 0 0, below.getD 1 0) else (below.getD 0 0, 1)
  (Script.sendList [(tails 0).1, (tails 0).2, (tails 1).1, (tails 1).2, (tails 2).1,
    (tails 2).2]).bind fun _ ↦
  Script.sampleE.bind fun challenge ↦
  .ret ([challenge], fun t ↦ interp (tails t).1 (tails t).2 challenge)

/-- A radix-four layer `layer` (even), from the point `point`: the combiner, the trees on the
level two below (their identity rows from the leaves' runs), the first messages, the rounds, the
trees' children, two challenges; the point and the values there. -/
def quaternaryLayer (V : VerticalKernels) (threads mu : Nat)
    (identities : Fin 3 → List (Nat × Nat)) (layers : Fin 3 → Array (Array E)) (layer : Nat)
    (point : List E) : Script (List E × (Fin 3 → E)) :=
  Script.sampleE.bind fun lambda ↦
  let roundCount := mu - layer
  let trees : Fin 3 → LayerState V := fun t ↦
    { (LayerState.new ((layers t).getD (layer - 2) #[]) (2 ^ roundCount) : LayerState V) with
      ones := coarsen (identities t) layer }
  let messages : Fin 3 → Msg :=
    if 0 < roundCount then fun t ↦ (trees t).roundMessage threads (SplitEq.new (point.drop 1))
    else 0
  (rounds V threads point lambda roundCount roundCount trees messages).bind fun res ↦
  let ch := fun t ↦ (res.1 t).children
  (Script.sendList ((List.finRange 3).flatMap fun t ↦ (List.finRange 4).map (ch t))).bind fun _ ↦
  Script.sampleE.bind fun low ↦ Script.sampleE.bind fun high ↦
  .ret (low :: high :: res.2,
    fun t ↦ interp (interp (ch t 0) (ch t 1) low) (interp (ch t 2) (ch t 3) low) high)

/-- The loop over layers from `layer` down: a binary layer first when `layer` is odd, radix-four
layers after; the point and the values at the end. -/
def layersFrom (V : VerticalKernels) (threads mu : Nat) (identities : Fin 3 → List (Nat × Nat))
    (layers : Fin 3 → Array (Array E)) : Nat → List E → (Fin 3 → E) → Script Products
  | 0, point, values => .ret ⟨point, values⟩
  | 1, _, _ => (binaryLayer layers 1).bind fun r ↦
    layersFrom V threads mu identities layers 0 r.1 r.2
  | n + 2, point, _ =>
    if n % 2 = 1 then
      (binaryLayer layers (n + 2)).bind fun r ↦ layersFrom V threads mu identities layers (n + 1) r.1 r.2
    else
      (quaternaryLayer V threads mu identities layers (n + 2) point).bind fun r ↦
        layersFrom V threads mu identities layers n r.1 r.2

/-- **`prove_products_with`** on the AVX2 tier: the depth of the first tree, the trees' levels,
the shared root and the third tree's, then the layers from the root down. The Rust asserts every
tree nonempty and within `2^mu` leaves, and the first two roots equal; the model does not check. -/
def proveProducts (V : VerticalKernels) (threads : Nat) (leaves : Fin 3 → Leaves) :
    Script Products :=
  let mu := log2Ceil (leaves 0).values.size
  let layers := fun t ↦ buildLayers V (leaves t) mu
  let roots := fun t ↦ ((layers t).getD mu #[]).getD 0 0
  (Script.sendE (roots 0)).bind fun _ ↦ (Script.sendE (roots 2)).bind fun _ ↦
    layersFrom V threads mu (fun t ↦ (leaves t).ones) layers mu [] roots

end ProverAsm.Model.Gkr

end
