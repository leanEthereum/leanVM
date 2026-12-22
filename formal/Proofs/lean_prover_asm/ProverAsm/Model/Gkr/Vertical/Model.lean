module

public import ProverAsm.Model.Gkr.Vertical.Base

/-!
# The vertical GKR kernels, as the Rust runs them

`mod vertical` of `crates/prover/lean_vm_core/src/gkr.rs`, as the `x86v3clmul` tier compiles it
(AVX2 and VPCLMULQDQ, no AVX-512): a layer's rows taken eight pairs at a time, transposed, so that
every product is lane-wise. A row is four children; sixteen rows `16g … 16g + 15` are group `g`
(`Group`), its vector `4h + c` holding in lane `p` child `c` of row `16g + 2p + h`: entry
`64g + 8p + 4h + c` of the row table, pair `8g + p`'s low row (`h = 0`) or high row (`h = 1`).

A `F192x8` is two `F192x4` halves (`f192x8`'s AVX2 arm), and the message kernel (`addMessage`) runs
on one half after the other. Its products are unreduced and summed over the lanes (`mulSum`, the
`Sum4` sums reduced by `reduce`); the model keeps the field value of that sum, the bit-level
reduction being the field library's. A field element is the specification's `E`, a lane vector a
function from the lanes.

* `message`: a row table's round message (`vertical::message`), tasks of `TASK` groups, each
  summing its groups' pairs under one high `eq` factor at a time (`Message`).
* `fold`: the three trees' rows folded by the challenge, and the next round's messages
  (`vertical::fold`), the output groups `none` where the Rust leaves them unwritten (their rows the
  identity).
* `toRows`: the groups back to a row table (`vertical::to_rows`).
* `productsInto`: the products of the leading multiple of sixteen four-tuples
  (`vertical::products_into`).

The parallel sites are the sequential loop over their tasks in order: `sum_tasks` in `message` and
`parallel::map_reduce` in `fold` add the tasks' messages (XOR, exact, so in any order and grouping),
and the tasks of `fold` write disjoint groups of the outputs.
-/

@[expose] public section

namespace ProverAsm.Model.Gkr.Vertical

open LeanVM.Parameters LeanVM.Prover

/-! ## Lanes -/

/-- `F192x4`: four lanes. -/
abbrev F192x4 := Fin 4 → E

/-- `F192x8`: eight lanes. -/
abbrev F192x8 := Fin 8 → E

/-- A group: eight pairs of rows, `g[4h + c]` lane `p` child `c` of row `2p + h`. -/
abbrev Group := Fin 8 → F192x8

/-- A lane-wise product (`F192x4`'s and `F192x8`'s `Mul`), written per lane so that the compiled
checks multiply with the field's fast form (`vmul_eq`). -/
def vmul {n : Nat} (a b : Fin n → E) : Fin n → E := fun p ↦ a p * b p

theorem vmul_eq {n : Nat} (a b : Fin n → E) : vmul a b = a * b := rfl

/-- `F192x8::splat`. -/
def splat (e : E) : F192x8 := fun _ ↦ e

/-- `F192x8::halves`: lanes `0..4` and `4..8`. -/
def halves (x : F192x8) : Fin 2 → F192x4 := fun h p ↦ x ⟨4 * h.1 + p.1, by omega⟩

/-- `F192x4::mul_sum`: the lanes' products, summed, `Σ_i a_i·b_i` over the four lanes (`Sum4`,
unreduced in the Rust); lane B's `F192x4.mulSum` (`SeqX4.mulSum_spec`) is its machine-level form. -/
def mulSum (a b : F192x4) : E := a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3

/-- `F192x8::even_odd`: `([a0, a2, a4, a6, b0, b2, b4, b6], [a1, a3, a5, a7, b1, b3, b5, b7])`. -/
def evenOdd (a b : F192x8) : F192x8 × F192x8 :=
  let pick (parity : Nat) (hp : parity < 2) : F192x8 := fun i ↦
    if h : i.1 < 4 then a ⟨2 * i.1 + parity, by omega⟩ else b ⟨2 * (i.1 - 4) + parity, by omega⟩
  (pick 0 (by omega), pick 1 (by omega))

/-- `F192x8::load_runs`: eight runs of eight consecutive elements, transposed: vector `j` lane `p`
is `src[8p + j]`. -/
def loadRuns (src : Nat → E) : Group := fun j p ↦ src (8 * p.1 + j.1)

/-- A lane vector computed once, as a register holds it: the identity (`memo_eq`), which keeps the
compiled checks from recomputing a vector at each read. -/
def memo {n : Nat} (x : Fin n → E) : Fin n → E :=
  let a := Array.ofFn x
  fun i ↦ a.getD i.1 0

/-- A group computed once (`memoGroup_eq`). -/
def memoGroup (g : Group) : Group :=
  let a := Array.ofFn fun j ↦ memo (g j)
  fun j ↦ a.getD j.1 0

theorem memo_eq {n : Nat} (x : Fin n → E) : memo x = x := by
  funext i
  simp [memo, Array.getD_eq_getD_getElem?]

theorem memoGroup_eq (g : Group) : memoGroup g = g := by
  funext j
  simp [memoGroup, Array.getD_eq_getD_getElem?, memo_eq]

/-- The identity group. -/
def onesGroup : Group := fun _ _ ↦ 1

/-! ## Runs and loads -/

/-- `covered`: whether `ones` covers `s..e`; the run found by `partition_point` (the leading runs
that start at or before `s`, the predicate partitioned when `ones` is sorted) ends at or after
`e`. -/
def covered (ones : List (Nat × Nat)) (s e : Nat) : Bool :=
  let i := (ones.takeWhile fun r ↦ r.1 ≤ s).length
  0 < i && e ≤ (ones.getD (i - 1) (0, 0)).2

/-- `load`: group `g` of a row table, the identity past its end (both of the Rust's arms). -/
def load (values : Array E) (g : Nat) : Group := memoGroup (loadRuns fun k ↦ values.getD (64 * g + k) 1)

/-! ## The message kernel -/

/-- `add_message`: the `eq`-weighted message terms of a half group's four pairs added to `acc`. The
weight scales child 0's line, and with it every product. -/
def addMessage (g : Fin 8 → F192x4) (eq : F192x4) (acc : Msg) : Msg :=
  let a0 := memo (vmul eq (g 0))
  let d0 := memo (vmul eq (g 0 + g 4))
  let left0 := memo (vmul a0 (g 1))
  let left2 := memo (vmul d0 (g 1 + g 5))
  let left1 := memo (vmul (a0 + d0) (g 5) + left0 + left2)
  let right0 := memo (vmul (g 2) (g 3))
  let right2 := memo (vmul (g 2 + g 6) (g 3 + g 7))
  let right1 := memo (vmul (g 6) (g 7) + right0 + right2)
  let c0 := mulSum left0 right0
  let c4 := mulSum left2 right2
  let middle := mulSum left1 right1
  let atOne := mulSum (left0 + left1 + left2) (right0 + right1 + right2)
  let crossEven := mulSum (left0 + left2) (right0 + right2)
  let crossHigh := mulSum (left1 + left2) (right1 + right2)
  ![acc 0 + (c0 + atOne), acc 1 + (crossEven + c0 + c4 + middle), acc 2 + (crossHigh + middle + c4),
    acc 3 + c4]

/-- `Message`: a task's message, the group sums under the high `eq` factor of `block`, flushed
into `total` when it changes. -/
structure Message where
  block : Nat
  sums : Msg
  total : Msg

/-- `Message::new`. -/
def Message.new (eq : SplitEq) (first : Nat) : Message := ⟨first / 2 ^ (eq.loBits - 3), 0, 0⟩

/-- `Message::flush`: the sums, scaled by the block's high factor, added to the total. -/
def Message.flush (eq : SplitEq) (m : Message) : Message :=
  ⟨m.block, 0, add4 m.total fun i ↦ eq.hi.getD m.block 0 * m.sums i⟩

/-- `Message::add`: group `g`'s pairs, its two halves one after the other, each lane weighted by
its low `eq` factor. -/
def Message.add (eq : SplitEq) (m : Message) (g : Nat) (group : Group) : Message :=
  let shift := eq.loBits - 3
  let m := if g / 2 ^ shift ≠ m.block then { Message.flush eq m with block := g / 2 ^ shift } else m
  let e := halves (eq.lo8 (g % 2 ^ shift))
  let h := fun j ↦ halves (group j)
  let sums := addMessage (fun j ↦ h j 0) (e 0) m.sums
  { m with sums := addMessage (fun j ↦ h j 1) (e 1) sums }

/-- `Message::finish`. -/
def Message.finish (eq : SplitEq) (m : Message) : Msg := (Message.flush eq m).total

/-- `TASK`: groups per parallel task. -/
def TASK : Nat := 32

/-- `message`: the round message of a row table, identity pairs skipped by whole groups. -/
def message (values : Array E) (ones : List (Nat × Nat)) (eq : SplitEq) : Msg :=
  let groups := (values.size + 63) / 64
  sumTasks ((groups + TASK - 1) / TASK) fun task ↦
    let first := task * TASK
    ((List.range' first (min (first + TASK) groups - first)).foldl
      (fun m g ↦ if covered ones (16 * g) (16 * g + 16) then m else m.add eq g (load values g))
      (Message.new eq first)).finish eq

/-! ## The fold -/

/-- `fold_pairs`: sixteen pairs, `a`'s then `b`'s, folded by `r` into the eight pairs their
sixteen rows make. -/
def foldPairs (a b : Group) (r : F192x8) : Group :=
  let fold (g : Group) (c : Fin 4) : F192x8 :=
    g ⟨c.1, by omega⟩ + vmul r (g ⟨c.1, by omega⟩ + g ⟨4 + c.1, by omega⟩)
  memoGroup fun j ↦
    if h : j.1 < 4 then (evenOdd (fold a ⟨j.1, h⟩) (fold b ⟨j.1, h⟩)).1
    else (evenOdd (fold a ⟨j.1 - 4, by omega⟩) (fold b ⟨j.1 - 4, by omega⟩)).2

/-- `Data`: a layer's rows, a row table or the groups `fold` wrote (`none` where it did not). -/
inductive Data where
  | rows (values : Array E)
  | groups (groups : Array (Option Group))

/-- `Input`: a layer's rows with the runs known to be the identity. -/
structure Input where
  data : Data
  ones : List (Nat × Nat)

/-- `Input::len`: its groups. -/
def Input.len (x : Input) : Nat :=
  match x.data with
  | .rows values => (values.size + 63) / 64
  | .groups groups => groups.size

/-- A written group, an unwritten one read as the identity (the Rust reads only written ones,
`assume_init`'s obligation). -/
def written (groups : Array (Option Group)) (g : Nat) : Group :=
  match groups[g]? with
  | some (some group) => group
  | _ => onesGroup

/-- `Input::get`: group `g`, the identity past the end or where `ones` says so. -/
def Input.get (x : Input) (g : Nat) : Group :=
  if covered x.ones (16 * g) (16 * g + 16) then onesGroup
  else match x.data with
    | .rows values => load values g
    | .groups groups => written groups g

/-- A tree's outputs and the three messages while `fold`'s tasks run. -/
structure FoldState where
  outs : Fin 3 → Array (Option Group)
  messages : Fin 3 → Msg

/-- Output group `g` of tree `t`: its input groups `2g` and `2g + 1` folded by `r`. -/
def foldGroup (inputs : Fin 3 → Input) (r : F192x8) (t : Fin 3) (g : Nat) : Group :=
  foldPairs ((inputs t).get (2 * g)) ((inputs t).get (2 * g + 1)) r

/-- One output group of a task: skipped where `ones` covers it, else folded, written, and added to
the task's message. -/
def foldStep (inputs : Fin 3 → Input) (r : F192x8) (eq : SplitEq) (ones : Fin 3 → List (Nat × Nat))
    (t : Fin 3) (acc : Array (Option Group) × Message) (g : Nat) : Array (Option Group) × Message :=
  if covered (ones t) (16 * g) (16 * g + 16) then acc
  else (acc.1.set! g (some (foldGroup inputs r t g)), acc.2.add eq g (foldGroup inputs r t g))

/-- One task of `fold`: tree `t`'s output groups from `first`, folded, written and summed. -/
def foldTask (inputs : Fin 3 → Input) (r : F192x8) (eq : SplitEq)
    (ones : Fin 3 → List (Nat × Nat)) (nOut : Fin 3 → Nat) (st : FoldState)
    (task : Fin 3 × Nat) : FoldState :=
  let res := (List.range' task.2 (min (task.2 + TASK) (nOut task.1) - task.2)).foldl
    (foldStep inputs r eq ones task.1) (st.outs task.1, Message.new eq task.2)
  ⟨Function.update st.outs task.1 res.1,
    fun u ↦ add4 (st.messages u) (if u = task.1 then res.2.finish eq else 0)⟩

/-- `fold`: every tree's rows folded by `challenge` into its output groups, in one dispatch of
tasks of `TASK` output groups, tree by tree; the next round's messages. -/
def fold (inputs : Fin 3 → Input) (challenge : E) (eq : SplitEq) :
    (Fin 3 → Array (Option Group)) × (Fin 3 → Msg) :=
  let nOut := fun t ↦ ((inputs t).len + 1) / 2
  let tasks := (List.finRange 3).flatMap fun t ↦
    (List.range ((nOut t + TASK - 1) / TASK)).map fun k ↦ (t, k * TASK)
  let ones := fun t ↦ coarsen (inputs t).ones 1
  let st := tasks.foldl (foldTask inputs (splat challenge) eq ones nOut)
    ⟨fun t ↦ Array.replicate (nOut t) none, 0⟩
  (st.outs, st.messages)

/-- `to_rows`: the rows of what `fold` wrote, `ones` the runs it skipped. -/
def toRows (groups : Array (Option Group)) (ones : List (Nat × Nat)) : Array E :=
  Array.ofFn (n := 64 * groups.size) fun i ↦
    let g := i.1 / 64
    if covered ones (16 * g) (16 * g + 16) then 1
    else written groups g ⟨i.1 % 8, by omega⟩ ⟨i.1 % 64 / 8, by omega⟩

/-! ## The products -/

/-- `products_into`: `out[i] = ∏ current[4i..4i+4]` for the leading multiple of sixteen rows, each
run of sixteen loaded transposed, its even rows' products and its odd rows' interleaved. -/
def productsInto (current : Array E) : Array E :=
  Array.ofFn (n := 16 * (current.size / 64)) fun i ↦
    let g := loadRuns fun k ↦ current.getD (64 * (i.1 / 16) + k) 0
    let product (a b c d : F192x8) := vmul (vmul a b) (vmul c d)
    let s := i.1 % 16
    if s % 2 = 0 then product (g 0) (g 1) (g 2) (g 3) ⟨s / 2, by omega⟩
    else product (g 4) (g 5) (g 6) (g 7) ⟨s / 2, by omega⟩

end ProverAsm.Model.Gkr.Vertical

end
