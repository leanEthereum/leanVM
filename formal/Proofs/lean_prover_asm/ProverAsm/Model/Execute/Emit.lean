module

public import ProverAsm.Model.Execute.Walk
public import ProverAsm.Model.Trace.Equiv

/-!
# What each step of `walk` hands the trace

A step of `walk` (`crates/prover/lean_vm_core/src/cpu/execute.rs:984-1450`) pushes one row on the
trace: its `pc` and `fp`, the instruction at `pc`, the cells its reads count in flush order, and a
`KECCAK`'s fill limbs. `emitOf` is that row's content (`Trace.Emit`), computed from the state the
instruction runs from (past its hints and the g-power cover); `walkEmits` is the list of them over
`walk`'s passes, its recursion `walk`'s.

The cells, in each arm's flush order:

* `XOR`, `MUL`: `aa, ab, ac` (`m.read(aa)`, `m.read(ab)`, `m.put_counted(ac, ..)`);
* `SET`: its cell;
* `DEREF`: `a1, a2, a3`, `a2` the cell the pointer at `a1` and `o2` name, as the arm computes it
  (`derefTarget`);
* `JUMP`: `ac, ad, af`;
* `KECCAK`: its seventeen read cells (`cellParts`), then the `written` cells from `[o_out]`.

A `KECCAK`'s fill limbs: `fill`, the read limb that holds no lane (`isa::keccak_input`), and under
a placed write the written cells' limbs outside the value (`isa::place_value`'s fills, `placeFillsOf`).
-/

namespace ProverAsm.Model.Execute

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover

@[expose] public section

section Emit

variable {T : Type} [GPowTable T]

/-- The cell a `DEREF` through the pointer `p` names at offset `o2`, from the memory `m` past the
pointer's read, as the arm computes it (`execute.rs:1323`): the pointer's log plus `o2` when it
has a log and the sum lies below `MAX_CELLS`, else the product's log; `0` where there is none
(the arm then fails). -/
def derefFrom (m : Mem T) (p : E) (o2 : Nat) : Nat :=
  match asBase p with
  | none => 0
  | some p =>
    match m.gLogBelow p maxCells with
    | (some b, m') => if b + o2 < maxCells then b + o2 else ((m'.gLogBelow (p * g ^ o2) maxCells).1).getD 0
    | (none, m') => ((m'.gLogBelow (p * g ^ o2) maxCells).1).getD 0

/-- The cell a `DEREF` through the pointer in cell `a1` names at offset `o2`: `derefFrom` past the
pointer's read (`execute.rs:1320`). -/
def derefTarget (m : Mem T) (a1 o2 : Nat) : Nat :=
  let (p, _, m) := m.read a1
  derefFrom m p o2

/-- `isa::keccak_input`'s `fill` (`crates/isa/src/keccak.rs:121`): the read limb that holds no lane,
read `0`'s low limb in the odd layout, read `8`'s high one in the even. -/
def keccakFill (flags : KeccakFlags) (reads : List (K × K)) : K :=
  if flags.odd then (reads.getD 0 (0, 0)).1 else (reads.getD 8 (0, 0)).2

/-- The low `n` bytes of a limb as a mask. -/
def byteMask (lo hi : Nat) : UInt64 :=
  (List.range 8).foldl (fun m j ↦ if lo ≤ j ∧ j < hi then m ||| ((0xff : UInt64) <<< (8 * j).toUInt64) else m) 0

/-- `isa::place_value`'s fills (`crates/isa/src/keccak.rs:153`) for a placed write at byte `o` of
the cells of limbs `prior`: `[fill_b, part_b, part_a, fill_a]`, each the limb wholly before the value,
the part before it of the limb it starts in, the part after it of the limb it ends in, and the limb
wholly after it. -/
def placeFillsOf (prior : List (K × K)) (o : Nat) : Vector UInt64 4 :=
  let limbs : List UInt64 := prior.flatMap fun (a, b) ↦ [a.lane, b.lane]
  let stop := o + keccakValueBytes
  (List.range limbs.length).foldl (fun (f : Vector UInt64 4) k ↦
    let own := limbs.getD k 0
    let (lo, hi) := (8 * k, 8 * k + 8)
    if hi ≤ o then f.set 0 own
    else if stop ≤ lo then f.set 3 own
    else if lo < o then f.set 1 (own &&& byteMask 0 (o - lo))
    else if stop < hi then f.set 2 (own &&& byteMask (stop - lo) 8)
    else f) (Vector.replicate 4 0)

/-- The trace's part of a step: from the state `(m, r)` the instruction `op` at `r.pc` runs from,
past its hints and the g-power cover, the row's `pc`, `fp`, instruction (`prog`'s at `pc`), the
cells its reads count in flush order, and a `KECCAK`'s fill limbs. -/
def emitOf (prog : LeanIsaProgram) (m : Mem T) (r : Run) (op : Op) : Trace.Emit :=
  let fp := r.fp
  let base : Trace.Emit :=
    ⟨UInt32.ofNat r.pc, UInt32.ofNat fp, Trace.insAt prog r.pc, [], 0, Vector.replicate 4 0⟩
  match op with
  | .xor a b c | .mul a b c => { base with cells := [fp + a, fp + b, fp + c] }
  | .set o _ => { base with cells := [fp + o] }
  | .deref o1 o2 o3 _ => { base with cells := [fp + o1, derefTarget m (fp + o1) o2, fp + o3] }
  | .jump oc od of => { base with cells := [fp + oc, fp + od, fp + of] }
  | .keccak mo tail b8 cap out x flags =>
    let offsets := keccakOffsets mo tail b8 cap out x
    let reads := (List.range 17).map fun c ↦ let (o, s) := cellParts offsets c; fp + o + s
    let words := reads.map fun c ↦ ((m.word c).c0, (m.word c).c1)
    let outs := (List.range flags.written).map fun j ↦ fp + out + j
    let placed := match flags.place with
      | some c => placeFillsOf (outs.map fun a ↦ ((m.word a).c0, (m.word a).c1)) (2 * c.val)
      | none => Vector.replicate 4 0
    { base with cells := reads ++ outs, fill := (keccakFill flags words).lane, placed }

/-- The state a step's instruction runs from: past the hints at `pc` and the g-power cover, with
the bytecode count advanced (`stepAt`'s prefix); `none` if a hint fails. -/
def stepFrom (plan : Plan) (m : Mem T) (r : Run) : Option (Mem T × Run) :=
  match (plan.hintsAt r.pc).foldlM hintStep (m, r) with
  | .ok (m1, r1) =>
    some (m1.gGrow (max (r1.pc + 2) r1.fp),
      { r1 with bytecodeCount := fun i ↦ (if i = r1.pc then r1.bytecodeCount i + 1 else r1.bytecodeCount i) })
  | .error _ => none

/-- The trace's part of a pass of `walk` from `(m, r)`: `emitOf` on the state its instruction runs
from; an empty step where a hint fails (the run then fails). -/
def stepEmit (plan : Plan) (prog : LeanIsaProgram) (m : Mem T) (r : Run) : Trace.Emit :=
  match stepFrom plan m r with
  | some (m1, r1) => emitOf prog m1 r1 (plan.prog[r1.pc]!)
  | none => ⟨0, 0, .setConstant 0 0, [], 0, Vector.replicate 4 0⟩

/-- **The steps `walk` hands the trace**, in order: one `stepEmit` per pass of its loop, `walk`'s
recursion. -/
def walkEmits (plan : Plan) (prog : LeanIsaProgram) (stop : Stop) (ks : Array KeccakState)
    (m : Mem T) (r : Run) : List Trace.Emit :=
  match walkHead plan r with
  | .error _ => []
  | .ok true => []
  | .ok false =>
    if plan.reached stop r then []
    else
      match hs : walkStep plan ks m r with
      | .error _ => []
      | .ok (m', r', ks') =>
        have := walkStep_steps hs
        stepEmit plan prog m r :: walkEmits plan prog stop ks' m' r'
termination_by maxSteps - r.steps
decreasing_by omega

end Emit

end

end ProverAsm.Model.Execute
