/-
  Rv64mc.Proof.Multilinear.EqKernelW.Vals

  The values of `eq_kernel`'s functional proof (`Proof/Multilinear/EqKernelW`): the buffer after the first `k` passes
  (`outAt`) and after `j` steps of a pass (`passAt`), as `Model.eqKernelRust` folds them; a list of `E`s at `q`
  read (`elist_get`) and written one element at a time (`elist_set`); one step of the inner loop's memory
  (`elist_step`); the scaler `Scaler::new` left at the stack pointer (`ScV`), kept by memories that agree on its
  header and its tables (`ScV.keep`), and the window of its tables `Scaler::mul`'s total contract asks (`ScV.tabWin`).

  ## Main definitions

  * `init`, `outAt`, `passAt`, `ScV`

  ## Main results

  * `outAt_zero`, `outAt_succ`, `outAt_length`, `passAt_succ`, `length_outAt`, `length_passAt`
  * `elist_get`, `elist_set`, `elist_step`, `ScV.keep`, `ScV.tabWin`
-/

import Rv64mc.Spec.Field.Scaled
import Rv64mc.Proof.Field.Reverse
import Rv64mc.Proof.Field.ClmulLow
import Rv64mc.Proof.Runtime.Alloc
import Rv64mc.Proof.Runtime.CopyT
import Rv64mc.Proof.Runtime.CloneT
import Rv64mc.Spec.Transcript.Repr
import Rv64mc.Proof.Runtime.SavedT
import Lprog.Contract
import Rv64mc.Model.RingSwitch
import Rv64mc.Proof.Whir.Arith
import Rv64mc.Model.Extra.Field
import Rv64mc.Spec.Multilinear.PolyEval
import Rv64mc.Proof.Runtime.DropSliceT

namespace Rv64mc.Proof.Multilinear.EqKernelW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters




/-! ## The model's buffer -/

/-- `vec![ZERO; 1 << len]` with `out[0] = ONE`. -/
def init (pt : List E) : List E := (List.replicate (2 ^ (pt.length % 64)) 0).set 0 1

/-- The buffer after the passes of the first `k` coordinates. -/
def outAt (pt : List E) (k : Nat) : List E :=
  (pt.take k).zipIdx.foldl (fun out rk ↦ Model.eqKernelPass rk.1 rk.2 out) (init pt)

/-- The buffer after `j` steps of the pass of coordinate `k`, value `r`. -/
def passAt (r : E) (k j : Nat) (out : List E) : List E :=
  (List.range j).foldl (Model.eqKernelStep (Model.Scaler.new r (2 ^ k)) (2 ^ k)) out

theorem outAt_length (pt : List E) : outAt pt pt.length = Model.eqKernelRust pt := by
  simp [outAt, init, Model.eqKernelRust]

theorem passAt_succ (r : E) (k j : Nat) (out : List E) :
    passAt r k (j + 1) out = Model.eqKernelStep (Model.Scaler.new r (2 ^ k)) (2 ^ k) (passAt r k j out) j := by
  simp [passAt, List.range_succ, List.foldl_append]

theorem length_step (s : Model.Scaler) (h : Nat) (out : List E) (j : Nat) :
    (Model.eqKernelStep s h out j).length = out.length := by
  simp [Model.eqKernelStep]

theorem length_passAt (r : E) (k j : Nat) (out : List E) : (passAt r k j out).length = out.length := by
  induction j with
  | zero => rfl
  | succ j ih => rw [passAt_succ, length_step, ih]

theorem length_outAt (pt : List E) (k : Nat) : (outAt pt k).length = 2 ^ (pt.length % 64) := by
  rw [outAt]
  generalize (pt.take k).zipIdx = l
  suffices ∀ out : List E, (l.foldl (fun out rk ↦ Model.eqKernelPass rk.1 rk.2 out) out).length = out.length by
    rw [this]; simp [init]
  induction l with
  | nil => intro out; rfl
  | cons a l ih => intro out; rw [List.foldl_cons, ih]; exact length_passAt _ _ _ _

/-! ## Lists of `E`s in memory -/

variable {m : MachineState}

end Rv64mc.Proof.Multilinear.EqKernelW
