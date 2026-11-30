/-
  Rv64mc.Proof.Bytecode.EvaluateW.Model

  `Model.evaluateRust` in the limbs `E::sum`'s functional contract (`ESumBlocksW`) computes: where the sizes match,
  the value is `evalVal`, and the limbs of `evalVal` are `ESumBlocksW`'s sum over the blocks, the high weights and the
  low weights as limbs (`value_eq`), for the zip truncated to its length (`terms_take`).

  ## Main definitions

  * `evalVal`

  ## Main results

  * `evaluateRust_some`, `evaluateRust_none`, `bval_eq`, `terms_eq`, `terms_take`, `value_eq`, `length_eqKernelRust`
-/

import Rv64mc.Proof.Field.ESumBlocksW
import Rv64mc.Proof.Multilinear.EqKernelW.Vals
import Rv64mc.Model.Extra.Transcript

namespace Rv64mc.Proof.Bytecode.EvaluateW

open LeanVM.Parameters
open Rv64mc.Proof.Field.ESumBlocksW (Block bval terms)

/-- `evaluate`'s value where the sizes match: each block's value weighed by the high coordinates' eq table. -/
def evalVal (bc : Model.BytecodeRust) (pt : List E) : E :=
  ((bc.blocks.zip (Model.eqKernelRust (pt.drop (min pt.length Model.blockLog)))).map fun (block, weight) =>
    weight * Model.blockValueRust (Model.eqKernelRust (pt.take (min pt.length Model.blockLog))) block).foldl
    (· + ·) 0

theorem evaluateRust_some {bc : Model.BytecodeRust} {pt : List E} (h1 : pt.length < 64)
    (h2 : bc.len = 2 ^ pt.length) : Model.evaluateRust bc pt = some (evalVal bc pt) := by
  rw [Model.evaluateRust, ite_eq_left_iff.2 fun h => absurd ⟨h1, h2⟩ h]; rfl

theorem evaluateRust_none {bc : Model.BytecodeRust} {pt : List E} (h : ¬ (pt.length < 64 ∧ bc.len = 2 ^ pt.length)) :
    Model.evaluateRust bc pt = none := by
  rw [Model.evaluateRust, ite_eq_right_iff.2 fun h' => absurd h' h]

theorem length_eqKernelRust (pt : List E) : (Model.eqKernelRust pt).length = 2 ^ (pt.length % 64) := by
  rw [← Multilinear.EqKernelW.outAt_length, Multilinear.EqKernelW.length_outAt]

theorem eSum_map (l : List E) : Model.eSum (l.map Model.limbs) = Model.limbs (l.foldl (· + ·) 0) :=
  Model.eSum_eq l

theorem getD_limbs (LW : List E) (i : Nat) : (LW.map Model.limbs).getD i Model.eZero = Model.limbs (LW.getD i 0) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases LW[i]? <;> simp [Model.limbs_zero]

/-- **A block's value as limbs** is the model's. -/
theorem bval_eq (LW : List E) (b : Block) : bval (LW.map Model.limbs) b = Model.limbs (Model.blockValueRust LW b) := by
  have hb : ∀ mw : BitVec 64 × List (BitVec 16), Field.ESumBlockW.bterm (LW.map Model.limbs) mw =
      Model.limbs (Model.mulKE ((mw.2.map fun i => LW.getD i.toNat 0).foldl (· + ·) 0) (BF64.ofBitVec mw.1)) := by
    intro mw
    have ht : Field.ESumU16W.terms mw.2 (LW.map Model.limbs) =
        (mw.2.map fun i => LW.getD i.toNat 0).map Model.limbs := by
      simp only [Field.ESumU16W.terms, List.map_map]
      exact List.map_congr_left fun u _ => getD_limbs LW u.toNat
    rw [Field.ESumBlockW.bterm, ht, eSum_map, Model.mulKE, Model.limbs_ofLimbsW, BF64.toBitVec_ofBitVec]
  rw [bval, Model.blockValueRust, ← eSum_map, List.map_map]
  exact congrArg Model.eSum (List.map_congr_left fun mw _ => hb mw)

/-- **The terms as limbs**: each weight times its block's value, over the zip. -/
theorem terms_eq (blocks : List Block) (HW LW : List E) :
    terms blocks (HW.map Model.limbs) (LW.map Model.limbs) =
      ((blocks.zip HW).map fun (b, w) => w * Model.blockValueRust LW b).map Model.limbs := by
  induction blocks generalizing HW with
  | nil => rfl
  | cons b bs ih =>
    cases HW with
    | nil => rfl
    | cons w ws =>
      have := ih ws
      simp only [terms, bval_eq] at this
      simp only [terms, List.map_cons, List.zipWith_cons_cons, List.zip_cons_cons, bval_eq, Model.eMul_eq, this]

/-- The zip truncated to its length: the same terms. -/
theorem terms_take (blocks : List Block) (hw lw : List Model.Limbs) {n : Nat}
    (hn : n = min blocks.length hw.length) : terms (blocks.take n) (hw.take n) lw = terms blocks hw lw := by
  rw [terms, terms, ← List.take_zipWith, List.take_of_length_le (by simp [hn])]

/-- **`ESumBlocksW`'s sum is `evalVal`'s limbs**, for the eq tables of the two halves of the point. -/
theorem value_eq (bc : Model.BytecodeRust) (pt : List E) {n : Nat}
    (hn : n = min bc.blocks.length
      ((Model.eqKernelRust (pt.drop (min pt.length Model.blockLog))).map Model.limbs).length) :
    Model.eSum (terms (bc.blocks.take n)
      (((Model.eqKernelRust (pt.drop (min pt.length Model.blockLog))).map Model.limbs).take n)
      ((Model.eqKernelRust (pt.take (min pt.length Model.blockLog))).map Model.limbs)) =
      Model.limbs (evalVal bc pt) := by
  rw [terms_take _ _ _ hn, terms_eq, eSum_map]; rfl

end Rv64mc.Proof.Bytecode.EvaluateW
