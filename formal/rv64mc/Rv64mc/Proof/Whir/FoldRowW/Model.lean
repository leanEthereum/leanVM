/-
  Rv64mc.Proof.Whir.FoldRowW.Model

  `Model.foldRowRust` in the steps `fold_row`'s compiled loops take: the list after `j` rounds (`cur`), the list after
  `n` pairs of a round folded in place (`part`), a round as `n = len / 2` pairs then the prefix (`round_eq`), one pair
  in limbs as the code computes it (`step_store`, through `EBufW.store`), the affine combiner's limbs in the code's
  order (`limbs_aff`), and the value read back from a one-element list (`post_val`).

  ## Main definitions

  * `cur`, `part`

  ## Main results

  * `cur_succ`, `part_succ`, `part_length`, `round_eq`, `round_length`, `limbs_aff`, `step_store`, `post_val`
-/

import Rv64mc.Model.Whir
import Rv64mc.Model.Extra.Transcript
import Rv64mc.Proof.Runtime.EBufW

namespace Rv64mc.Proof.Whir.FoldRowW

open RiscvZkvm.Rv64 LeanVM.Parameters LeanVM.Protocol.Verifier

/-- The values after the first `j` rounds. -/
def cur (values : List E) (x : K) (rs : List FoldRound) (j : Nat) : List E :=
  (rs.take j).foldl (Model.foldRowRound x) values

theorem cur_succ {values : List E} {x : K} {rs : List FoldRound} {j : Nat} (hj : j < rs.length) :
    cur values x rs (j + 1) = Model.foldRowRound x (cur values x rs j) rs[j] := by
  rw [cur, cur, List.take_add_one, List.getElem?_eq_getElem hj, List.foldl_append]
  rfl

theorem cur_zero (values : List E) (x : K) (rs : List FoldRound) : cur values x rs 0 = values := rfl

theorem cur_all {values : List E} {x : K} {rs : List FoldRound} {j : Nat} (hj : rs.length = j) :
    cur values x rs j = rs.foldl (Model.foldRowRound x) values := by
  rw [cur, ← hj, List.take_length]

/-- A round's values after its first `n` pairs folded in place. -/
def part (vs : List E) (aff : E) (n : Nat) : List E := (List.range n).foldl (Model.foldRowStep aff) vs

theorem part_zero (vs : List E) (aff : E) : part vs aff 0 = vs := rfl

theorem part_succ (vs : List E) (aff : E) (n : Nat) :
    part vs aff (n + 1) = Model.foldRowStep aff (part vs aff n) n := by
  simp [part, List.range_succ, List.foldl_append]

theorem part_length (vs : List E) (aff : E) (n : Nat) : (part vs aff n).length = vs.length := by
  induction n with
  | zero => rfl
  | succ n ih => rw [part_succ, Model.foldRowStep, List.length_set, ih]

theorem round_eq (x : K) (vs : List E) (r : FoldRound) :
    Model.foldRowRound x vs r = (part vs (r.alpha + Model.mulKE r.beta x) (vs.length / 2)).take (vs.length / 2) :=
  rfl

theorem round_length (x : K) (vs : List E) (r : FoldRound) : (Model.foldRowRound x vs r).length = vs.length / 2 := by
  rw [round_eq, List.length_take, part_length]; omega

/-- The combiner `alpha + beta * x` in limbs, as the code computes it: `base_mul` of `beta`'s limbs, then `alpha`'s
    added. -/
theorem limbs_aff (r : FoldRound) (w : Word) :
    Model.limbs (r.alpha + Model.mulKE r.beta (BF64.ofBitVec w)) =
      (Model.baseMul (Model.limbs r.beta).1 w ^^^ (Model.limbs r.alpha).1,
        Model.baseMul (Model.limbs r.beta).2 w ^^^ (Model.limbs r.alpha).2) := by
  rw [← Model.eAdd_eq, Model.mulKE, Model.limbs_ofLimbsW, BF64.toBitVec_ofBitVec]
  simp only [Model.eAdd, Model.eMulK, BitVec.xor_comm]

/-- **One pair folded in place**: the two limbs `values[2n + 1] + affine * values[2n]` stored over element `n`. -/
theorem step_store {X : MachineState} {P b0 b1 : Word} {vs : List E} {aff : E} {n : Nat}
    (h : EListAt X P (vs.map Model.limbs)) (hn : 2 * n + 1 < vs.length) (h0 : b0.toNat = P.toNat + 16 * n)
    (h1 : b1.toNat = P.toNat + 16 * n + 8) {u0 u1 : Word}
    (hu0 : u0 = (Model.eMul (Model.limbs aff) (Model.limbs vs[2 * n])).1 ^^^ (Model.limbs vs[2 * n + 1]).1)
    (hu1 : u1 = (Model.eMul (Model.limbs aff) (Model.limbs vs[2 * n])).2 ^^^ (Model.limbs vs[2 * n + 1]).2) :
    EListAt ((X.setMem b0 u0).setMem b1 u1) P ((Model.foldRowStep aff vs n).map Model.limbs) := by
  have hs := Runtime.EBufW.store h (i := n) (by simp; omega) (u0, u1) h0 h1
  rw [Model.foldRowStep, List.map_set]
  convert hs using 2
  rw [List.getD_eq_getElem _ _ hn, List.getD_eq_getElem _ _ (by omega), ← Model.eAdd_eq, ← Model.eMul_eq, hu0, hu1]
  simp only [Model.eAdd, BitVec.xor_comm]

/-- The value of `fold_row` on a one-element list. -/
theorem post_val {values : List E} {x : K} {rs : List FoldRound} {v : E}
    (hl : (rs.foldl (Model.foldRowRound x) values).length = 1) (hv : Model.foldRowRust values x rs = some v) :
    v = (rs.foldl (Model.foldRowRound x) values)[0] := by
  unfold Model.foldRowRust at hv
  obtain ⟨w, hw⟩ := List.length_eq_one_iff.mp hl
  simp only [hw] at hv ⊢
  exact (Option.some.inj hv).symm

end Rv64mc.Proof.Whir.FoldRowW
