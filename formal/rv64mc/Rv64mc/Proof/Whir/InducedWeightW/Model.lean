/-
  Rv64mc.Proof.Whir.InducedWeightW.Model

  `Model.inducedWeightRust` as the code computes it: per query a product folded over `point.zip what` from the
  query's weight (`prod`, one factor `step`), the products summed from `0` (`tot`), each one more by `prod_succ` and
  `tot_succ`; `rust_eq` is the answer when the point's length is `message_log` and `Subspace::new` returns, and
  `step_limbs` the factor's limbs through the code's two `base_mul`s and `E::mul`.

  ## Main definitions

  * `step`, `prod`, `qstep`, `tot`

  ## Main results

  * `step_limbs`, `prod_succ`, `tot_succ`, `rust_eq`, `new_len`
-/

import Rv64mc.Model.Whir
import Rv64mc.Model.Extra.Transcript

namespace Rv64mc.Proof.Whir.InducedWeightW

open LeanVM.Parameters

/-- One factor: `product * (1 + c * (1 + v))`. -/
def step (product : E) (cv : E × K) : E := product * (1 + Model.mulKE cv.1 (1 + cv.2))

/-- The first `j` factors of `point.zip what` folded from the weight `w`. -/
def prod (point : List E) (what : List K) (w : E) (j : Nat) : E := ((point.zip what).take j).foldl step w

/-- One query's product added to the total. -/
def qstep (s : Model.SubspaceRust) (point : List E) (total : E) (wq : E × BitVec 64) : E :=
  let what := s.at (BF64.ofBitVec wq.2)
  total + prod point what wq.1 (min point.length what.length)

/-- The total over the first `k` queries. -/
def tot (s : Model.SubspaceRust) (point qw : List E) (qs : List (BitVec 64)) (k : Nat) : E :=
  ((qw.zip qs).take k).foldl (qstep s point) 0

/-- **The factor's limbs** as the code computes them: `x = v ^ 1`, the two limbs of `c` times `x` by `base_mul`, the
    low one XORed with `1`, then `E::mul`. -/
theorem step_limbs (p c : E) (v : K) :
    Model.limbs (step p (c, v)) = Model.eMul (Model.limbs p)
      (Model.baseMul (Model.limbs c).1 (v.toBitVec ^^^ 1#64) ^^^ 1#64,
        Model.baseMul (Model.limbs c).2 (v.toBitVec ^^^ 1#64)) := by
  rw [step, ← Model.eMul_eq, ← Model.eAdd_eq, Model.limbs_one, Model.mulKE, Model.limbs_ofLimbsW,
    Model.toBitVec_add, BitVec.xor_comm (1 : K).toBitVec]
  simp only [Model.eAdd, Model.eOne, Model.eMulK, BitVec.xor_comm 1#64, BitVec.zero_xor]
  rfl

theorem prod_zero (point : List E) (what : List K) (w : E) : prod point what w 0 = w := rfl

theorem prod_succ {point : List E} {what : List K} {w : E} {j : Nat} (hp : j < point.length)
    (hw : j < what.length) : prod point what w (j + 1) = step (prod point what w j) (point[j], what[j]) := by
  have hj : j < (point.zip what).length := by simp; omega
  rw [prod, List.take_add_one, List.foldl_append, List.getElem?_eq_getElem hj]
  simp [prod]

theorem tot_zero (s : Model.SubspaceRust) (point qw : List E) (qs : List (BitVec 64)) : tot s point qw qs 0 = 0 :=
  rfl

theorem tot_succ {s : Model.SubspaceRust} {point qw : List E} {qs : List (BitVec 64)} {k : Nat}
    (hw : k < qw.length) (hq : k < qs.length) :
    tot s point qw qs (k + 1) = qstep s point (tot s point qw qs k) (qw[k], qs[k]) := by
  have hk : k < (qw.zip qs).length := by simp; omega
  rw [tot, List.take_add_one, List.foldl_append, List.getElem?_eq_getElem hk]
  simp [tot]

/-- **The answer**, when the point has `message_log` coordinates and `Subspace::new` returns `s`: the total over
    every query. -/
theorem rust_eq {ml : Nat} {qs : List (BitVec 64)} {qw point : List E} {s : Model.SubspaceRust}
    (hl : point.length = ml) (hs : Model.SubspaceRust.new ml = some s) :
    Model.inducedWeightRust ml qs qw point = some (tot s point qw qs (min qw.length qs.length)) := by
  have e : (qw.zip qs).take (min qw.length qs.length) = qw.zip qs := by
    rw [← List.length_zip]; exact List.take_length
  simp only [Model.inducedWeightRust, hl, ↓reduceIte, hs, Option.bind_eq_bind, Option.pure_def, Option.bind_some,
    tot, e]
  congr 1
  refine List.foldl_ext _ _ _ fun total wq _ => ?_
  rw [qstep, prod, ← List.length_zip, List.take_length]
  rfl

theorem loop_len : ∀ (n : Nat) (roots layer out : List K), Model.subspaceRootsLoop n roots layer = some out →
    roots.length ≤ out.length
  | 0, roots, layer, out, h => by simp only [Model.subspaceRootsLoop, Option.some.injEq] at h; rw [h]
  | n + 1, roots, layer, out, h => by
    simp only [Model.subspaceRootsLoop] at h
    split at h
    · cases h
    · have := loop_len n _ _ _ h; simp at this; omega

/-- **`Subspace::new`'s two vectors are not empty.** -/
theorem new_len {ml : Nat} {s : Model.SubspaceRust} (hs : Model.SubspaceRust.new ml = some s) :
    0 < s.roots.length ∧ 0 < s.inverses.length := by
  simp only [Model.SubspaceRust.new, Option.bind_eq_bind, Option.pure_def] at hs
  cases h : Model.subspaceRootsRust ml with
  | none => rw [h] at hs; cases hs
  | some rs =>
    rw [h, Option.bind_some, Option.some.injEq] at hs
    subst hs
    have := loop_len _ _ _ _ h
    simp only [List.length_singleton, List.length_map] at this ⊢
    omega

end Rv64mc.Proof.Whir.InducedWeightW
