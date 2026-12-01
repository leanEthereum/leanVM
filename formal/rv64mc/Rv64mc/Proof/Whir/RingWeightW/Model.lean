/-
  Rv64mc.Proof.Whir.RingWeightW.Model

  `Model.ringWeightRust` in the steps `ring_weight`'s compiled loops take: the state after the first `j` coefficients
  (`st`), within a pass the copy with its first `t` elements squared in place (`sqList`) and the product so far
  (`prod`), a whole pass in those terms (`inner_eq`), and the limbs of a product's factor, a square and a sum in the
  code's order (`limbs_prodStep`, `limbs_squareE`, `limbs_add`).

  ## Main definitions

  * `sqList`, `prodStep`, `prod`, `st`

  ## Main results

  * `sqList_set`, `prod_succ`, `inner_eq`, `st_succ`, `st_len`, `rust_eq`, `limbs_prodStep`
-/

import Rv64mc.Model.RingSwitch
import Rv64mc.Model.Extra.Transcript

namespace Rv64mc.Proof.Whir.RingWeightW

open LeanVM.Parameters LeanVM.Protocol.Verifier

/-- The copy with its first `t` elements squared. -/
def sqList (t : Nat) (vs : List E) : List E := (vs.take t).map Model.squareE ++ vs.drop t

theorem sqList_length (t : Nat) (vs : List E) : (sqList t vs).length = vs.length := by
  simp only [sqList, List.length_append, List.length_map, List.length_take, List.length_drop]; omega

theorem sqList_zero (vs : List E) : sqList 0 vs = vs := by simp [sqList]

theorem sqList_get {t : Nat} {vs : List E} (ht : t < vs.length) :
    (sqList t vs)[t]'(by rw [sqList_length]; exact ht) = vs[t] := by
  simp only [sqList, List.getElem_append, List.length_map, List.length_take, List.getElem_drop]
  split_ifs with h
  · omega
  · congr 1; omega

theorem sqList_set {t : Nat} {vs : List E} (ht : t < vs.length) :
    (sqList t vs).set t (Model.squareE vs[t]) = sqList (t + 1) vs := by
  apply List.ext_getElem (by simp [sqList_length])
  intro i h1 h2
  rw [List.getElem_set]
  simp only [sqList_length, List.length_set] at h1 h2
  simp only [sqList, List.getElem_append, List.length_map, List.length_take, List.getElem_map, List.getElem_take,
    List.getElem_drop]
  split_ifs <;> first | rfl | (subst_vars; rfl) | omega | (congr 1; omega)

/-- A factor of the pass's product: `product * (ONE + value + challenge)`. -/
def prodStep (p : E) (vc : E × E) : E := p * (1 + vc.1 + vc.2)

/-- The pass's product after its first `t` elements, from the coefficient `c`. -/
def prod (t : Nat) (c : E) (vs rp : List E) : E := ((vs.zip rp).take t).foldl prodStep c

theorem prod_zero (c : E) (vs rp : List E) : prod 0 c vs rp = c := rfl

theorem prod_succ {t : Nat} {c : E} {vs rp : List E} (ht : t < vs.length) (htr : t < rp.length) :
    prod (t + 1) c vs rp = prodStep (prod t c vs rp) (vs[t], rp[t]) := by
  have hz : t < (vs.zip rp).length := by simp; omega
  rw [prod, prod, List.take_add_one, List.getElem?_eq_getElem hz, List.foldl_append]
  simp

/-- **A whole pass**: the product over every element and the copy squared. -/
theorem inner_eq {c : E} {vs rp : List E} (h : vs.length = rp.length) :
    Model.ringWeightInner c vs rp = (prod vs.length c vs rp, sqList vs.length vs) := by
  rw [Model.ringWeightInner_eq _ _ _ h]
  refine Prod.ext ?_ ?_
  · simp only [prod, show (vs.zip rp).take vs.length = vs.zip rp by
      rw [List.take_of_length_le (by simp)]]
    rfl
  · simp only [sqList, List.take_length, List.drop_length, List.append_nil]
    refine List.map_congr_left fun v _ => ?_
    rw [Model.squareE_eq, sq]

/-- The state after the first `j` coefficients: the total and the copy. -/
def st (rp cs r : List E) (j : Nat) : E × List E := (cs.take j).foldl (Model.ringWeightPass rp) (0, r)

theorem st_zero (rp cs r : List E) : st rp cs r 0 = (0, r) := rfl

theorem st_succ {rp cs r : List E} {j : Nat} (hj : j < cs.length) :
    st rp cs r (j + 1) = Model.ringWeightPass rp (st rp cs r j) cs[j] := by
  rw [st, st, List.take_add_one, List.getElem?_eq_getElem hj, List.foldl_append]
  rfl

theorem st_len {rp cs r : List E} (h : r.length = rp.length) (j : Nat) : (st rp cs r j).2.length = r.length := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rcases Nat.lt_or_ge j cs.length with hj | hj
    · rw [st_succ hj, Model.ringWeightPass, inner_eq (by rw [ih, h])]
      simp only [sqList_length, ih]
    · rw [st, List.take_of_length_le (by omega)]
      rw [st, List.take_of_length_le (by omega)] at ih
      exact ih

theorem rust_eq {rp cs r : List E} (h : r.length = rp.length) :
    Model.ringWeightRust r rp cs = some (st rp cs r cs.length).1 := by
  simp only [Model.ringWeightRust, h, ↓reduceIte, st, List.take_length]

/-- The factor's limbs as the code computes them: `challenge + value`, then `ONE` added to the first limb. -/
theorem limbs_prodStep (p v c : E) :
    Model.limbs (prodStep p (v, c)) =
      Model.eMul (Model.limbs p) (((Model.limbs c).1 ^^^ (Model.limbs v).1) ^^^ 1#64,
        (Model.limbs v).2 ^^^ (Model.limbs c).2) := by
  rw [prodStep, ← Model.eMul_eq, ← Model.eAdd_eq, ← Model.eAdd_eq, Model.limbs_one]
  simp only [Model.eAdd, Model.eOne]
  congr 2
  · ac_rfl
  · rw [BitVec.zero_xor]

theorem limbs_squareE (v : E) : Model.limbs (Model.squareE v) = Model.eSquare (Model.limbs v) := by
  rw [Model.squareE, Model.limbs_ofLimbsW]

/-- A sum's limbs, the second term first as the code computes it. -/
theorem limbs_add (t p : E) :
    Model.limbs (t + p) = ((Model.limbs p).1 ^^^ (Model.limbs t).1, (Model.limbs p).2 ^^^ (Model.limbs t).2) := by
  rw [← Model.eAdd_eq]; simp only [Model.eAdd, BitVec.xor_comm]

end Rv64mc.Proof.Whir.RingWeightW
