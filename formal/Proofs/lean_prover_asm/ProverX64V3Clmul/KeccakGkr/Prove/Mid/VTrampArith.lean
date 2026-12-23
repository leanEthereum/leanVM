module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.VTrampCuts
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueModel
public import ProverAsm.FieldE.Equiv

/-!
# `AtInstance::value`'s trampoline: a step's product (x86-64)

A step of the trampoline's inner loop XORs `eq[s].mul_unreduced(sums[s][0])` into the accumulator,
`F192`'s product inlined (`x86_64::mul_unreduced`: Karatsuba's six carry-less products). The walk
from `c82` leaves the accumulator's six qwords as `σBody` has them (`d0T`, `d1T`, `d2T` over the
limbs loaded from regions `10` and `11`, `ea`, `sb`).

- `eval_d0T`, `eval_d1T`, `eval_d2T`: those terms are the qwords of `mulUnreduced` of the loaded
  limbs, XORed into the old ones;
- `acc_σBody`: **the accumulator after a step** is the old one XORed with the product.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove.VTramp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.FieldE (F192 F192Unreduced mulUnreduced mulUnreduced_eq)

@[expose] public section

/-- The accumulator's ghosts: `46`, `35`, `36`–`39`, its qwords in order. -/
def accIdx (j : Nat) : Nat := [46, 35, 36, 37, 38, 39].getD j 0

/-- The accumulator a cut's ghosts hold. -/
def accOf (g : Nat → BitVec 64) : F192Unreduced := ofQ fun j ↦ g (accIdx j)

variable [Kraken.Labels] (env : Env)

/-- `eq[s]` and `sums[s][0]`, as the walk loads them. -/
def eaOf : F192 := ⟨(ea 0).eval env, (ea 1).eval env, (ea 2).eval env⟩
def sbOf : F192 := ⟨(sb 0).eval env, (sb 1).eval env, (sb 2).eval env⟩

end

/-! ## Qwords -/

public section

theorem lane_zero (x : BitVec 128) : x.lane 64 0 = x.setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.lane, hi]

theorem lane_one (x : BitVec 128) : x.lane 64 1 = (x >>> 64).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.lane, BitVec.getLsbD_ushiftRight, hi, Nat.add_comm]

theorem lo_xor (p q : BitVec 128) : (p ^^^ q).setWidth 64 = p.setWidth 64 ^^^ q.setWidth 64 :=
  BitVec.setWidth_xor

theorem hi_xor (p q : BitVec 128) :
    ((p ^^^ q) >>> 64).setWidth 64 = (p >>> 64).setWidth 64 ^^^ (q >>> 64).setWidth 64 := by
  simp only [BitVec.ushiftRight_xor_distrib, BitVec.setWidth_xor]

variable [Kraken.Labels] (env : Env)

theorem eval_cl_lo (a b : Sym) :
    (cl .clmul a b).eval env = (BitVec.clmul (a.eval env) (b.eval env)).setWidth 64 := by
  simp only [cl, Sym.eval, BinOp.apply, ext_W64]

theorem eval_cl_hi (a b : Sym) :
    (cl .clmulhi a b).eval env = ((BitVec.clmul (a.eval env) (b.eval env)) >>> 64).setWidth 64 := by
  simp only [cl, Sym.eval, BinOp.apply, ext_W64]

theorem eval_xr (a b : Sym) : (xr a b).eval env = a.eval env ^^^ b.eval env := by
  simp only [xr, Sym.eval, BinOp.apply, low_W64, ext_W64]

/-- The product of the loaded limbs. -/
abbrev prodOf : F192Unreduced := mulUnreduced (eaOf env) (sbOf env)

theorem eval_d0T_lo (v : Sym) :
    (d0T .clmul v).eval env = v.eval env ^^^ qOf (prodOf env) 0 := by
  simp only [d0T, p12T, eval_xr, eval_cl_lo, qOf, List.getD_cons_zero, lane_zero,
    mulUnreduced_eq, lo_xor, eaOf, sbOf]
  ac_rfl

theorem eval_d0T_hi (v : Sym) :
    (d0T .clmulhi v).eval env = v.eval env ^^^ qOf (prodOf env) 1 := by
  simp only [d0T, p12T, eval_xr, eval_cl_hi, qOf, List.getD_cons_zero, List.getD_cons_succ,
    lane_one, mulUnreduced_eq, hi_xor, eaOf, sbOf]
  ac_rfl

theorem eval_d1T_lo (v : Sym) :
    (d1T .clmul v).eval env = v.eval env ^^^ qOf (prodOf env) 2 := by
  simp only [d1T, p12T, eval_xr, eval_cl_lo, qOf, List.getD_cons_zero, List.getD_cons_succ,
    lane_zero, mulUnreduced_eq, lo_xor, eaOf, sbOf]
  ac_rfl

theorem eval_d1T_hi (v : Sym) :
    (d1T .clmulhi v).eval env = v.eval env ^^^ qOf (prodOf env) 3 := by
  simp only [d1T, p12T, eval_xr, eval_cl_hi, qOf, List.getD_cons_zero, List.getD_cons_succ,
    lane_one, mulUnreduced_eq, hi_xor, eaOf, sbOf]
  ac_rfl

theorem eval_d2T_lo (v : Sym) :
    (d2T .clmul v).eval env = v.eval env ^^^ qOf (prodOf env) 4 := by
  simp only [d2T, eval_xr, eval_cl_lo, qOf, List.getD_cons_zero, List.getD_cons_succ,
    lane_zero, mulUnreduced_eq, lo_xor, eaOf, sbOf]
  ac_rfl

theorem eval_d2T_hi (v : Sym) :
    (d2T .clmulhi v).eval env = v.eval env ^^^ qOf (prodOf env) 5 := by
  simp only [d2T, eval_xr, eval_cl_hi, qOf, List.getD_cons_zero, List.getD_cons_succ,
    lane_one, mulUnreduced_eq, hi_xor, eaOf, sbOf]
  ac_rfl

/-- **The accumulator after a step**: ghosts that `σ` gives as `σBody` does hold the old
accumulator XORed with the product of the loaded limbs. -/
theorem acc_σBody {σ : List (Nat × Sym)} (hσ : ∀ q ∈ σBody, σ.lookup q.1 = some q.2) :
    accOf (gOf σ env) = uxor (accOf env.vars) (prodOf env) := by
  have hg : ∀ q ∈ σBody, gOf σ env q.1 = q.2.eval env := fun q hq ↦ by
    simp only [gOf, sv, hσ q hq, Option.getD_some]
  have h0 := hg _ (by simp [σBody] : (46, d0T .clmul (.var 46)) ∈ σBody)
  have h1 := hg _ (by simp [σBody] : (35, d0T .clmulhi (.var 35)) ∈ σBody)
  have h2 := hg _ (by simp [σBody] : (36, d1T .clmul (.var 36)) ∈ σBody)
  have h3 := hg _ (by simp [σBody] : (37, d1T .clmulhi (.var 37)) ∈ σBody)
  have h4 := hg _ (by simp [σBody] : (38, d2T .clmul (.var 38)) ∈ σBody)
  have h5 := hg _ (by simp [σBody] : (39, d2T .clmulhi (.var 39)) ∈ σBody)
  simp only at h0 h1 h2 h3 h4 h5
  rw [eval_d0T_lo] at h0
  rw [eval_d0T_hi] at h1
  rw [eval_d1T_lo] at h2
  rw [eval_d1T_hi] at h3
  rw [eval_d2T_lo] at h4
  rw [eval_d2T_hi] at h5
  rw [← ofQ_qOf (uxor _ _)]
  refine ofQ_congr fun j hj ↦ ?_
  show gOf σ env (accIdx j) = _
  have hq : ∀ q : Nat → BitVec 64, ∀ j < 6, qOf (ofQ q) j = q j := fun q j hj ↦ by
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [ofQ, qOf, ProverAsm.FieldE.lane_pair_zero, ProverAsm.FieldE.lane_pair_one]
  simp only [qOf_uxor _ _ hj, accOf, hq _ j hj]
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [accIdx, List.getD_cons_zero, List.getD_cons_succ, Sym.eval] at h0 h1 h2 h3 h4 h5 ⊢
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

end

end ProverX64V3Clmul.KeccakGkr.Prove.VTramp
