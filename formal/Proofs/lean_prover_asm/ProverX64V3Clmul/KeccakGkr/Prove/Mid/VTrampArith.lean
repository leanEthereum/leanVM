module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.VTrampCuts
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueModel
public import ProverAsm.FieldE.Equiv

/-!
# `AtInstance::value`'s trampoline: a step's product (x86-64)

A step of the trampoline's inner loop XORs `eq[s].mul_unreduced(sums[s][0])` into the accumulator,
`F192`'s product inlined (`x86_64::mul_unreduced`: Karatsuba's six carry-less products). The walk
from a step's cut leaves the accumulator's six qwords as `σBodyOf a b ix` has them (`d0T`, `d1T`,
`d2T` over the limbs loaded from regions `a` and `b`, `limbsOf`). Stated over the regions and the
accumulator's ghosts: the trampoline's (`c82`, `σBody`) and `AtInstance::value`'s inline path's.

- `eval_d0T_lo`, …, `eval_d2T_hi`: those terms are the qwords of `mulUnreduced` of the loaded
  limbs, XORed into the old ones;
- `acc_σBodyOf`: **the accumulator after a step** is the old one XORed with the product.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove.VTramp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.FieldE (F192 F192Unreduced mulUnreduced mulUnreduced_eq)

@[expose] public section

/-- The trampoline's accumulator's ghost for qword `j`. -/
def accIdx (j : Nat) : Nat := accIx.getD j 0

/-- The accumulator ghosts `ix` hold. -/
def accOfIx (ix : List Nat) (g : Nat → BitVec 64) : F192Unreduced := ofQ fun j ↦ g (ix.getD j 0)

/-- The accumulator a cut of the trampoline's ghosts hold. -/
def accOf (g : Nat → BitVec 64) : F192Unreduced := ofQ fun j ↦ g (accIdx j)

variable [Kraken.Labels] (env : Env)

/-- The `F192` at region `r`, as the walk loads it. -/
def limbsOf (r : Nat) : F192 := ⟨(limb r 0).eval env, (limb r 1).eval env, (limb r 2).eval env⟩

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

/-- The product of the limbs loaded from regions `a` and `b`. -/
abbrev prodOf (a b : Nat) : F192Unreduced := mulUnreduced (limbsOf env a) (limbsOf env b)

theorem eval_d0T_lo (a b : Nat) (v : Sym) :
    (d0T a b .clmul v).eval env = v.eval env ^^^ qOf (prodOf env a b) 0 := by
  simp only [d0T, p12T, eval_xr, eval_cl_lo, qOf, List.getD_cons_zero, lane_zero,
    mulUnreduced_eq, lo_xor, limbsOf]
  ac_rfl

theorem eval_d0T_hi (a b : Nat) (v : Sym) :
    (d0T a b .clmulhi v).eval env = v.eval env ^^^ qOf (prodOf env a b) 1 := by
  simp only [d0T, p12T, eval_xr, eval_cl_hi, qOf, List.getD_cons_zero, List.getD_cons_succ,
    lane_one, mulUnreduced_eq, hi_xor, limbsOf]
  ac_rfl

theorem eval_d1T_lo (a b : Nat) (v : Sym) :
    (d1T a b .clmul v).eval env = v.eval env ^^^ qOf (prodOf env a b) 2 := by
  simp only [d1T, p12T, eval_xr, eval_cl_lo, qOf, List.getD_cons_zero, List.getD_cons_succ,
    lane_zero, mulUnreduced_eq, lo_xor, limbsOf]
  ac_rfl

theorem eval_d1T_hi (a b : Nat) (v : Sym) :
    (d1T a b .clmulhi v).eval env = v.eval env ^^^ qOf (prodOf env a b) 3 := by
  simp only [d1T, p12T, eval_xr, eval_cl_hi, qOf, List.getD_cons_zero, List.getD_cons_succ,
    lane_one, mulUnreduced_eq, hi_xor, limbsOf]
  ac_rfl

theorem eval_d2T_lo (a b : Nat) (v : Sym) :
    (d2T a b .clmul v).eval env = v.eval env ^^^ qOf (prodOf env a b) 4 := by
  simp only [d2T, eval_xr, eval_cl_lo, qOf, List.getD_cons_zero, List.getD_cons_succ,
    lane_zero, mulUnreduced_eq, lo_xor, limbsOf]
  ac_rfl

theorem eval_d2T_hi (a b : Nat) (v : Sym) :
    (d2T a b .clmulhi v).eval env = v.eval env ^^^ qOf (prodOf env a b) 5 := by
  simp only [d2T, eval_xr, eval_cl_hi, qOf, List.getD_cons_zero, List.getD_cons_succ,
    lane_one, mulUnreduced_eq, hi_xor, limbsOf]
  ac_rfl

/-- **The accumulator after a step**: ghosts that `σ` gives as `σBodyOf a b ix` does hold the old
accumulator XORed with the product of the limbs loaded from regions `a` and `b`. -/
theorem acc_σBodyOf {a b : Nat} {ix : List Nat} {σ : List (Nat × Sym)}
    (hσ : ∀ q ∈ σBodyOf a b ix, σ.lookup q.1 = some q.2) :
    accOfIx ix (gOf σ env) = uxor (accOfIx ix env.vars) (prodOf env a b) := by
  have hg : ∀ q ∈ σBodyOf a b ix, gOf σ env q.1 = q.2.eval env := fun q hq ↦ by
    simp only [gOf, sv, hσ q hq, Option.getD_some]
  have h0 := hg _ (by simp [σBodyOf] : (ix.getD 0 0, d0T a b .clmul (.var (ix.getD 0 0))) ∈ _)
  have h1 := hg _ (by simp [σBodyOf] : (ix.getD 1 0, d0T a b .clmulhi (.var (ix.getD 1 0))) ∈ _)
  have h2 := hg _ (by simp [σBodyOf] : (ix.getD 2 0, d1T a b .clmul (.var (ix.getD 2 0))) ∈ _)
  have h3 := hg _ (by simp [σBodyOf] : (ix.getD 3 0, d1T a b .clmulhi (.var (ix.getD 3 0))) ∈ _)
  have h4 := hg _ (by simp [σBodyOf] : (ix.getD 4 0, d2T a b .clmul (.var (ix.getD 4 0))) ∈ _)
  have h5 := hg _ (by simp [σBodyOf] : (ix.getD 5 0, d2T a b .clmulhi (.var (ix.getD 5 0))) ∈ _)
  simp only at h0 h1 h2 h3 h4 h5
  rw [eval_d0T_lo] at h0
  rw [eval_d0T_hi] at h1
  rw [eval_d1T_lo] at h2
  rw [eval_d1T_hi] at h3
  rw [eval_d2T_lo] at h4
  rw [eval_d2T_hi] at h5
  rw [← ofQ_qOf (uxor _ _)]
  refine ofQ_congr fun j hj ↦ ?_
  have hq : ∀ q : Nat → BitVec 64, ∀ j < 6, qOf (ofQ q) j = q j := fun q j hj ↦ by
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [ofQ, qOf, ProverAsm.FieldE.lane_pair_zero, ProverAsm.FieldE.lane_pair_one]
  simp only [qOf_uxor _ _ hj, accOfIx, hq _ j hj]
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

end

end ProverX64V3Clmul.KeccakGkr.Prove.VTramp
