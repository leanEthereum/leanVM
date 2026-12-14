module

public import Common.LeanDa.Scheme
public import Mathlib.LinearAlgebra.Lagrange

/-!
# The symbols as words of `E`, and the encoding as Lagrange interpolation

`doc/leanvm/body/d-novel-basis.tex` §sec:ntt-duality on the crate's domain: the `2^14` points
`point b` of `K`, the span of `e_0 … e_13`, embedded in `E`, where the symbols live as memory words
(`Symbol.toE`, `rowE`). The statement's encoding, Lagrange's formula on the payload points limb by
limb, is, on the symbols' words of `E`, the evaluation of Mathlib's Lagrange interpolant
(`encodeRow_eq_interpolate`).

This module comes from the instantiation of Benedikt Wagner's framework for erasure code
commitments (https://github.com/b-wagn/fv-pq-da) with LeanDA.
-/

open Polynomial

namespace LeanDa

open LeanVM.Parameters

@[expose] public section

/-! ## Bits of `K` -/

theorem ofBits_add (a b : ℕ) : K.ofBits a + K.ofBits b = K.ofBits (a ^^^ b) := by
  apply K.ext
  simp [BitVec.ofNat_xor]

theorem ofBits_zero : K.ofBits 0 = 0 := rfl

theorem ofBits_inj {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : K.ofBits a = K.ofBits b) :
    a = b := by
  have h' := congrArg (fun x : K ↦ x.toBitVec.toNat) h
  simp only [K.toBitVec_ofBits, BitVec.toNat_ofNat] at h'
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h'

/-- Bit `c` of an element of `K`, a `GF(2)`-linear functional. -/
def bitAt (c : ℕ) : K →+ ZMod 2 where
  toFun x := if x.toBitVec.getLsbD c then 1 else 0
  map_zero' := by simp
  map_add' x y := by
    simp only [K.add_def, K.toBitVec_ofBitVec, BitVec.getLsbD_xor]
    cases x.toBitVec.getLsbD c <;> cases y.toBitVec.getLsbD c <;> decide

theorem zmod_two_cases (g : ZMod 2) : g = 0 ∨ g = 1 := by
  revert g; decide

theorem smul_eq_ite (g : ZMod 2) (x : K) : g • x = if g = 1 then x else 0 := by
  rcases zmod_two_cases g with rfl | rfl
  · simp
  · simp

theorem bitAt_smul (c : ℕ) (g : ZMod 2) (x : K) : bitAt c (g • x) = g * bitAt c x := by
  rw [smul_eq_ite]
  rcases zmod_two_cases g with rfl | rfl <;> simp

theorem bitAt_basis (c : ℕ) (d : Fin 16) : bitAt c (basis d) = if (d : ℕ) = c then 1 else 0 := by
  simp only [bitAt, basis, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    K.toBitVec_ofBits, BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
  by_cases h : (d : ℕ) = c
  · subst h; simp [show (d : ℕ) < 64 by omega]
  · simp [h]

/-- `e_0 … e_15` are linearly independent over `GF(2)`. -/
theorem basis_linearIndependent : LinearIndependent (ZMod 2) basis := by
  rw [Fintype.linearIndependent_iff]
  intro g hg c
  have h := congrArg (bitAt c) hg
  simp only [map_sum, bitAt_smul, bitAt_basis, map_zero, mul_ite, mul_one, mul_zero,
    Fin.val_inj, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  exact h

instance : Fact (LinearIndependent (ZMod 2) basis) := ⟨basis_linearIndependent⟩

/-! ## Symbols as words of `E` -/


theorem Symbol.toE_zero : (0 : Symbol).toE = 0 := by
  rw [E.zero_def]; rfl

theorem Symbol.toE_add (a b : Symbol) : (a + b).toE = a.toE + b.toE := by
  rw [E.add_def]
  simp only [Symbol.toE, add_zero]
  rfl

theorem Symbol.toE_smul (w : K) (a : Symbol) : (Symbol.smul w a).toE = ι w * a.toE := by
  rw [algebraMap_apply_eq_ofK, ofK_def, E.mul_def]
  simp only [Symbol.smul, Symbol.toE, E.c0_ofLimbs, E.c1_ofLimbs, E.c2_ofLimbs, mul_zero, zero_mul,
    add_zero]

theorem Symbol.toE_sum (l : List Symbol) : l.sum.toE = (l.map Symbol.toE).sum := by
  induction l with
  | nil => exact Symbol.toE_zero
  | cons a l ih => rw [List.sum_cons, List.map_cons, List.sum_cons, Symbol.toE_add, ih]

/-- `2^14` values of `E`, in domain order. -/
abbrev ERow := Fin (2 ^ logM) → E

/-- A row's symbols as words of `E`. -/
def rowE (w : Row) : ERow := fun b ↦ (w b).toE

/-! ## The domain -/

theorem point_add (a b : ℕ) : point a + point b = point (a ^^^ b) := ofBits_add a b

/-! ## The systematic encoder -/

/-- The polynomial of `E[X]` of degree below `2^13` taking the payload's words on the points
`0 … 2^13 - 1`: Mathlib's Lagrange interpolant. -/
noncomputable def interpolate (p : Payload) : E[X] :=
  Lagrange.interpolate Finset.univ (fun a : Fin (2 ^ logK) ↦ ι (point a)) fun a ↦ (p a).toE

/-- The statement's `ℓ_a` is Mathlib's Lagrange basis polynomial, evaluated. -/
theorem lagrangeBasis_eq (a : Fin (2 ^ logK)) (x : K) :
    ι (lagrangeBasis a x) =
      (Lagrange.basis Finset.univ (fun a : Fin (2 ^ logK) ↦ ι (point a)) a).eval (ι x) := by
  rw [lagrangeBasis, List.prod_ofFn, map_prod, Lagrange.basis, eval_prod,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ a), ite_eq_left rfl, map_one, one_mul]
  refine Finset.prod_congr rfl fun a' ha' ↦ ?_
  rw [ite_eq_right (Finset.ne_of_mem_erase ha'), Lagrange.basisDivisor, eval_mul, eval_C, eval_sub,
    eval_X, eval_C, ← map_sub, ← map_sub, CharTwo.sub_eq_add, CharTwo.sub_eq_add, map_mul,
    map_inv₀, mul_comm]

/-- **The statement's encoding is the Lagrange interpolant's values** on the domain, its symbols
read as words of `E`. -/
theorem encodeRow_eq_interpolate (p : Payload) (b : Fin (2 ^ 14)) :
    (encodeRow p b).toE = (interpolate p).eval (ι (point b)) := by
  rw [encodeRow, Symbol.toE_sum, List.map_ofFn, List.sum_ofFn, interpolate,
    Lagrange.interpolate_apply, eval_finsetSum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Function.comp_apply, Symbol.toE_smul, eval_mul, eval_C, ← lagrangeBasis_eq, mul_comm]

end

end LeanDa
