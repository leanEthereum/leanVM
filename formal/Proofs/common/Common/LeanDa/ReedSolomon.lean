module

public import Common.LeanDa.Scheme
public meta import Mathlib.Data.ZMod.Defs
public meta import Mathlib.Algebra.Field.ZMod

/-!
# The domain's bits, and the symbols as words of `E`

`doc/leanvm/body/d-novel-basis.tex` §sec:ntt-duality on the crate's domain: the `2^14` points
`point b` of `K`, the span of `e_0 … e_13`, embedded in `E`, where the symbols live as memory words
(`Symbol.toE`, `rowE`).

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
    cases x.toBitVec.getLsbD c <;> cases y.toBitVec.getLsbD c <;> native_decide

theorem zmod_two_cases (g : ZMod 2) : g = 0 ∨ g = 1 := by
  revert g; native_decide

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

/-- `2^14` values of `E`, in domain order. -/
abbrev ERow := Fin (2 ^ logM) → E

/-- A row's symbols as words of `E`. -/
def rowE (w : Row) : ERow := fun b ↦ (w b).toE

/-! ## The domain -/

theorem point_add (a b : ℕ) : point a + point b = point (a ^^^ b) := ofBits_add a b

end

end LeanDa
