module

public import LeanSphincs.Proof.Generic.Definitions
public import LeanSphincs.Proof.Scheme.Basic

@[expose] public section

/-! Exact probability that a fresh message digest lands in the kept subtree. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs

variable [Params]

theorem subtree_size_mul : 2 ^ (totalHeight - subtreeHeight) * 2 ^ subtreeHeight =
    (2 : Nat) ^ totalHeight := by
  rw [← pow_add, Nat.sub_add_cancel Params.subtreeHeight_le]

/-- The indices that land are the first `2^r`. -/
def keptLeafEquiv :
    Fin (2 ^ subtreeHeight) ≃ {i : Index // Landed i} where
  toFun j := ⟨⟨j.val, lt_of_lt_of_le j.isLt
      (Nat.pow_le_pow_right (by decide) Params.subtreeHeight_le)⟩, Nat.div_eq_of_lt j.isLt⟩
  invFun i := ⟨i.val.val % 2 ^ subtreeHeight, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  left_inv j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  right_inv i := by
    apply Subtype.ext
    apply Fin.ext
    change i.val.val % 2 ^ subtreeHeight = i.val.val
    have h : i.val.val / 2 ^ subtreeHeight = 0 := i.property
    have hdm := Nat.div_add_mod i.val.val (2 ^ subtreeHeight)
    rw [h, Nat.mul_zero, Nat.zero_add] at hdm
    exact hdm

end leanSphincs
