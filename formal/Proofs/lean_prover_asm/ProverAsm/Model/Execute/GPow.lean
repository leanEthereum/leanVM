module

public import ProverAsm.Model.Execute.Model
public import ProverAsm.Model.Hints.Equiv

/-!
# The model of `GPow` is the interpreter's table

The executor's model takes the g-power table as a type with its operations (`GPowTable`) and what
it assumes of them (`LawfulGPowTable`). The model of `GPow` (`ProverAsm.Model.Hints.GPow`,
`hints.rs:38`) is an instance of both, from its soundness (`ProverAsm.Model.Hints.Equiv`), so the
executor's theorems at `T := GPow` assume nothing of the Rust's table.
-/

namespace ProverAsm.Model.Execute

open LeanVM LeanVM.Parameters
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- An answer that is the `k < bound` with `g^k = x` is `dlogBelow`. -/
theorem eq_dlogBelow {o : Option Nat} {x : K} {bound : Nat}
    (h : ∀ k, o = some k ↔ k < bound ∧ g ^ k = x) : o = dlogBelow x bound := by
  unfold dlogBelow
  cases hf : (List.range bound).find? fun k ↦ g ^ k == x with
  | some k =>
    have hk := List.find?_some hf
    have hm := List.mem_of_find?_eq_some hf
    exact (h k).2 ⟨List.mem_range.1 hm, beq_iff_eq.1 hk⟩
  | none =>
    cases ho : o with
    | none => rfl
    | some k =>
      obtain ⟨hk, hx⟩ := (h k).1 ho
      have := List.find?_eq_none.1 hf k (List.mem_range.2 hk)
      simp [hx] at this

theorem maxIndex_eq_hints : maxIndex = Hints.maxIndex := rfl

/-- `GPow` (`hints.rs:38`) as the interpreter's table. -/
instance : GPowTable GPow where
  new := GPow.new
  note := GPow.note
  growTo := GPow.growTo
  pow := GPow.pow
  logBelow := GPow.logBelow

/-- `GPow` is sound. -/
instance : LawfulGPowTable GPow where
  Inv := GPow.Inv
  inv_new h := (GPow.Inv.new h).1
  inv_note ht hk := (ht.note hk).1
  inv_growTo ht hk := (ht.growTo hk).1
  inv_logBelow ht hb := (ht.logBelow _ hb).2.1
  pow_note ht hk := ((ht.note hk).1).pow_eq (ht.note hk).2.2.1
  pow_growTo ht hk := ((ht.growTo hk).1).pow_eq (ht.growTo hk).2.1
  logBelow_fst ht hb := eq_dlogBelow (ht.logBelow _ hb).1

end

end ProverAsm.Model.Execute
