module

public import ProverAsm.Model.Segments.SegMachine
public import ProverAsm.Model.Hints.Equiv

/-!
# The g-power table the segments share

A segment reads the shared table through `SharedGPowTable` (`covers`, `lookup`, `find`). What the
merge's proof assumes of those reads is `LawfulSharedGPowTable`: on a good table (`Inv` of
`LawfulGPowTable`) a covered `pow` is the power, `grow_to` covers its index, coverage is downward
closed, an announced exponent is a logarithm below `MAX_INDEX`, and `find` is the logarithm below
its bound.

The model of `GPow` (`ProverAsm.Model.Hints.GPow`, `hints.rs:38`) is an instance of all four
classes, `GPowTable`, `LawfulGPowTable`, `SharedGPowTable` and `LawfulSharedGPowTable`, from its
soundness (`ProverAsm.Model.Hints.Equiv`), so none of them is an assumption about the Rust's
table.
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Prover
open ProverAsm.Model.Execute (GPowTable LawfulGPowTable dlogBelow)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- What the merge's proof assumes of the shared table's reads. -/
class LawfulSharedGPowTable (T : Type) [GPowTable T] [LawfulGPowTable T] [SharedGPowTable T] :
    Prop where
  pow_covers {t : T} {k : Nat} : LawfulGPowTable.Inv t → SharedGPowTable.covers t k = true →
    GPowTable.pow t k = g ^ k
  covers_growTo {t : T} {k : Nat} : LawfulGPowTable.Inv t → k < Execute.maxIndex →
    SharedGPowTable.covers (GPowTable.growTo t k) k = true
  covers_mono {t : T} {k k' : Nat} : SharedGPowTable.covers t k = true → k' ≤ k →
    SharedGPowTable.covers t k' = true
  lookup_sound {t : T} {x : K} {k : Nat} : LawfulGPowTable.Inv t →
    SharedGPowTable.lookup t x = some k → g ^ k = x ∧ k < Execute.maxIndex
  find_iff {t : T} {x : K} {bound k : Nat} : LawfulGPowTable.Inv t → bound ≤ Execute.maxIndex →
    (SharedGPowTable.find t x bound = some k ↔ k < bound ∧ g ^ k = x)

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

theorem maxIndex_eq : Execute.maxIndex = Hints.maxIndex := rfl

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

/-- `GPow`'s reads a segment makes. -/
instance : SharedGPowTable GPow where
  covers := GPow.covers
  lookup := GPow.lookup
  find := GPow.findBelow

instance : LawfulSharedGPowTable GPow where
  pow_covers ht hk := ht.pow_eq hk
  covers_growTo ht hk := (ht.growTo hk).2.1
  covers_mono {t k k'} hk hle := by
    change t.covers k' = true
    change t.covers k = true at hk
    rw [GPow.covers_iff] at hk ⊢
    exact lt_of_le_of_lt (Nat.div_le_div_right hle) hk
  lookup_sound ht h := ht.lookup h
  find_iff ht hb := ht.findBelow _ hb _

end

end ProverAsm.Model.Segments
