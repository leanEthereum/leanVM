/-
  LeanVM.Guest.CoreMode.Fam.RefKindsDefs

  The guest's token values and signatures (generated, `Pack/Kinds.lean`) and the check of a range of its functions
  (`tokOkFrom`).
-/

module

public import LeanVM.Guest.Memory.RetokCheck
public import LeanVM.Guest.CoreMode.Pack.Kinds
public import LeanVM.Guest.CoreData
public import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Packed.Lanes
public import LeanVM.Guest.B2C.KernelList

/-!
# The guest's token values

`tokBits f`: function `f`'s token values, as a bit set; `sigOf g`: function `g`'s signature (`kinds.py`).
`tokOkFrom a n`: the `n` functions from the `a`-th pass `Fn.tokOkK`, decided by the kernel by ranges in
`RefKindsA`, `RefKindsB` and `RefKindsC`.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory

@[expose] public section

/-- Function `f`'s token values, bit `k` for `V.n k`: entry `f` of the table, through a drop by the count that the
kernel's cache shares between consecutive functions. -/
noncomputable def tokBits (f : FnId) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun a _ _ => a) (B2C.dropR CoreMode.tokTable f)

/-- Function `g`'s signature (`sgN`, `sgP`, `sgR`), lane `g` of the table. -/
noncomputable def sigOf (g : FnId) : ℕ := Packed.lane CoreMode.sigVec 64 g

/-- **The guest's token values.** -/
noncomputable abbrev guestTk : FnId → V → Bool := tkOf tokBits

/-- **The guest's return kinds.** -/
noncomputable abbrev guestTr : FnId → ℕ → Bool := trOf (trS sigOf)

/-- The `n` functions from the `a`-th pass the token check. -/
noncomputable def tokOkFrom (a n : ℕ) : Bool :=
  ((coreProgram.drop a).take n).all (Fn.tokOkK core_count% tokBits sigOf)

/-- Two adjacent ranges are one. -/
theorem tokOkFrom_append (a n m : ℕ) : tokOkFrom a (n + m) = (tokOkFrom a n && tokOkFrom (a + n) m) := by
  unfold tokOkFrom
  rw [List.take_add, List.all_append, List.drop_drop]

end

end LeanVM.Guest.EndExec
