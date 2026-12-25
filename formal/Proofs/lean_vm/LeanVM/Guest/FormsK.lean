/-
  LeanVM.Guest.FormsK

  `if` by `Bool.rec` and `g^e` on words in `ℕ`, each equal to its original: the replacements
  `kernel_copy` makes in the templates' copies.
-/

module

public import LeanVM.Guest.PowTree
public import LeanVM.Core.Word
public import LeanVM.Parameters.PowN

/-!
# `if`, and powers of `g` on words

`ite` reaches its branch through `dite`, `Decidable.casesOn` and `Bool.casesOn`; `FormsK.ite`
takes `Bool.rec` on `decide` at once.

`gpowK` and `addressOfIndex` square through `K`'s product, each product sixty-four steps on
`UInt64` lanes, which the kernel evaluates through `BitVec`. These forms take one product on `ℕ`
below `2^20` (`Pow.gpowM`) and square by `mulN` below `2^64` (`powLoopN`). Each is stated equal to
its original as functions (`gpow_eq`, `addressOfIndex_eq`), the form `kernel_copy`'s `replace`
takes.
-/

namespace LeanVM.Guest.FormsK

open LeanVM.Core LeanVM.Parameters

universe u

@[expose] public section

/-- `ite` by `Bool.rec` on `decide`. -/
def ite {α : Sort u} (c : Prop) [Decidable c] (t e : α) : α :=
  Bool.rec (motive := fun _ ↦ α) e t (decide c)

theorem ite_eq : @FormsK.ite.{u} = @_root_.ite.{u} := by
  funext α c h t e
  cases h <;> rfl

/-- `g^e` on words: by `Pow.gpowM` below `2^20`, by `powLoopN` below `2^64`. -/
def addressOfIndex (e : ℕ) : K :=
  bif Nat.blt e 1048576 then K.ofBits (Pow.gpowM e)
  else bif Nat.blt e 18446744073709551616 then K.ofBits (powLoopN 64 1 2 e)
  else Parameters.addressOfIndex e

/-- `gpowK` on words, as `addressOfIndex` below `2^64`. -/
def gpow (e : ℕ) : K :=
  bif Nat.blt e 18446744073709551616 then addressOfIndex e else gpowK e

theorem addressOfIndex_eq : @addressOfIndex = @Parameters.addressOfIndex := by
  funext e
  unfold addressOfIndex
  cases h : Nat.blt e 1048576
  · cases h' : Nat.blt e 18446744073709551616
    · rfl
    · rw [Bool.cond_false, Bool.cond_true, ← K.pow_eq_ofBits_powLoopN 2 e (Nat.blt_eq.mp h')]
      rfl
  · rw [Bool.cond_true, Pow.ofBits_gpowM (Nat.blt_eq.mp h)]

theorem gpow_eq : @gpow = @gpowK := by
  funext e
  unfold gpow
  cases h : Nat.blt e 18446744073709551616
  · rfl
  · have he := Nat.blt_eq.mp h
    rw [Bool.cond_true, addressOfIndex_eq, gpowK_eq (by unfold u128Bound; omega)]

end
end LeanVM.Guest.FormsK
