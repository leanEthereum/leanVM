/-
  LeanVM.Compiler.Kernel.Prim

  What the kernel's walks over placed code are written with.
-/

module

public import LeanVM.Compiler.Kernel.Seq
public import Mathlib.Util.CompileInductive

/-!
# The primitives of the kernel's walks

Tests by the recursors, and sets by `Nat`'s operations: the kernel evaluates each in few steps. A walk hands on its
numbers by `natSeqK`. Compiled, a recursor evaluates both its branches: compiled code has the usual tests in their
place.
-/

namespace LeanVM.Compiler.Kernel

universe v

@[expose] public section

noncomputable def ife {β : Type} (c : Bool) (t e : β) : β := Bool.rec (motive := fun _ => β) e t c
noncomputable def band (a b : Bool) : Bool := Bool.rec (motive := fun _ => Bool) false b a
noncomputable def bor (a b : Bool) : Bool := Bool.rec (motive := fun _ => Bool) b true a
def bnot (a : Bool) : Bool := Bool.rec (motive := fun _ => Bool) true false a

/-- `c` is in the set `S`: a set of numbers is a number, `c` at bit `c + 64`. The low 64 bits mean nothing: the kernel
hashes a number by them, and compares its cached terms of equal hash one by one, so each walk stirs them. -/
def bit (S c : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight S (Nat.add c 64)) 1) 1

attribute [simp] natSeqK_eq

/-- `natSeqK` in compiled code, where the recursor would run through every number below `n`. -/
def natSeqC {β : Sort v} (n : Nat) (k : Nat → β) : β := k n
@[csimp] theorem natSeqK_eq_natSeqC : @natSeqK.{v} = @natSeqC.{v} := by
  funext β n k; exact natSeqK_eq n k

@[simp] theorem ife_eq {β : Type} (c : Bool) (t e : β) : ife c t e = bif c then t else e := by cases c <;> rfl
@[simp] theorem band_eq (a b : Bool) : band a b = (a && b) := by cases a <;> rfl
@[simp] theorem bor_eq (a b : Bool) : bor a b = (a || b) := by cases a <;> rfl
@[simp] theorem bnot_eq (a : Bool) : bnot a = !a := by cases a <;> rfl

@[macro_inline] def ifeC {β : Type} (c : Bool) (t e : β) : β := bif c then t else e
@[macro_inline] def bandC (a b : Bool) : Bool := a && b
@[macro_inline] def borC (a b : Bool) : Bool := a || b
@[csimp] theorem ife_eq_ifeC : @ife = @ifeC := by funext β c t e; exact ife_eq c t e
@[csimp] theorem band_eq_bandC : @band = @bandC := by funext a b; exact band_eq a b
@[csimp] theorem bor_eq_borC : @bor = @borC := by funext a b; exact bor_eq a b

end
end LeanVM.Compiler.Kernel
