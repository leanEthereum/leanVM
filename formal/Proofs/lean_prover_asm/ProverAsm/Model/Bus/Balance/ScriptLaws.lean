module

public import Spec.Prover.Script

/-!
# Laws of the prover's scripts

`Script.bind` is associative with `ret` its left unit, and a continuation of `sampleN n` is read
only on lists of length `n`.
-/

@[expose] public section

namespace ProverAsm.Model.Bus.Balance

open LeanVM.Parameters LeanVM.Prover

theorem script_ret_bind {α β : Type} (a : α) (f : α → Script β) : (Script.ret a).bind f = f a := rfl

theorem script_bind_assoc {α β γ : Type} (s : Script α) (f : α → Script β) (g : β → Script γ) :
    (s.bind f).bind g = s.bind fun a ↦ (f a).bind g := by
  induction s with
  | ret a => rfl
  | send x k ih => exact congrArg (Script.send x) ih
  | sample k ih => exact congrArg Script.sample (funext ih)
  | grind k ih => exact congrArg Script.grind ih
  | commit w k ih => exact congrArg (Script.commit w) ih
  | query k ih => exact congrArg Script.query (funext ih)

theorem script_bind_ret_unit (s : Script Unit) : (s.bind fun _ ↦ Script.ret ()) = s := by
  induction s with
  | ret a => rfl
  | send x k ih => exact congrArg (Script.send x) ih
  | sample k ih => exact congrArg Script.sample (funext ih)
  | grind k ih => exact congrArg Script.grind ih
  | commit w k ih => exact congrArg (Script.commit w) ih
  | query k ih => exact congrArg Script.query (funext ih)

theorem send_bind {α β : Type} (x : E) (k : Script α) (f : α → Script β) :
    (Script.send x k).bind f = Script.send x (k.bind f) := rfl

theorem sendE_bind {β : Type} (x : E) (f : Unit → Script β) :
    (Script.sendE x).bind f = Script.send x (f ()) := rfl

theorem sendList_bind {β : Type} (x : E) (xs : List E) (f : Unit → Script β) :
    (Script.sendList (x :: xs)).bind f = Script.send x ((Script.sendList xs).bind f) := rfl

theorem sendList_nil_bind {β : Type} (f : Unit → Script β) :
    (Script.sendList []).bind f = f () := rfl

theorem sampleE_bind {β : Type} (f : E → Script β) : Script.sampleE.bind f = Script.sample f := rfl

/-- Two continuations of `sampleN n` that agree on every list of length `n` give the same
script. -/
theorem sampleN_bind_congr {β : Type} : ∀ (n : Nat) (f g : List E → Script β),
    (∀ w, w.length = n → f w = g w) → (Script.sampleN n).bind f = (Script.sampleN n).bind g
  | 0, f, g, h => h [] rfl
  | n + 1, f, g, h => by
    show (Script.sample fun x ↦ (Script.sampleN n).bind fun xs ↦ Script.ret (x :: xs)).bind f =
      (Script.sample fun x ↦ (Script.sampleN n).bind fun xs ↦ Script.ret (x :: xs)).bind g
    refine congrArg Script.sample (funext fun x ↦ ?_)
    rw [script_bind_assoc, script_bind_assoc]
    exact sampleN_bind_congr n _ _ fun w hw ↦ h (x :: w) (by simp [hw])

end ProverAsm.Model.Bus.Balance

end
