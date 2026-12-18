module

public import LeanVM.Pcs.Zk.WithHash

/-!
# The stopped program and the stopped script

* `stopInK skip n P`: the verifier's program `P` that fails at the first of `n` samples, after
  `skip` samples and before any opening, whose challenge is in `K`.
* `stopScript skip n S`: the prover's script `S` that returns at that challenge.

With `n = 0` nothing changes (`stopInK_zero`, `stopScript_zero`).
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (Script)


/-! ## The stopped program and the stopped script -/

/-- **The program that fails at the first of `n` samples, after `skip` samples and before any
opening, whose challenge is in `K`.** The program after an opening is unchanged. -/
def stopInK {A : Type} : (skip n : Nat) → VerifierProgram A → VerifierProgram A
  | _, _, .ret a => .ret a
  | _, _, .fail => .fail
  | s, n, .read k => .read fun x ↦ stopInK s n (k x)
  | s + 1, n, .sample k => .sample fun c ↦ stopInK s n (k c)
  | 0, n + 1, .sample k => .sample fun c ↦ if inK c then .fail else stopInK 0 n (k c)
  | 0, 0, .sample k => .sample k
  | s, n, .grind bits k => .grind bits (stopInK s n k)
  | s, n, .commit height width row k => .commit height width row (stopInK s n k)
  | _, _, .query i ps k => .query i ps k

/-- **The script that returns at the first of `n` challenges, after `skip` challenges and before
any opening, that is in `K`.** The script after an opening is unchanged. -/
def stopScript {α : Type} [Inhabited α] : (skip n : Nat) → Script α → Script α
  | _, _, .ret a => .ret a
  | s, n, .send x k => .send x (stopScript s n k)
  | s + 1, n, .sample k => .sample fun c ↦ stopScript s n (k c)
  | 0, n + 1, .sample k => .sample fun c ↦ if inK c then .ret default else stopScript 0 n (k c)
  | 0, 0, .sample k => .sample k
  | s, n, .grind k => .grind (stopScript s n k)
  | s, n, .commit word k => .commit word (stopScript s n k)
  | _, _, .query k => .query k


variable {A B : Type}

/-- With no sample checked the program is unchanged. -/
theorem stopInK_zero (P : VerifierProgram A) : ∀ s : Nat, stopInK s 0 P = P := by
  induction P with
  | ret a => intro s; rfl
  | fail => intro s; rfl
  | read k ih => intro s; exact congrArg VerifierProgram.read (funext fun x ↦ ih x s)
  | sample k ih =>
    intro s
    cases s with
    | zero => rfl
    | succ s => exact congrArg VerifierProgram.sample (funext fun c ↦ ih c s)
  | grind bits k ih => intro s; exact congrArg (VerifierProgram.grind bits) (ih s)
  | commit h w r k ih => intro s; exact congrArg (VerifierProgram.commit h w r) (ih s)
  | query i ps k _ => intro s; rfl

/-- With no challenge checked the script is unchanged. -/
theorem stopScript_zero [Inhabited B] (S : Script B) : ∀ s : Nat, stopScript s 0 S = S := by
  induction S with
  | ret a => intro s; rfl
  | send x k ih => intro s; exact congrArg (Script.send x) (ih s)
  | sample k ih =>
    intro s
    cases s with
    | zero => rfl
    | succ s => exact congrArg Script.sample (funext fun c ↦ ih c s)
  | grind k ih => intro s; exact congrArg Script.grind (ih s)
  | commit w k ih => intro s; exact congrArg (Script.commit w) (ih s)
  | query k _ => intro s; rfl

end LeanPcs.Zk

end
