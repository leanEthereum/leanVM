module

public import LeanVM.Pcs.Zk.Stop.Defs
public import LeanVM.Pcs.Zk.Step.MerkleWalk
public import LeanVM.Protocol.Compile.SpecRules.Grind
public import LeanVM.Protocol.EndToEnd.Sound.Moves

/-!
# The opening stopped at the first fold challenge of level `0` in `K`

The honest prover of the layout gives no opening if a fold challenge of level `0` is in `K`
(`Prover.Zk.prove`), after it has run the whole opening. The zero-knowledge proof runs instead an
opening that ends at that challenge, on both sides of the Fiat-Shamir run:

* `stopInK skip n P`: the verifier's program `P` that fails at the first of `n` samples, after
  `skip` samples and before any opening, whose challenge is in `K`.
* `stopScript skip n S`: the prover's script `S` that returns at that challenge.

For `verifyWhir` and `proveWhir` the pair is `skip = 1` (the batching challenge) and
`n = Whir.initialFold`. Neither reads past an opening, which comes after the seven samples.

The generic facts (`Stop/Defs.lean` has `stopInK_zero`): the stopped program keeps what the steps
of the proof ask of a program, its moves (`moves_stopInK`), and a script that follows it until it
ends (`weakFollows_stopInK`, `weakFollows_stopScript`). Its budget (`pCost_stopInK`) is in
`Calls.lean`, and the challenges its values report (`tracks_stopInK`) in `Step/LazyWalk.lean`.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Sound (Moves)
open LeanVM.Prover (Script)

section Program

variable {A : Type}

/-- A program that starts with a sample, or returns, still does when stopped. -/
theorem startsSample_stopInK {R : A → Prop} (s n : Nat) :
    ∀ {P : VerifierProgram A}, P.StartsSample R → (stopInK s n P).StartsSample R
  | .ret _, h => h
  | .sample _, _ => by
    rcases s with _ | s <;> rcases n with _ | n <;> trivial
  | .fail, h => h.elim
  | .read _, h => h.elim
  | .grind _ _, h => h.elim
  | .commit _ _ _ _, h => h.elim
  | .query _ _ _, h => h.elim

/-- **The stopped program keeps its moves**: every move allowed, every proof of work followed by
a challenge. -/
theorem moves_stopInK {g : ℕ → Prop} {c : Prop} {Q G : A → Prop} (P : VerifierProgram A) :
    ∀ s n : Nat, Moves g c Q G P → Moves g c Q G (stopInK s n P) := by
  induction P with
  | ret a => intro s n h; exact h
  | fail => intro s n _; trivial
  | read k ih => intro s n h x; exact ih x s n (h x)
  | sample k ih =>
    intro s n h
    rcases s with _ | s
    · rcases n with _ | n
      · exact h
      · intro x
        show Moves g c Q G (if inK x then .fail else stopInK 0 n (k x))
        split
        · trivial
        · exact ih x 0 n (h x)
    · exact fun x ↦ ih x s n (h x)
  | grind bits k ih =>
    intro s n h
    exact ⟨h.1, startsSample_stopInK s n h.2.1, ih s n h.2.2⟩
  | commit ht w r k ih => intro s n h; exact ⟨h.1, ih s n h.2⟩
  | query i ps k _ => intro s n h; exact h

end Program

section Scripts

variable {A B : Type}
/-- A script follows a program that has failed. -/
theorem weakFollows_fail (S : Script B) (cs : List (ℕ × Word)) :
    WeakFollows S (.fail : VerifierProgram A) cs := by
  cases S <;> simp only [WeakFollows]

/-- **A script that follows a program until the program ends follows the stopped program until
it ends.** -/
theorem weakFollows_stopInK (P : VerifierProgram A) :
    ∀ (S : Script B) (s n : Nat) (cs : List (ℕ × Word)),
      WeakFollows S P cs → WeakFollows S (stopInK s n P) cs := by
  induction P with
  | ret a => intro S s n cs h; exact h
  | fail => intro S s n cs h; exact h
  | read k ih =>
    intro S s n cs h
    cases S with
    | send x k' => exact ih x k' s n cs h
    | _ => simp only [WeakFollows] at h
  | sample k ih =>
    intro S s n cs h
    cases S with
    | sample k' =>
      rcases s with _ | s
      · rcases n with _ | n
        · exact h
        · intro c
          show WeakFollows (k' c) (if inK c then .fail else stopInK 0 n (k c)) cs
          split
          · exact weakFollows_fail _ _
          · exact ih c (k' c) 0 n cs (h c)
      · exact fun c ↦ ih c (k' c) s n cs (h c)
    | _ => simp only [WeakFollows] at h
  | grind bits k ih =>
    intro S s n cs h
    cases S with
    | grind k' => exact ih k' s n cs h
    | _ => simp only [WeakFollows] at h
  | commit ht w r k ih =>
    intro S s n cs h
    cases S with
    | commit W k' => exact ih k' s n _ h
    | _ => simp only [WeakFollows] at h
  | query i ps k _ => intro S s n cs h; exact h

/-- **The stopped script follows the stopped program until it ends**, if the script follows the
program until it ends. -/
theorem weakFollows_stopScript [Inhabited B] (P : VerifierProgram A) :
    ∀ (S : Script B) (s n : Nat) (cs : List (ℕ × Word)),
      WeakFollows S P cs → WeakFollows (stopScript s n S) (stopInK s n P) cs := by
  induction P with
  | ret a => intro S s n cs _; cases S <;> rcases s with _ | s <;> rcases n with _ | n <;> trivial
  | fail => intro S s n cs _; exact weakFollows_fail _ _
  | read k ih =>
    intro S s n cs h
    cases S with
    | send x k' => exact ih x k' s n cs h
    | _ => simp only [WeakFollows] at h
  | sample k ih =>
    intro S s n cs h
    cases S with
    | sample k' =>
      rcases s with _ | s
      · rcases n with _ | n
        · exact h
        · intro c
          show WeakFollows (if inK c then .ret default else stopScript 0 n (k' c))
            (if inK c then .fail else stopInK 0 n (k c)) cs
          split
          · exact weakFollows_fail _ _
          · exact ih c (k' c) 0 n cs (h c)
      · exact fun c ↦ ih c (k' c) s n cs (h c)
    | _ => simp only [WeakFollows] at h
  | grind bits k ih =>
    intro S s n cs h
    cases S with
    | grind k' => exact ih k' s n cs h
    | _ => simp only [WeakFollows] at h
  | commit ht w r k ih =>
    intro S s n cs h
    cases S with
    | commit W k' => exact ih k' s n _ h
    | _ => simp only [WeakFollows] at h
  | query i ps k _ =>
    intro S s n cs h
    cases S with
    | query k' => exact h
    | _ => simp only [WeakFollows] at h

end Scripts

end LeanPcs.Zk

end
