module

public import LeanVM.Pcs.Zk.Step.LazyWalk
public import LeanVM.Pcs.Zk.Step.MerkleWalk
public import LeanVM.Pcs.Zk.Calls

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

The generic facts: with `n = 0` nothing changes (`stopInK_zero`), and the stopped program keeps
what the steps of the proof ask of a program: its moves (`moves_stopInK`), its budget
(`pCost_stopInK`), the challenges its values report (`tracks_stopInK`), and a script that follows
it until it ends (`weakFollows_stopInK`, `weakFollows_stopScript`).
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Sound (Moves)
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

section Program

variable {A : Type}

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

/-- **The stopped program is within the budget of the program.** -/
theorem pCost_stopInK {c : Calls.Costs} {post : A → Prop}
    (P : VerifierProgram A) :
    ∀ (s n b : Nat), Calls.PCost c post P b → Calls.PCost c post (stopInK s n P) b := by
  induction P with
  | ret a => intro s n b h; exact h
  | fail => intro s n b _; trivial
  | read k ih => intro s n b h; exact ⟨h.1, fun x ↦ ih x s n _ (h.2 x)⟩
  | sample k ih =>
    intro s n b h
    rcases s with _ | s
    · rcases n with _ | n
      · exact h
      · refine ⟨h.1, fun x ↦ ?_⟩
        show Calls.PCost c post (if inK x then .fail else stopInK 0 n (k x)) _
        split
        · trivial
        · exact ih x 0 n _ (h.2 x)
    · exact ⟨h.1, fun x ↦ ih x s n _ (h.2 x)⟩
  | grind bits k ih => intro s n b h; exact ⟨h.1, ih s n _ h.2⟩
  | commit ht w r k ih => intro s n b h; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ih s n _ h.2.2.2.2⟩
  | query i ps k _ => intro s n b h; exact h

/-- **The stopped program reports its challenges as the program does**, where it returns. -/
theorem tracks_stopInK {p : ℕ → Prop} {Q : List E → A → Prop} (P : VerifierProgram A) :
    ∀ (s n : Nat) (cs : List E), Tracks p Q cs P → Tracks p Q cs (stopInK s n P) := by
  induction P with
  | ret a => intro s n cs h; exact h
  | fail => intro s n cs _; trivial
  | read k ih => intro s n cs h x; exact ih x s n cs (h x)
  | sample k ih =>
    intro s n cs h
    rcases s with _ | s
    · rcases n with _ | n
      · exact h
      · intro x
        show Tracks p Q (cs ++ [x]) (if inK x then .fail else stopInK 0 n (k x))
        split
        · trivial
        · exact ih x 0 n _ (h x)
    · exact fun x ↦ ih x s n _ (h x)
  | grind bits k ih => intro s n cs h; exact ih s n cs h
  | commit ht w r k ih => intro s n cs h; exact ⟨h.1, ih s n cs h.2⟩
  | query i ps k _ => intro s n cs h; exact h

end Program

section Scripts

variable {A B : Type}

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

/-- **The stopped script commits the leaves of the script.** -/
theorem wordsLe_stopScript [Inhabited B] {L : Nat} (S : Script B) :
    ∀ s n : Nat, Calls.WordsLe L S → Calls.WordsLe L (stopScript s n S) := by
  induction S with
  | ret a => intro s n h; exact h
  | send x k ih => intro s n h; exact ih s n h
  | sample k ih =>
    intro s n h
    rcases s with _ | s
    · rcases n with _ | n
      · exact h
      · intro c
        show Calls.WordsLe L (if inK c then .ret default else stopScript 0 n (k c))
        split
        · trivial
        · exact ih c 0 n (h c)
    · exact fun c ↦ ih c s n (h c)
  | grind k ih => intro s n h; exact ih s n h
  | commit w k ih => intro s n h; exact ⟨h.1, ih s n h.2⟩
  | query k _ => intro s n h; exact h

end Scripts

end LeanPcs.Zk

end
