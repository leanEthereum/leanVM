module

public import ProverAsm.Script.Basic
public import Spec.Prover.Run

/-!
# Scripts that agree until the verifier fails

A run (`runFrom`) ends where the verifier's program fails, whatever the script would do next. So
two scripts give the same proof against a program if they make the same moves until it fails:

* `Agree P S S'`: `S` and `S'` make the same moves along `P` until `P` returns or fails, or are
  equal; `runFrom_congr`: they give the same proof;
* `Sim R P S S'`: the same, ending where `P` returns `a` in scripts returning `b` and `c` with
  `R a b c`; it composes along `bind` (`Sim.bind`, `Sim.bind_agree`);
* `FollowsUpTo R P M`: one script `M` makes the moves `P` reads until `P` fails, ending in `b`
  with `R a b` where `P` returns `a` (`Follows` with a failing branch); beside `P`, `M`'s moves
  run as `M` does, ending in `P`'s value (`sim_alongside`);
* `VerifierProgram.Returns P a`: `a` is a value `P` can return.
-/

namespace LeanVM.Prover.Script

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile

@[expose] public section

variable {α α' β γ β' γ' : Type}

/-- **`a` is a value the verifier's program `P` can return**, for some messages and challenges. -/
inductive VReturns : VerifierProgram α → α → Prop
  | ret (a : α) : VReturns (.ret a) a
  | read {k : E → VerifierProgram α} (x : E) {a : α} : VReturns (k x) a → VReturns (.read k) a
  | sample {k : E → VerifierProgram α} (c : E) {a : α} : VReturns (k c) a → VReturns (.sample k) a
  | grind {bits : Nat} {k : VerifierProgram α} {a : α} : VReturns k a → VReturns (.grind bits k) a
  | commit {h w r : Nat} {k : VerifierProgram α} {a : α} :
      VReturns k a → VReturns (.commit h w r k) a
  | query {i : Nat} {ps : List Nat} {k : List (List K) → VerifierProgram α} (rows : List (List K))
      {a : α} : VReturns (k rows) a → VReturns (.query i ps k) a

/-- A value of `P.bind f` is a value of `f a` for a value `a` of `P`. -/
theorem vreturns_bind {P : VerifierProgram α} {f : α → VerifierProgram β} {b : β}
    (h : VReturns (P.bind f) b) : ∃ a, VReturns P a ∧ VReturns (f a) b := by
  induction P with
  | ret a => exact ⟨a, .ret a, h⟩
  | fail => cases h
  | read k ih =>
    cases h with
    | read x h => obtain ⟨a, ha, hb⟩ := ih x h; exact ⟨a, .read x ha, hb⟩
  | sample k ih =>
    cases h with
    | sample c h => obtain ⟨a, ha, hb⟩ := ih c h; exact ⟨a, .sample c ha, hb⟩
  | grind bits k ih =>
    cases h with
    | grind h => obtain ⟨a, ha, hb⟩ := ih h; exact ⟨a, .grind ha, hb⟩
  | commit h w r k ih =>
    cases h with
    | commit h => obtain ⟨a, ha, hb⟩ := ih h; exact ⟨a, .commit ha, hb⟩
  | query i ps k ih =>
    cases h with
    | query rows h => obtain ⟨a, ha, hb⟩ := ih rows h; exact ⟨a, .query rows ha, hb⟩

/-- `vreturns_bind`, the sequencing written `>>=`. -/
theorem vreturns_bind' {P : VerifierProgram α} {f : α → VerifierProgram β} {b : β}
    (h : VReturns (P >>= f) b) : ∃ a, VReturns P a ∧ VReturns (f a) b := vreturns_bind h

/-- `n` reads return `n` values. -/
theorem vreturns_readScalars : ∀ {n : Nat} {xs : List E},
    VReturns (VerifierProgram.readScalars n) xs → xs.length = n
  | 0, _, h => by cases h; rfl
  | n + 1, _, h => by
    obtain ⟨x, -, h⟩ := vreturns_bind h
    obtain ⟨ys, hys, h⟩ := vreturns_bind h
    cases h
    simp [vreturns_readScalars hys]

/-! ## Agreement -/

/-- **`S` and `S'` agree along `P`**: they are equal, or `P` has returned or failed, or both make
the move `P` makes (the same message, the same matrix) and agree after it. -/
inductive Agree : VerifierProgram α → Script β → Script β → Prop
  | refl (P : VerifierProgram α) (S : Script β) : Agree P S S
  | ret (a : α) (S S' : Script β) : Agree (.ret a) S S'
  | fail (S S' : Script β) : Agree .fail S S'
  | read {k : E → VerifierProgram α} (x : E) {S S' : Script β} :
      Agree (k x) S S' → Agree (.read k) (.send x S) (.send x S')
  | sample {k : E → VerifierProgram α} {S S' : E → Script β} :
      (∀ c, Agree (k c) (S c) (S' c)) → Agree (.sample k) (.sample S) (.sample S')
  | grind {bits : Nat} {k : VerifierProgram α} {S S' : Script β} :
      Agree k S S' → Agree (.grind bits k) (.grind S) (.grind S')
  | commit {h wd r : Nat} {k : VerifierProgram α} (w : Word) {S S' : Script β} :
      Agree k S S' → Agree (.commit h wd r k) (.commit w S) (.commit w S')
  | query {i : Nat} {ps : List Nat} {k : List (List K) → VerifierProgram α}
      {S S' : List (List K) → Script β} :
      (∀ rows, Agree (k rows) (S rows) (S' rows)) → Agree (.query i ps k) (.query S) (.query S')

/-- **Scripts that agree along `P` give the same proof against `P`.** -/
theorem runFrom_congr {m : Type → Type} [Monad m] (F : KeccakState → m KeccakState)
    {P : VerifierProgram α} {S S' : Script β} (h : Agree P S S') :
    ∀ (sp : Sponge) (cs : List (Tree × Nat)),
      runFrom F P (some S) sp cs = runFrom F P (some S') sp cs := by
  induction h with
  | refl => intro _ _; rfl
  | ret => intro _ _; rfl
  | fail => intro _ _; rfl
  | read x _ ih =>
    intro sp cs
    simp only [runFrom, msgOf, afterSend, ih]
  | sample _ ih =>
    intro sp cs
    simp only [runFrom, afterSample, ih]
  | grind _ ih =>
    intro sp cs
    simp only [runFrom, afterGrind, ih]
  | commit w _ ih =>
    intro sp cs
    simp only [runFrom, wordOf, afterCommit, ih]
  | query _ ih =>
    intro sp cs
    simp only [runFrom, afterQuery, ih]

/-! ## Simulation -/

/-- **`S` and `S'` make the moves `P` reads until it fails**, and where `P` returns `a` they
return `b` and `c` with `R a b c`. -/
inductive Sim (R : α → β → γ → Prop) : VerifierProgram α → Script β → Script γ → Prop
  | ret {a : α} {b : β} {c : γ} : R a b c → Sim R (.ret a) (.ret b) (.ret c)
  | fail (S : Script β) (S' : Script γ) : Sim R .fail S S'
  | read {k : E → VerifierProgram α} (x : E) {S : Script β} {S' : Script γ} :
      Sim R (k x) S S' → Sim R (.read k) (.send x S) (.send x S')
  | sample {k : E → VerifierProgram α} {S : E → Script β} {S' : E → Script γ} :
      (∀ c, Sim R (k c) (S c) (S' c)) → Sim R (.sample k) (.sample S) (.sample S')
  | grind {bits : Nat} {k : VerifierProgram α} {S : Script β} {S' : Script γ} :
      Sim R k S S' → Sim R (.grind bits k) (.grind S) (.grind S')
  | commit {h wd r : Nat} {k : VerifierProgram α} (w : Word) {S : Script β} {S' : Script γ} :
      Sim R k S S' → Sim R (.commit h wd r k) (.commit w S) (.commit w S')
  | query {i : Nat} {ps : List Nat} {k : List (List K) → VerifierProgram α}
      {S : List (List K) → Script β} {S' : List (List K) → Script γ} :
      (∀ rows, Sim R (k rows) (S rows) (S' rows)) → Sim R (.query i ps k) (.query S) (.query S')

namespace Sim

theorem mono {R R' : α → β → γ → Prop} (hR : ∀ a b c, R a b c → R' a b c)
    {P : VerifierProgram α} {S : Script β} {S' : Script γ} (h : Sim R P S S') : Sim R' P S S' := by
  induction h with
  | ret h => exact .ret (hR _ _ _ h)
  | fail S S' => exact .fail S S'
  | read x _ ih => exact .read x ih
  | sample _ ih => exact .sample ih
  | grind _ ih => exact .grind ih
  | commit w _ ih => exact .commit w ih
  | query _ ih => exact .query ih

/-- **Simulations compose along `bind`.** -/
theorem bind {R : α → β → γ → Prop} {R' : α' → β' → γ' → Prop} {P : VerifierProgram α}
    {S : Script β} {S' : Script γ} (h : Sim R P S S') {f : α → VerifierProgram α'}
    {g : β → Script β'} {g' : γ → Script γ'} (hk : ∀ a b c, R a b c → Sim R' (f a) (g b) (g' c)) :
    Sim R' (P.bind f) (S.bind g) (S'.bind g') := by
  induction h with
  | ret h => exact hk _ _ _ h
  | fail S S' => exact .fail _ _
  | read x _ ih => exact .read x ih
  | sample _ ih => exact .sample ih
  | grind _ ih => exact .grind ih
  | commit w _ ih => exact .commit w ih
  | query _ ih => exact .query ih

/-- A simulation is an agreement. -/
theorem agree {R : α → β → β → Prop} {P : VerifierProgram α} {S S' : Script β}
    (h : Sim R P S S') : Agree P S S' := by
  induction h with
  | ret _ => exact .ret _ _ _
  | fail S S' => exact .fail S S'
  | read x _ ih => exact .read x ih
  | sample _ ih => exact .sample ih
  | grind _ ih => exact .grind ih
  | commit w _ ih => exact .commit w ih
  | query _ ih => exact .query ih

/-- **A simulation followed by agreements is an agreement.** -/
theorem bind_agree {R : α → β → γ → Prop} {P : VerifierProgram α} {S : Script β}
    {S' : Script γ} (h : Sim R P S S') {f : α → VerifierProgram α'} {g : β → Script β'}
    {g' : γ → Script β'} (hk : ∀ a b c, R a b c → Agree (f a) (g b) (g' c)) :
    Agree (P.bind f) (S.bind g) (S'.bind g') := by
  induction h with
  | ret h => exact hk _ _ _ h
  | fail S S' => exact .fail _ _
  | read x _ ih => exact .read x ih
  | sample _ ih => exact .sample ih
  | grind _ ih => exact .grind ih
  | commit w _ ih => exact .commit w ih
  | query _ ih => exact .query ih

/-- The values where a simulation ends are values its program can return. -/
theorem returns {R : α → β → γ → Prop} {P : VerifierProgram α} {S : Script β} {S' : Script γ}
    (h : Sim R P S S') : Sim (fun a b c ↦ R a b c ∧ VReturns P a) P S S' := by
  induction h with
  | ret h => exact .ret ⟨h, .ret _⟩
  | fail S S' => exact .fail S S'
  | read x _ ih => exact .read x (ih.mono fun _ _ _ h ↦ ⟨h.1, .read x h.2⟩)
  | sample _ ih => exact .sample fun c ↦ (ih c).mono fun _ _ _ h ↦ ⟨h.1, .sample c h.2⟩
  | grind _ ih => exact .grind (ih.mono fun _ _ _ h ↦ ⟨h.1, .grind h.2⟩)
  | commit w _ ih => exact .commit w (ih.mono fun _ _ _ h ↦ ⟨h.1, .commit h.2⟩)
  | query _ ih => exact .query fun rows ↦ (ih rows).mono fun _ _ _ h ↦ ⟨h.1, .query rows h.2⟩

end Sim

/-! ## One script along a program -/

/-- **`M` makes the moves the verifier's program `P` reads until `P` fails**: a send where `P`
reads, a sample where it samples, and so on; where `P` returns `a`, `M` returns `b` with `R a b`;
where `P` fails, anything. -/
inductive FollowsUpTo (R : α → β → Prop) : VerifierProgram α → Script β → Prop
  | ret {a : α} {b : β} : R a b → FollowsUpTo R (.ret a) (.ret b)
  | fail (M : Script β) : FollowsUpTo R .fail M
  | read {k : E → VerifierProgram α} (x : E) {M : Script β} :
      FollowsUpTo R (k x) M → FollowsUpTo R (.read k) (.send x M)
  | sample {k : E → VerifierProgram α} {M : E → Script β} :
      (∀ c, FollowsUpTo R (k c) (M c)) → FollowsUpTo R (.sample k) (.sample M)
  | grind {bits : Nat} {k : VerifierProgram α} {M : Script β} :
      FollowsUpTo R k M → FollowsUpTo R (.grind bits k) (.grind M)
  | commit {h wd r : Nat} {k : VerifierProgram α} {w : Word} {M : Script β} :
      FollowsUpTo R k M → FollowsUpTo R (.commit h wd r k) (.commit w M)
  | query {i : Nat} {ps : List Nat} {k : List (List K) → VerifierProgram α}
      {M : List (List K) → Script β} :
      (∀ rows, FollowsUpTo R (k rows) (M rows)) → FollowsUpTo R (.query i ps k) (.query M)

namespace FollowsUpTo

/-- A script that follows `P` with its own moves, beside itself. -/
theorem sim_self {R : α → β → Prop} {P : VerifierProgram α} {M : Script β}
    (h : FollowsUpTo R P M) : Sim (fun a b c ↦ R a b ∧ c = b) P M M := by
  induction h with
  | ret h => exact .ret ⟨h, rfl⟩
  | fail M => exact .fail M M
  | read x _ ih => exact .read x ih
  | sample _ ih => exact .sample ih
  | grind _ ih => exact .grind ih
  | commit _ ih => exact .commit _ ih
  | query _ ih => exact .query ih

/-- **A script that follows `P`, beside `P` run alongside its own moves**: the two make the same
moves until `P` fails, the script ending in `b` with `R a b`, the other in `P`'s value `a`. -/
theorem sim_alongside [Inhabited α] {R : α → β → Prop} {P : VerifierProgram α} {M : Script β}
    (h : FollowsUpTo R P M) (g : β → γ) :
    Sim (fun a b c ↦ R a b ∧ c = a) P M (alongside P (M.map g)) := by
  induction h with
  | ret h => exact .ret ⟨h, rfl⟩
  | fail M => exact .fail _ _
  | read x _ ih => exact .read x ih
  | sample _ ih => exact .sample ih
  | grind _ ih => exact .grind ih
  | commit _ ih => exact .commit _ ih
  | query _ ih => exact .query ih

/-- A script that follows `P` to the end, without failing, follows it up to failure. -/
theorem of_follows {f : α → β} {P : VerifierProgram α} {M : Script β} (h : Follows f P M) :
    FollowsUpTo (fun a b ↦ b = f a) P M := by
  induction h with
  | ret a => exact .ret rfl
  | send _ ih => exact .read _ ih
  | sample _ ih => exact .sample ih
  | grind _ ih => exact .grind ih
  | commit _ ih => exact .commit ih
  | query _ ih => exact .query ih

/-- Following along `bind`. -/
theorem bind {R : α → β → Prop} {R' : α' → β' → Prop} {P : VerifierProgram α} {M : Script β}
    (h : FollowsUpTo R P M) {f : α → VerifierProgram α'} {g : β → Script β'}
    (hk : ∀ a b, R a b → FollowsUpTo R' (f a) (g b)) : FollowsUpTo R' (P.bind f) (M.bind g) := by
  induction h with
  | ret h => exact hk _ _ h
  | fail M => exact .fail _
  | read x _ ih => exact .read x ih
  | sample _ ih => exact .sample ih
  | grind _ ih => exact .grind ih
  | commit _ ih => exact .commit ih
  | query _ ih => exact .query ih

end FollowsUpTo

end

end LeanVM.Prover.Script
