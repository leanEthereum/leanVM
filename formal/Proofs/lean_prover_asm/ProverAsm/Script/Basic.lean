module

public import Spec.Prover.Script

/-!
# Scripts: results, sequencing and the verifier beside the prover

The prover's models run as scripts (`LeanVM.Prover.Script`, the statement's prover language); the
statement's honest prover takes the verifier's value from each phase (`Script.alongside`). This
module holds the lemmas about scripts that the models share:

* `Script.Returns S a`: `a` is a value `S` can return, for some challenges and opened rows;
* `ProverAsm.Script.bind_assoc`, `ProverAsm.Script.bind_ret`, `Script.bind_ret_unit`: scripts are a monad;
  `ProverAsm.Script.ret_bind` by `rfl` (the first three under `ProverAsm`, since `lean_vm` proves the same
  names under `LeanVM.Prover.Script`, and a module importing both projects must not see them twice);
* `Script.bind_congr`: two continuations that agree on what `S` can return give the same script;
* `Script.returns_bind`, `Script.returns_map`: what a sequence can return;
* `Script.map` and its results;
* `Script.vbind_assoc`: verifier programs sequence associatively;
* `alongside` over a run of samples (`alongside_sampleChallenges`, `follow_sampleChallenges`);
* `Follows f P M`: the script `M` makes the moves the verifier's program `P` reads and returns `f`
  of `P`'s result; then `M` is `P`'s result beside `M`'s moves (`map_alongside_of_follows`).
-/

namespace LeanVM.Prover.Script

open LeanVM.Parameters LeanVM.Protocol.Compile

@[expose] public section

variable {α β γ : Type}

/-- **`a` is a value `S` can return**: at some leaf of `S`, for some challenges and rows. -/
inductive Returns : Script α → α → Prop
  | ret (a : α) : Returns (.ret a) a
  | send {x : E} {k : Script α} {a : α} : Returns k a → Returns (.send x k) a
  | sample {k : E → Script α} (c : E) {a : α} : Returns (k c) a → Returns (.sample k) a
  | grind {k : Script α} {a : α} : Returns k a → Returns (.grind k) a
  | commit {w : Word} {k : Script α} {a : α} : Returns k a → Returns (.commit w k) a
  | query {k : List (List K) → Script α} (r : List (List K)) {a : α} :
      Returns (k r) a → Returns (.query k) a

/-- A function of a script's value. -/
def map (f : α → β) (S : Script α) : Script β := S.bind fun a ↦ .ret (f a)

@[simp] theorem _root_.ProverAsm.Script.ret_bind (a : α) (f : α → Script β) : (Script.ret a).bind f = f a := rfl

theorem _root_.ProverAsm.Script.bind_assoc (S : Script α) (f : α → Script β) (g : β → Script γ) :
    (S.bind f).bind g = S.bind fun a ↦ (f a).bind g := by
  induction S with
  | ret a => rfl
  | send x k ih => exact congrArg (Script.send x) ih
  | sample k ih => exact congrArg Script.sample (funext ih)
  | grind k ih => exact congrArg Script.grind ih
  | commit w k ih => exact congrArg (Script.commit w) ih
  | query k ih => exact congrArg Script.query (funext ih)

theorem _root_.ProverAsm.Script.bind_ret (S : Script α) : S.bind Script.ret = S := by
  induction S with
  | ret a => rfl
  | send x k ih => exact congrArg (Script.send x) ih
  | sample k ih => exact congrArg Script.sample (funext ih)
  | grind k ih => exact congrArg Script.grind ih
  | commit w k ih => exact congrArg (Script.commit w) ih
  | query k ih => exact congrArg Script.query (funext ih)

theorem bind_ret_unit (S : Script Unit) : S.bind (fun _ ↦ .ret ()) = S := by
  rw [show (fun _ : Unit ↦ (Script.ret () : Script Unit)) = Script.ret from funext fun _ ↦ rfl,
    ProverAsm.Script.bind_ret]

/-- **Continuations that agree on what `S` can return** give the same script. -/
theorem bind_congr {S : Script α} {f g : α → Script β} (h : ∀ a, Returns S a → f a = g a) :
    S.bind f = S.bind g := by
  induction S with
  | ret a => exact h a (.ret a)
  | send x k ih => exact congrArg (Script.send x) (ih fun a ha ↦ h a (.send ha))
  | sample k ih => exact congrArg Script.sample (funext fun c ↦ ih c fun a ha ↦ h a (.sample c ha))
  | grind k ih => exact congrArg Script.grind (ih fun a ha ↦ h a (.grind ha))
  | commit w k ih => exact congrArg (Script.commit w) (ih fun a ha ↦ h a (.commit ha))
  | query k ih => exact congrArg Script.query (funext fun r ↦ ih r fun a ha ↦ h a (.query r ha))

/-- A value of `S.bind f` is a value of `f a` for a value `a` of `S`. -/
theorem returns_bind {S : Script α} {f : α → Script β} {b : β} (h : Returns (S.bind f) b) :
    ∃ a, Returns S a ∧ Returns (f a) b := by
  induction S with
  | ret a => exact ⟨a, .ret a, h⟩
  | send x k ih =>
    cases h with
    | send h => obtain ⟨a, ha, hb⟩ := ih h; exact ⟨a, .send ha, hb⟩
  | sample k ih =>
    cases h with
    | sample c h => obtain ⟨a, ha, hb⟩ := ih c h; exact ⟨a, .sample c ha, hb⟩
  | grind k ih =>
    cases h with
    | grind h => obtain ⟨a, ha, hb⟩ := ih h; exact ⟨a, .grind ha, hb⟩
  | commit w k ih =>
    cases h with
    | commit h => obtain ⟨a, ha, hb⟩ := ih h; exact ⟨a, .commit ha, hb⟩
  | query k ih =>
    cases h with
    | query r h => obtain ⟨a, ha, hb⟩ := ih r h; exact ⟨a, .query r ha, hb⟩

/-- A value of `S.map f` is `f a` for a value `a` of `S`. -/
theorem returns_map {S : Script α} {f : α → β} {b : β} (h : Returns (S.map f) b) :
    ∃ a, Returns S a ∧ b = f a := by
  obtain ⟨a, ha, hb⟩ := returns_bind h
  cases hb
  exact ⟨a, ha, rfl⟩

theorem map_bind (S : Script α) (f : α → β) (g : β → Script γ) :
    (S.map f).bind g = S.bind fun a ↦ g (f a) := by
  rw [map, ProverAsm.Script.bind_assoc]; rfl

/-! ## The verifier beside the prover -/

open LeanVM.Protocol.Compile.VerifierProgram (sampleChallenges sampleChallenge)

@[simp] theorem vret_bind (a : α) (f : α → VerifierProgram β) :
    (VerifierProgram.ret a).bind f = f a := rfl

@[simp] theorem vpure_bind (a : α) (f : α → VerifierProgram β) :
    (pure a : VerifierProgram α).bind f = f a := rfl

/-- Sequencing of verifier programs is associative. -/
theorem vbind_assoc (P : VerifierProgram α) (f : α → VerifierProgram β)
    (g : β → VerifierProgram γ) : (P.bind f).bind g = P.bind fun a ↦ (f a).bind g := by
  induction P with
  | ret a => rfl
  | fail => rfl
  | read k ih => exact congrArg VerifierProgram.read (funext ih)
  | sample k ih => exact congrArg VerifierProgram.sample (funext ih)
  | grind b k ih => exact congrArg (VerifierProgram.grind b) ih
  | commit h w r k ih => exact congrArg (VerifierProgram.commit h w r) ih
  | query i ps k ih => exact congrArg (VerifierProgram.query i ps) (funext ih)

theorem vbind_ret (P : VerifierProgram α) : P.bind VerifierProgram.ret = P := by
  induction P with
  | ret a => rfl
  | fail => rfl
  | read k ih => exact congrArg VerifierProgram.read (funext ih)
  | sample k ih => exact congrArg VerifierProgram.sample (funext ih)
  | grind b k ih => exact congrArg (VerifierProgram.grind b) ih
  | commit h w r k ih => exact congrArg (VerifierProgram.commit h w r) ih
  | query i ps k ih => exact congrArg (VerifierProgram.query i ps) (funext ih)

/-- `vbind_assoc` with the outer sequencing written `>>=`, as `do` blocks write it. -/
theorem vbind_assoc' (P : VerifierProgram α) (f : α → VerifierProgram β)
    (g : β → VerifierProgram γ) : (P.bind f >>= g) = P.bind fun a ↦ (f a).bind g :=
  vbind_assoc P f g

theorem sampleChallenges_succ_bind (n : Nat) (k : List E → VerifierProgram α) :
    (sampleChallenges (n + 1)).bind k =
      .sample fun x ↦ (sampleChallenges n).bind fun xs ↦ k (x :: xs) := by
  show ((VerifierProgram.sample VerifierProgram.ret).bind fun x ↦
      (sampleChallenges n).bind fun xs ↦ VerifierProgram.ret (x :: xs)).bind k = _
  exact congrArg VerifierProgram.sample (funext fun x ↦ vbind_assoc (sampleChallenges n) _ k)

theorem sampleN_succ_bind (n : Nat) (S : List E → Script β) :
    (sampleN (n + 1)).bind S = .sample fun x ↦ (sampleN n).bind fun xs ↦ S (x :: xs) := by
  show ((Script.sample Script.ret).bind fun x ↦
      (sampleN n).bind fun xs ↦ Script.ret (x :: xs)).bind S = _
  exact congrArg Script.sample (funext fun x ↦ ProverAsm.Script.bind_assoc (sampleN n) _ S)

/-- **A run of samples beside the same samples**: the samples, then each continuation beside the
other. -/
theorem alongside_sampleChallenges [Inhabited α] (n : Nat) (k : List E → VerifierProgram α)
    (S : List E → Script β) :
    alongside ((sampleChallenges n).bind k) ((sampleN n).bind S) =
      (sampleN n).bind fun zs ↦ alongside (k zs) (S zs) := by
  induction n generalizing k S with
  | zero => rfl
  | succ n ih =>
    rw [sampleChallenges_succ_bind, sampleN_succ_bind, sampleN_succ_bind]
    exact congrArg Script.sample (funext fun x ↦ ih _ _)

/-- **The script of a run of samples** is the same samples. -/
theorem follow_sampleChallenges [Inhabited α] (n : Nat) (f : List E → α) :
    follow ((sampleChallenges n).bind fun zs ↦ .ret (f zs)) =
      (sampleN n).bind fun zs ↦ .ret (f zs) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [sampleChallenges_succ_bind, sampleN_succ_bind]
    exact congrArg Script.sample (funext fun x ↦ ih _)

/-! ## A script that returns the verifier's value -/

/-- **`M` follows the verifier's program `P` and returns `f` of its result**: a send where `P`
reads, a sample where it samples, and so on, never where `P` fails, and at each leaf of `P`'s
`ret a`, `ret (f a)`. -/
inductive Follows {α β : Type} (f : α → β) : VerifierProgram α → Script β → Prop
  | ret (a : α) : Follows f (.ret a) (.ret (f a))
  | send {k : E → VerifierProgram α} {x : E} {S : Script β} :
      Follows f (k x) S → Follows f (.read k) (.send x S)
  | sample {k : E → VerifierProgram α} {S : E → Script β} :
      (∀ c, Follows f (k c) (S c)) → Follows f (.sample k) (.sample S)
  | grind {bits : Nat} {k : VerifierProgram α} {S : Script β} :
      Follows f k S → Follows f (.grind bits k) (.grind S)
  | commit {height width row : Nat} {k : VerifierProgram α} {w : Word} {S : Script β} :
      Follows f k S → Follows f (.commit height width row k) (.commit w S)
  | query {i : Nat} {ps : List Nat} {k : List (List K) → VerifierProgram α}
      {S : List (List K) → Script β} :
      (∀ rows, Follows f (k rows) (S rows)) → Follows f (.query i ps k) (.query S)

theorem map_map (S : Script α) (f : α → β) (g : β → γ) : (S.map f).map g = S.map (g ∘ f) := by
  rw [map, map, map, ProverAsm.Script.bind_assoc]; rfl

/-- **A script that follows `P`** is `P`'s result, mapped, beside its own moves: whatever it
returns, the verifier's value gives it back. -/
theorem map_alongside_of_follows [Inhabited α] {f : α → β} {P : VerifierProgram α} {M : Script β}
    (h : Follows f P M) (g : β → γ) : (alongside P (M.map g)).map f = M := by
  induction h with
  | ret a => rfl
  | send _ ih => exact congrArg (Script.send _) ih
  | sample _ ih => exact congrArg Script.sample (funext ih)
  | grind _ ih => exact congrArg Script.grind ih
  | commit _ ih => exact congrArg (Script.commit _) ih
  | query _ ih => exact congrArg Script.query (funext ih)

end

end LeanVM.Prover.Script
