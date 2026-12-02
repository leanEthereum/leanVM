module

public import X86Bridge.PinMoves
public import LeanVM.Prover.Corr

/-!
# A program of the Rust's moves beside a script that follows the verifier

`Match` (`PinMoves`) walks three programs at once: the Rust's moves, the verifier's program and the script beside it.
A phase whose script is `Script.alongside P S` splits into two independent facts:

* `Sim R M S`: the Rust's moves `M` are the script `S`'s, value for value (`vE`); a grind of zero bits and a Merkle
  hint beside nothing; the results related by `R`. A pin of the Rust's model against `formal/`'s executable prover;
* `Follows R' S P cs` (`formal/`'s completeness): `S` meets every move of `P`, which never fails.

`match_of_sim` composes them (no grind of nonzero bits inside: the verifier's bits are not in the script); a phase
that starts with such a grind takes it by `Match.grind` first, the rest by `match_of_sim` with a challenge held.
`alongside_corr`: two scripts with the same moves (`Corr`) give the same `alongside`, so `S` may return more than
the phase's script (data the next phases read).
-/

@[expose] public section

namespace X86Bridge.Pin

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover LeanVM.Protocol.Whir.Complete
open X86Bridge.BatchAD (vE)
open X86.Model (V)
open X86.Pilot.StackOpenModel (Mv)

/-- **The moves of `M` are those of the script `S`**, value for value: a send beside a send of its value, a sample
beside a sample (for every challenge), a grind of zero bits and a Merkle hint beside nothing; the results in `R`. -/
inductive Sim {α β : Type} (R : α → β → Prop) : Mv α → Script β → Prop where
  | ret {a : α} {b : β} (h : R a b) : Sim R (.ret a) (.ret b)
  | send {x : V} {e : E} {k : Mv α} {S : Script β} (he : vE x = e) (h : Sim R k S) : Sim R (.send x k) (.send e S)
  | sample {k : V → Mv α} {S : E → Script β} (h : ∀ c, Sim R (k c) (S (vE c))) : Sim R (.sample k) (.sample S)
  | grind0 {k : Mv α} {S : Script β} (h : Sim R k S) : Sim R (.grind 0 k) S
  | hint {ps : List X86.Pilot.StackOpenModel.Path} {k : Mv α} {S : Script β} (h : Sim R k S) :
      Sim R (.hint ps k) S

namespace Sim

variable {α β α' β' : Type}

theorem mono {R R' : α → β → Prop} (hR : ∀ a b, R a b → R' a b) {M : Mv α} {S : Script β} (h : Sim R M S) :
    Sim R' M S := by
  induction h with
  | ret h => exact .ret (hR _ _ h)
  | send he _ ih => exact .send he ih
  | sample _ ih => exact .sample ih
  | grind0 _ ih => exact .grind0 ih
  | hint _ ih => exact .hint ih

/-- **Simulations compose along `bind`.** -/
theorem bind {R : α → β → Prop} {R2 : α' → β' → Prop} {f : α → Mv α'} {g : β → Script β'}
    (hk : ∀ a b, R a b → Sim R2 (f a) (g b)) {M : Mv α} {S : Script β} (h : Sim R M S) :
    Sim R2 (M.bind f) (S.bind g) := by
  induction h with
  | ret h => exact hk _ _ h
  | send he _ ih => exact .send he ih
  | sample _ ih => exact .sample ih
  | grind0 _ ih => exact .grind0 ih
  | hint _ ih => exact .hint ih

theorem bind' {R : α → β → Prop} {R2 : α' → β' → Prop} {f : α → Mv α'} {g : β → Script β'}
    {M : Mv α} {S : Script β} (h : Sim R M S) (hk : ∀ a b, R a b → Sim R2 (f a) (g b)) :
    Sim R2 (M.bind f) (S >>= g) :=
  bind hk h

end Sim

/-! ## The moves -/

theorem sim_sendE {x : V} {e : E} (he : vE x = e) : Sim (fun _ _ => True) (Mv.sendE x) (Script.sendE e) :=
  .send he (.ret trivial)

theorem sim_sendAll : ∀ (xs : List V) (es : List E), xs.map vE = es →
    Sim (fun _ _ => True) (Mv.sendAll xs) (Script.sendList es)
  | [], [], _ => .ret trivial
  | x :: xs, e :: es, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    exact .send h.1 (sim_sendAll xs es h.2)
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem sim_sampleE : Sim (fun c e => vE c = e) Mv.sampleE Script.sampleE := .sample fun _ => .ret rfl

theorem sim_sampleN : ∀ n, Sim (fun cs es => cs.map vE = es ∧ cs.length = n) (Mv.sampleN n) (Script.sampleN n)
  | 0 => .ret ⟨rfl, rfl⟩
  | n + 1 => .sample fun c => (sim_sampleN n).bind' fun cs es h =>
      .ret (by simp only [List.map_cons, h.1, List.length_cons, h.2, and_self])

theorem sim_grindE0 : Sim (fun _ _ => True) (Mv.grindE 0) (Script.ret ()) := .grind0 (.ret trivial)

/-! ## Beside the verifier -/

/-- **A simulation of a script that follows the verifier is a `Match`**: the Rust's moves are the verifier's beside
`alongside`, the results related through the script's. `held` only before a sample. -/
theorem match_of_sim {α β γ : Type} [Inhabited γ] {R : α → β → Prop} {R' : Commits → β → γ → Prop}
    {Q : α → γ → γ → Trees → Prop} {nt : Trees} {cs : Commits}
    (hQ : ∀ a b c, R a b → R' cs b c → Q a c c nt)
    {M : Mv α} {S : Script β} (hs : Sim R M S) :
    ∀ {P : VerifierProgram γ}, Follows R' S P cs → ∀ {held : Bool}, (held = false ∨ ∃ k, M = .sample k) →
      Match Q nt held M P (Script.alongside P S) := by
  induction hs with
  | @ret a b h =>
    intro P hf held hh
    have hh' : held = false := by
      rcases hh with h | ⟨k, hk⟩
      · exact h
      · cases hk
    subst hh'
    cases P <;> simp only [Follows] at hf
    exact .ret (hQ _ _ _ h hf)
  | @send x e k S he _ ih =>
    intro P hf held hh
    have hh' : held = false := by
      rcases hh with h | ⟨k, hk⟩
      · exact h
      · cases hk
    subst hh'
    cases P <;> simp only [Follows] at hf
    rename_i k'
    exact .send he (he ▸ ih (he ▸ hf) (Or.inl rfl))
  | @sample k S _ ih =>
    intro P hf held _
    cases P <;> simp only [Follows] at hf
    exact .sample fun c => ih c (hf (vE c)) (Or.inl rfl)
  | grind0 _ ih =>
    intro P hf held hh
    have hh' : held = false := by
      rcases hh with h | ⟨k, hk⟩
      · exact h
      · cases hk
    subst hh'
    exact .grind0 (ih hf (Or.inl rfl))
  | hint _ ih =>
    intro P hf held hh
    have hh' : held = false := by
      rcases hh with h | ⟨k, hk⟩
      · exact h
      · cases hk
    subst hh'
    exact .hint (ih hf (Or.inl rfl))

/-- Two scripts with the same moves give the same `alongside`. -/
theorem alongside_corr {β β' γ : Type} [Inhabited γ] {R : β → β' → Prop} :
    ∀ (S : Script β) (S' : Script β'), Corr R S S' → ∀ P : VerifierProgram γ,
      Script.alongside P S = Script.alongside P S'
  | .ret _, .ret _, _, P => by cases P <;> rfl
  | .send x k, .send y k', h, P => by
    obtain ⟨rfl, h⟩ := h
    cases P <;> simp only [Script.alongside]
    rename_i f
    exact congrArg _ (alongside_corr k k' h _)
  | .sample k, .sample k', h, P => by
    cases P <;> simp only [Script.alongside]
    rename_i f
    exact congrArg _ (funext fun c => alongside_corr (k c) (k' c) (h c) _)
  | .grind o k, .grind o' k', h, P => by
    obtain ⟨rfl, h⟩ := h
    cases P <;> simp only [Script.alongside]
    exact congrArg _ (alongside_corr k k' h _)
  | .commit w k, .commit w' k', h, P => by
    obtain ⟨rfl, h⟩ := h
    cases P <;> simp only [Script.alongside]
    exact congrArg _ (alongside_corr k k' h _)
  | .query k, .query k', h, P => by
    cases P <;> simp only [Script.alongside]
    exact congrArg _ (funext fun r => alongside_corr (k r) (k' r) (h r) _)
  | .ret _, .send _ _, h, _ | .ret _, .sample _, h, _ | .ret _, .grind _ _, h, _ | .ret _, .commit _ _, h, _
  | .ret _, .query _, h, _ | .send _ _, .ret _, h, _ | .send _ _, .sample _, h, _ | .send _ _, .grind _ _, h, _
  | .send _ _, .commit _ _, h, _ | .send _ _, .query _, h, _ | .sample _, .ret _, h, _
  | .sample _, .send _ _, h, _ | .sample _, .grind _ _, h, _ | .sample _, .commit _ _, h, _
  | .sample _, .query _, h, _ | .grind _ _, .ret _, h, _ | .grind _ _, .send _ _, h, _
  | .grind _ _, .sample _, h, _ | .grind _ _, .commit _ _, h, _ | .grind _ _, .query _, h, _
  | .commit _ _, .ret _, h, _ | .commit _ _, .send _ _, h, _ | .commit _ _, .sample _, h, _
  | .commit _ _, .grind _ _, h, _ | .commit _ _, .query _, h, _ | .query _, .ret _, h, _
  | .query _, .send _ _, h, _ | .query _, .sample _, h, _ | .query _, .grind _ _, h, _
  | .query _, .commit _ _, h, _ => h.elim

/-- A `Match` with the Rust's moves mapped: the results through `f`. -/
theorem match_map {α α' γ β : Type} {Q : α' → γ → β → Trees → Prop} (f : α → α') :
    ∀ {nt : Trees} {held : Bool} {M : Mv α} {P : VerifierProgram γ} {S : Script β},
      Match (fun a a' b nt => Q (f a) a' b nt) nt held M P S → Match Q nt held (M.bind fun a => .ret (f a)) P S := by
  intro nt held M P S h
  induction h with
  | ret hq => exact .ret hq
  | send he _ ih => exact .send he ih
  | sample _ ih => exact .sample ih
  | grind h0 h64 _ ih => exact .grind h0 h64 ih
  | grindS h0 h64 _ ih => exact .grindS h0 h64 ih
  | grind0 _ ih => exact .grind0 ih
  | hint _ ih => exact .hint ih
  | commit h1 h2 _ ih => exact .commit h1 h2 ih
  | query hi _ ih => exact .query hi ih

end X86Bridge.Pin

end
