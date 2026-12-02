module

public import X86Bridge.PinMoves

/-!
# Composing `Match`es

`match_bind`: a `Match` of three programs, then a `Match` of their continuations for every related result, is a
`Match` of the binds; so a phase's `Match` splits along the Rust call tree. `match_alongside`: a `Match` beside the
raw script is one beside `Script.alongside` of the same verifier program, which ends in the verifier's value (the
script's then the verifier's, the form `ProvePhases` states each phase in).
-/

@[expose] public section

namespace X86Bridge.Pin

open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Compile
open X86.Pilot.StackOpenModel (Mv)

/-- **A `Match` of binds**, from one of the heads and one of the continuations at every related result. -/
theorem match_bind {α γ β α' γ' β' : Type} {Q : α → γ → β → Trees → Prop}
    {R : α' → γ' → β' → Trees → Prop} {nt : Trees} {held : Bool} {M : Mv α} {P : VerifierProgram γ} {S : Script β}
    (hm : Match Q nt held M P S)
    {f : α → Mv α'} {g : γ → VerifierProgram γ'} {h : β → Script β'}
    (hk : ∀ a a' b nt', Q a a' b nt' → Match R nt' false (f a) (g a') (h b)) :
    Match R nt held (M.bind f) (P.bind g) (S.bind h) := by
  induction hm with
  | ret hq => exact hk _ _ _ _ hq
  | send he _ ih => exact Match.send he ih
  | sample _ ih => exact Match.sample fun c => ih c
  | grind h0 h64 _ ih => exact Match.grind h0 h64 ih
  | grindS h0 h64 _ ih => exact Match.grindS h0 h64 ih
  | grind0 _ ih => exact Match.grind0 ih
  | hint _ ih => exact Match.hint ih
  | commit h1 h2 _ ih => exact Match.commit h1 h2 ih
  | query hi _ ih => exact Match.query hi fun rows hr => ih rows hr

/-- **Beside `alongside`**: the third result is the verifier's. -/
theorem match_alongside {α γ β : Type} [Inhabited γ] {Q : α → γ → β → Trees → Prop} {nt : Trees}
    {held : Bool} {M : Mv α} {P : VerifierProgram γ} {S : Script β} (hm : Match Q nt held M P S) :
    Match (fun a a' b' nt => b' = a' ∧ ∃ b, Q a a' b nt) nt held M P (Script.alongside P S) := by
  induction hm with
  | ret hq => exact Match.ret ⟨rfl, _, hq⟩
  | send he _ ih => exact Match.send he ih
  | sample _ ih => exact Match.sample fun c => ih c
  | grind h0 h64 _ ih => exact Match.grind h0 h64 ih
  | grindS h0 h64 _ ih => exact Match.grindS h0 h64 ih
  | grind0 _ ih => exact Match.grind0 ih
  | hint _ ih => exact Match.hint ih
  | commit h1 h2 _ ih => exact Match.commit h1 h2 ih
  | query hi _ ih => exact Match.query hi fun rows hr => ih rows hr

/-- A `Match` with a weaker result relation. -/
theorem match_mono {α γ β : Type} {Q R : α → γ → β → Trees → Prop}
    (hQR : ∀ a a' b nt, Q a a' b nt → R a a' b nt)
    {nt : Trees} {held : Bool} {M : Mv α} {P : VerifierProgram γ} {S : Script β} (hm : Match Q nt held M P S) :
    Match R nt held M P S := by
  induction hm with
  | ret hq => exact Match.ret (hQR _ _ _ _ hq)
  | send he _ ih => exact Match.send he ih
  | sample _ ih => exact Match.sample fun c => ih c
  | grind h0 h64 _ ih => exact Match.grind h0 h64 ih
  | grindS h0 h64 _ ih => exact Match.grindS h0 h64 ih
  | grind0 _ ih => exact Match.grind0 ih
  | hint _ ih => exact Match.hint ih
  | commit h1 h2 _ ih => exact Match.commit h1 h2 ih
  | query hi _ ih => exact Match.query hi fun rows hr => ih rows hr

end X86Bridge.Pin

end
