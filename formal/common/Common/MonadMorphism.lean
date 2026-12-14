module

public import Statement.Keccak

/-!
# Monad morphisms and the generic combinators

A monad morphism `φ` (`φ (pure a) = pure a`, `φ (x >>= f) = φ x >>= φ ∘ f`) commutes with `map`,
`List.mapM` and Keccak-256 over a permutation: each over `π` becomes the same over `φ ∘ π`. This
module holds them with no probability in sight, so that what needs one does not wait for
`Common.Probability`.
-/

@[expose] public section

namespace LeanVM.Protocol.KeccakHash

open LeanVM.Semantics (KeccakState)

section Map

variable {m n : Type → Type} [Monad m] [Monad n] (φ : ∀ {α}, m α → n α)
  (hpure : ∀ {α} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
  (P : KeccakState → m KeccakState)

include hbind in
/-- Absorbing through a monad morphism. -/
theorem absorbWith_natural : ∀ (blocks : Nat) (s : KeccakState) (d : List UInt8),
    φ (absorbWith P blocks s d) = absorbWith (fun x ↦ φ (P x)) blocks s d
  | 0, _, _ => rfl
  | blocks + 1, s, d => by
    simp only [absorbWith, hbind]
    exact bind_congr fun s' ↦ absorbWith_natural blocks s' _

include hpure hbind in
/-- **Keccak-256 over `π` through a monad morphism `φ`** is Keccak-256 over `φ ∘ π`. -/
theorem keccak256With_natural (d : List UInt8) :
    φ (LeanVM.Protocol.KeccakHash.keccak256With P d) =
      LeanVM.Protocol.KeccakHash.keccak256With (fun x ↦ φ (P x)) d := by
  simp only [LeanVM.Protocol.KeccakHash.keccak256With, hbind, hpure, absorbWith_natural φ hbind]

end Map

end LeanVM.Protocol.KeccakHash

namespace HashSig.OverPermutation

section Natural

variable {m n : Type → Type} [Monad m] [LawfulMonad m] [Monad n] [LawfulMonad n]
  (φ : ∀ {α}, m α → n α) (hpure : ∀ {α} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))

include hpure hbind in
/-- A map through a monad morphism. -/
theorem map_natural {α β : Type} (f : α → β) (x : m α) : φ (f <$> x) = f <$> φ x := by
  rw [map_eq_pure_bind, hbind, map_eq_pure_bind]
  simp only [hpure]

include hpure hbind in
theorem mapM_natural {α β : Type} (f : α → m β) :
    ∀ l : List α, φ (l.mapM f) = l.mapM fun a ↦ φ (f a)
  | [] => by simp only [List.mapM_nil, hpure]
  | a :: l => by
    simp only [List.mapM_cons, hbind, hpure, mapM_natural f l]

end Natural

end HashSig.OverPermutation

end
