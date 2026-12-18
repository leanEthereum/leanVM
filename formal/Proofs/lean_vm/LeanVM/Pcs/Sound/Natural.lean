module

public import LeanVM.Protocol.Compile.Rom.RunC
public import LeanVM.Protocol.OpenWithHashC
public import Common.MonadMorphism
public import Spec.Schemes.LeanPcsVerifier

/-!
# leanPCS's hashes and the compiled run, through a monad morphism

A monad morphism `φ` (`φ (pure a) = pure a`, `φ (x >>= f) = φ x >>= φ ∘ f`) commutes with
SHAKE256-320 over a permutation (`shake256_320With_natural`) and with the compiled reading of a
program (`runWithHashC_natural`): each over the hash `H` and the permutation `F`, mapped by `φ`, is
the same over `φ ∘ H` and `φ ∘ F`.
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom

section Natural

variable {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
  (φ : ∀ {α : Type}, m α → n α) (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
  (F : KeccakState → m KeccakState)

include hbind in
omit [LawfulMonad m] [LawfulMonad n] in
theorem shakeAbsorbWith_natural : ∀ (blocks : Nat) (s : KeccakState) (d : Bytes),
    φ (shakeAbsorbWith F blocks s d) = shakeAbsorbWith (fun x ↦ φ (F x)) blocks s d
  | 0, _, _ => rfl
  | blocks + 1, s, d => by
    simp only [shakeAbsorbWith, hbind]
    exact bind_congr fun s' ↦ shakeAbsorbWith_natural blocks s' _

include hpure hbind in
omit [LawfulMonad m] [LawfulMonad n] in
/-- **SHAKE256-320 over `F` through a monad morphism `φ`** is SHAKE256-320 over `φ ∘ F`. -/
theorem shake256_320With_natural (d : Bytes) :
    φ (shake256_320With F d) = shake256_320With (fun x ↦ φ (F x)) d := by
  simp only [shake256_320With, hbind, hpure, shakeAbsorbWith_natural φ hbind]

include hpure hbind

omit [LawfulMonad m] [LawfulMonad n] in
theorem duplex_natural (sp : Sponge) :
    φ (duplex F sp) = duplex (fun x ↦ φ (F x)) sp := by
  simp only [duplex, hbind, hpure]

omit [LawfulMonad m] [LawfulMonad n] in
theorem absorb_natural (sp : Sponge) (x : E) (t : Nat) :
    φ (absorb F sp x t) = absorb (fun x ↦ φ (F x)) sp x t := by
  unfold absorb
  split <;> simp only [hbind, hpure, duplex_natural φ hpure hbind]

omit [LawfulMonad m] [LawfulMonad n] in
theorem squeeze_natural (sp : Sponge) :
    φ (squeeze F sp) = squeeze (fun x ↦ φ (F x)) sp := by
  unfold squeeze
  split <;> simp only [hbind, hpure, duplex_natural φ hpure hbind]

omit [LawfulMonad m] [LawfulMonad n] in
theorem absorbNonce_natural (sp : Sponge) (x : E) :
    φ (absorbNonce F sp x) = absorbNonce (fun x ↦ φ (F x)) sp x := by
  simp only [absorbNonce, hbind, hpure, absorb_natural φ hpure hbind, duplex_natural φ hpure hbind]

variable {dw : ℕ} (kit : HashKit dw) (cmp : Completion) (H : Bytes → m (Digest dw))

/-- **A monad morphism commutes with the compiled run.** -/
theorem runWithHashC_natural {α : Type} :
    ∀ (p : VerifierProgram α) (s : RunState dw) (h : List Ev),
      φ (runWithHashC kit cmp H F p s h) =
        runWithHashC kit cmp (fun x ↦ φ (H x)) (fun x ↦ φ (F x)) p s h
  | .ret a, s, h => by simp only [runWithHashC, hpure]
  | .fail, s, h => by simp only [runWithHashC, hpure]
  | .read k, s, h => by
    simp only [runWithHashC]
    split
    · simp only [hbind, absorb_natural φ hpure hbind]
      exact bind_congr fun sp ↦ runWithHashC_natural _ _ _
    · exact hpure _
  | .sample k, s, h => by
    simp only [runWithHashC, hbind, squeeze_natural φ hpure hbind]
    exact bind_congr fun r ↦ runWithHashC_natural _ _ _
  | .grind bits k, s, h => by
    simp only [runWithHashC]
    split
    · simp only [hbind, absorbNonce_natural φ hpure hbind]
      refine bind_congr fun r ↦ ?_
      split
      · exact runWithHashC_natural _ _ _
      · exact hpure _
    · exact hpure _
  | .commit ht w row k, s, h => by
    simp only [runWithHashC]
    split
    · simp only [hbind, absorb_natural φ hpure hbind]
      refine bind_congr fun sp0 ↦ bind_congr fun sp1 ↦ ?_
      exact runWithHashC_natural _ _ _
    · exact hpure _
  | .query i ps k, s, h => by
    simp only [runWithHashC]
    split
    · simp only [hbind, openWithHashC_natural φ hpure hbind]
      refine bind_congr fun o ↦ ?_
      split
      · exact runWithHashC_natural _ _ _
      · exact hpure _
    · exact hpure _

end Natural

end LeanPcs

end
