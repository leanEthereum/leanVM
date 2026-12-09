module

public import Common.MonadMorphism
public import Statement.HashSignatures

/-!
# The schemes' shared algorithms through a monad morphism

leanXMSS and leanSPHINCS are written over a permutation `π` in any monad. A monad morphism `φ`
(`φ (pure a) = pure a`, `φ (x >>= f) = φ x >>= φ ∘ f`) carries each of their algorithms over `π`
to the same algorithm over `φ ∘ π`. This module proves it for the combinators both schemes share
(`HashSig.OverPermutation`), from Keccak-256's (`keccak256With_natural`); `XmssSecurity.Natural` and
`Sphincs.Natural` for each scheme. The statement's games are read in VCVio by such a morphism
(`Rpm.toOracleComp`).
-/

@[expose] public section

namespace HashSig.OverPermutation

open LeanVM.Semantics (KeccakState)
open LeanVM.Protocol.KeccakHash (keccak256With_natural)

section Natural

variable {m n : Type → Type} [Monad m] [LawfulMonad m] [Monad n] [LawfulMonad n]
  (φ : ∀ {α}, m α → n α) (hpure : ∀ {α} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))

include hpure hbind in
theorem keccakHash_natural (π : KeccakState → m KeccakState) (input : HashInput) :
    φ (keccakHash π input) = keccakHash (fun x ↦ φ (π x)) input := by
  rw [keccakHash, map_natural φ hpure hbind, keccak256With_natural φ hpure hbind, keccakHash]

omit [LawfulMonad m] [LawfulMonad n] in
include hpure hbind in
theorem sequenceFin_natural {α : Type} :
    ∀ {k : Nat} (c : Fin k → m α), φ (sequenceFin c) = sequenceFin fun i ↦ φ (c i)
  | 0, _ => by simp only [sequenceFin, hpure]
  | k + 1, c => by
    simp only [sequenceFin, hbind, hpure]
    exact bind_congr fun head ↦ by rw [sequenceFin_natural]

omit [LawfulMonad m] [LawfulMonad n] in
include hpure hbind in
theorem walkChain_natural {bits top : Nat} (step : Fin top → BitVec bits → m (BitVec bits)) :
    ∀ (start steps : Nat) (value : BitVec bits),
      φ (walkChain step start steps value) =
        walkChain (fun t v ↦ φ (step t v)) start steps value
  | _, 0, _ => by simp only [walkChain, hpure]
  | start, steps + 1, value => by
    simp only [walkChain, hbind, walkChain_natural step start steps]
    refine bind_congr fun previous ↦ ?_
    split <;> simp only [hpure]

omit [LawfulMonad m] [LawfulMonad n] in
include hpure hbind in
theorem foldPathWith_natural {α : Type} (pair : α → α → HashInput)
    (node : Nat → Nat → HashInput → m α) (index : Nat) (path : Nat → α) :
    ∀ (levels : Nat) (value : α),
      φ (foldPathWith pair node index path levels value) =
        foldPathWith pair (fun l i x ↦ φ (node l i x)) index path levels value
  | 0, _ => by simp only [foldPathWith, hpure]
  | l + 1, value => by
    simp only [foldPathWith, hbind, foldPathWith_natural pair node index path l]

omit [LawfulMonad m] [LawfulMonad n] in
include hpure hbind in
theorem foldPath_natural (node : Nat → Nat → HashInput → m Digest) (index : Nat)
    (path : Nat → Digest) :
    ∀ (levels : Nat) (value : Digest),
      φ (foldPath node index path levels value) =
        foldPath (fun l i x ↦ φ (node l i x)) index path levels value :=
  foldPathWith_natural φ hpure hbind nodePayload node index path

omit [LawfulMonad m] [LawfulMonad n] in
include hbind in
theorem buildTreeWith_natural {α : Type} (pair : α → α → HashInput) (leaf : Nat → m α)
    (node : Nat → Nat → HashInput → m α) :
    ∀ (level index : Nat),
      φ (buildTreeWith pair leaf node level index) =
        buildTreeWith pair (fun i ↦ φ (leaf i)) (fun l i x ↦ φ (node l i x)) level index
  | 0, _ => rfl
  | l + 1, index => by
    simp only [buildTreeWith, hbind, buildTreeWith_natural pair leaf node l]

omit [LawfulMonad m] [LawfulMonad n] in
include hbind in
theorem buildTree_natural (leaf : Nat → m Digest) (node : Nat → Nat → HashInput → m Digest) :
    ∀ (level index : Nat),
      φ (buildTree leaf node level index) =
        buildTree (fun i ↦ φ (leaf i)) (fun l i x ↦ φ (node l i x)) level index :=
  buildTreeWith_natural φ hbind nodePayload leaf node

end Natural

end HashSig.OverPermutation
