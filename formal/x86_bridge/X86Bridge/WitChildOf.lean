module

public import X86Bridge.WitAgg

/-!
# `aggregate`'s children, pointwise

`firstError_forall₂`: `firstError` returning values is a pointwise success. `childOf_ok`: what `childOf` returning a
child says (its statement's claims are the input's, its carried claim is `claimFromSums` at the proof's point, its sums
are `bytecodeSums`' there).
-/

@[expose] public section

namespace X86Bridge.Wit

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.FvEntry LeanVM.Node
open LeanVM.Protocol.Verifier

theorem firstError_forall₂ {α β ε : Type} {f : α → Except ε β} :
    ∀ {l : List α} {r : List β}, firstError (l.map f) = .ok r → List.Forall₂ (fun a b => f a = .ok b) l r
  | [], r, h => by
    simp only [firstError, List.map_nil, List.mapM_nil] at h
    have : r = [] := by
      have := Except.ok.inj h
      exact this.symm
    subst this
    exact .nil
  | a :: l, r, h => by
    simp only [firstError, List.map_cons, List.mapM_cons, bindE_iff] at h
    obtain ⟨b, hb, bs, hbs, h⟩ := h
    have h' := Except.ok.inj h
    rw [← h']
    exact .cons hb (firstError_forall₂ hbs)

theorem forall₂_map {α β γ : Type} {R : α → β → Prop} {g : β → γ} {h : α → γ} (hR : ∀ a b, R a b → g b = h a) :
    ∀ {l : List α} {r : List β}, List.Forall₂ R l r → r.map g = l.map h
  | _, _, .nil => rfl
  | _, _, .cons hab hl => by
    simp only [List.map_cons, hR _ _ hab, forall₂_map hR hl]

theorem forall₂_length {α β : Type} {R : α → β → Prop} {l : List α} {r : List β} (h : List.Forall₂ R l r) :
    r.length = l.length := h.length_eq.symm

/-- **`childOf` returning a child**: its statement is the input's claims and `claimFromSums` at the proof's point. -/
theorem childOf_ok {bytecode : List K} {table : Array K} {seed : Digest} {ch : AggregateClaims × AggregateProof}
    {x : Child × Array E × Array E} (h : childOf bytecode table seed ch = .ok x) :
    ch.2.bytecodePoint.length = Nat.log2 table.size ∧
    x.1.statement.claims.xmss = ch.1.leanXmss ∧ x.1.statement.claims.sphincs = ch.1.leanSphincs ∧
    x.1.statement.claims.daDigest = daDigest ch.1.daCommitment ∧
    x.2.2 = Batch.bytecodeSums table ch.2.bytecodePoint ∧
    x.1.statement.deferredClaim = Batch.claimFromSums ch.2.bytecodePoint (Batch.bytecodeSums table ch.2.bytecodePoint) ∧
    ∃ fresh, x.1.freshClaim = Batch.claimFromSums fresh (Batch.bytecodeSums table fresh) ∧
      x.2.1 = Batch.bytecodeSums table fresh := by
  unfold childOf at h
  dsimp only [] at h
  simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at h
  repeat' (first | (exact absurd h (by simp only [reduceCtorEq, not_false_eq_true])) | (split at h))
  simp only [Except.ok.injEq] at h
  subst h
  exact ⟨by assumption, rfl, rfl, rfl, rfl, rfl, _, rfl, rfl⟩

/-- A child `childOf` accepts has a DA root exactly where its claims do. -/
theorem childOf_rooted {bytecode : List K} {table : Array K} {seed : Digest} {ch : AggregateClaims × AggregateProof}
    {x : Child × Array E × Array E} (h : childOf bytecode table seed ch = .ok x) :
    x.1.daRooted = ch.1.daCommitment.isSome := by
  unfold childOf at h
  dsimp only [] at h
  simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at h
  repeat' (first | (exact absurd h (by simp only [reduceCtorEq, not_false_eq_true])) | (split at h))
  simp only [Except.ok.injEq] at h
  subst h
  rfl

end X86Bridge.Wit

end
