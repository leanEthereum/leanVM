module

public import LeanVM.FvEntry.Node

/-!
# `aggregate`'s success

`aggregate_ok`: what `formal/`'s `aggregate` returning a node says of the node's statement, witness and claims.
-/

@[expose] public section

namespace X86Bridge.Wit

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.FvEntry LeanVM.Node
open LeanVM.Protocol.Verifier

theorem bindE_iff {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

theorem unless_iff {ε β : Type} {c : Prop} [Decidable c] {e : ε} {f : PUnit → Except ε β} {b : β} :
    ((if c then pure PUnit.unit else throw e : Except ε PUnit) >>= f) = .ok b ↔ c ∧ f PUnit.unit = .ok b := by
  by_cases hc : c <;> simp [hc, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Except.pure, pure]

theorem when_iff {ε β : Type} {c : Prop} [Decidable c] {e : ε} {f : PUnit → Except ε β} {b : β} :
    ((if c then throw e else pure PUnit.unit : Except ε PUnit) >>= f) = .ok b ↔ ¬c ∧ f PUnit.unit = .ok b := by
  by_cases hc : c <;> simp [hc, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Except.pure, pure]

/-- The raw signers' claims as `aggregate` takes them. -/
abbrev rawOf {α β γ : Type} (l : List (α × β × γ)) : List (α × β) := l.map fun x => (x.1, x.2.1)

/-- **What `aggregate` returning a node says**: the checks it passed, and the node's parts. -/
structure AggFacts (bytecode : List K) (table : Array K) (seed : Digest) (input : Input) (node : Node) : Prop where
  rate : minLogInvRate ≤ input.logInvRate ∧ input.logInvRate ≤ maxLogInvRate
  nch : input.children.length ≤ Guest.Batch.maxRecursions
  sorted : (input.children.all fun x => strictlySorted xmssKey x.1.leanXmss &&
    strictlySorted sphincsKey x.1.leanSphincs) = true
  publishes : ¬((declaredClaims xmssKey (rawOf input.xmss) (input.children.map (·.1.leanXmss))).isEmpty &&
      (declaredClaims sphincsKey (rawOf input.sphincs) (input.children.map (·.1.leanSphincs))).isEmpty &&
      ((input.children.find? fun x => x.1.daCommitment.isSome).bind fun a => a.1.daCommitment).isNone) = true
  builds : ((pick input.xmss (sortedFirsts xmssKey (rawOf input.xmss))).all xmssHintsBuild &&
    (pick input.sphincs (sortedFirsts sphincsKey (rawOf input.sphincs))).all sphincsHintsBuild) = true
  statementX : node.statement.claims.xmss =
    declaredClaims xmssKey (rawOf input.xmss) (input.children.map (·.1.leanXmss))
  statementS : node.statement.claims.sphincs =
    declaredClaims sphincsKey (rawOf input.sphincs) (input.children.map (·.1.leanSphincs))
  statementDa : node.statement.claims.daDigest =
    daDigest ((input.children.find? fun x => x.1.daCommitment.isSome).bind fun a => a.1.daCommitment)
  claimsX : node.claims.leanXmss = node.statement.claims.xmss
  claimsS : node.claims.leanSphincs = node.statement.claims.sphincs
  claimsDa : node.claims.daCommitment =
    (input.children.find? fun x => x.1.daCommitment.isSome).bind fun a => a.1.daCommitment
  sigX : node.witness.xmssSignatures =
    (pick input.xmss (sortedFirsts xmssKey (rawOf input.xmss))).map fun x => ((x.1, x.2.1), x.2.2)
  sigS : node.witness.sphincsSignatures =
    (pick input.sphincs (sortedFirsts sphincsKey (rawOf input.sphincs))).map fun x => ((x.1, x.2.1), x.2.2)
  noMatrix : node.witness.daMatrix = none
  children : ∃ chs, firstError (input.children.map (childOf bytecode table seed)) = .ok chs ∧
    node.witness.children = chs.map (·.1) ∧
    (chs = [] → node.statement.deferredClaim = Batch.leafClaim table (Nat.log2 table.size)) ∧
    (chs ≠ [] → Batch.aggregateDeferredClaims table
      (chs.map fun x => ⟨statementDigest seed x.1.statement, x.1.freshClaim, x.1.statement.deferredClaim⟩)
      (chs.flatMap fun x => [x.2.1, x.2.2]) = some (node.witness.batchingHints, node.statement.deferredClaim))

theorem aggregate_ok {bytecode : List K} {table : Array K} {seed : Digest} {input : Input} {node : Node}
    (h : aggregate bytecode table seed input = .ok node) : AggFacts bytecode table seed input node := by
  unfold aggregate at h
  dsimp only [] at h
  simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at h
  split at h
  swap
  · exact absurd h (by simp only [reduceCtorEq, not_false_eq_true])
  rename_i hr
  split at h
  · exact absurd h (by simp only [reduceCtorEq, not_false_eq_true])
  rename_i hmr
  split at h
  swap
  · exact absurd h (by simp only [reduceCtorEq, not_false_eq_true])
  rename_i hs
  split at h
  · exact absurd h (by simp only [reduceCtorEq, not_false_eq_true])
  rename_i hp
  split at h
  · exact absurd h (by simp only [reduceCtorEq, not_false_eq_true])
  rename_i v hv
  split at h
  swap
  · exact absurd h (by simp only [reduceCtorEq, not_false_eq_true])
  rename_i hb
  split at h
  · rename_i he
    simp only [Except.ok.injEq] at h
    subst h
    exact ⟨hr, by omega, hs, hp, hb, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      v, hv, rfl, fun _ => rfl, fun h0 => absurd (List.isEmpty_iff.mp he) h0⟩
  · rename_i he
    split at h
    · rename_i hints reduced he2
      simp only [Except.ok.injEq] at h
      subst h
      exact ⟨hr, by omega, hs, hp, hb, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        v, hv, rfl, fun h0 => absurd (List.isEmpty_iff.mpr h0) he, fun _ => he2⟩
    · exact absurd h (by simp only [reduceCtorEq, not_false_eq_true])

end X86Bridge.Wit

end
