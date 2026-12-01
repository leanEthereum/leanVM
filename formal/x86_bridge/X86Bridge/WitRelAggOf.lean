module

public import X86Bridge.WitRelT

/-!
# `aggregate` from its checks

The converse of `aggregate_ok`: the checks `aggregate` makes, the children it accepts, the signers whose hints build and
a batching that returns, make it return a node.
-/

@[expose] public section

namespace X86Bridge.Wit

open X86 LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.FvEntry LeanVM.Node
open LeanVM.Protocol.Verifier

theorem aggregate_of {bytecode : List K} {table : Array K} {seed : Digest} {input : Input}
    (hr : minLogInvRate ≤ input.logInvRate ∧ input.logInvRate ≤ maxLogInvRate)
    (hn : input.children.length ≤ Guest.Batch.maxRecursions)
    (hs : (input.children.all fun x => strictlySorted xmssKey x.1.leanXmss &&
      strictlySorted sphincsKey x.1.leanSphincs) = true)
    (hp : ¬((declaredClaims xmssKey (rawOf input.xmss) (input.children.map (·.1.leanXmss))).isEmpty &&
      (declaredClaims sphincsKey (rawOf input.sphincs) (input.children.map (·.1.leanSphincs))).isEmpty &&
      ((input.children.find? fun x => x.1.daCommitment.isSome).bind fun a => a.1.daCommitment).isNone) = true)
    {chs : List (Child × Array E × Array E)}
    (hc : firstError (input.children.map (childOf bytecode table seed)) = .ok chs)
    (hb : ((pick input.xmss (sortedFirsts xmssKey (rawOf input.xmss))).all xmssHintsBuild &&
      (pick input.sphincs (sortedFirsts sphincsKey (rawOf input.sphincs))).all sphincsHintsBuild) = true)
    (hbat : chs ≠ [] → ∃ hints reduced, Batch.aggregateDeferredClaims table
      (chs.map fun x => ⟨statementDigest seed x.1.statement, x.1.freshClaim, x.1.statement.deferredClaim⟩)
      (chs.flatMap fun x => [x.2.1, x.2.2]) = some (hints, reduced)) :
    ∃ node, aggregate bytecode table seed input = .ok node := by
  unfold aggregate
  dsimp only []
  simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure]
  simp only [rawOf] at hp hb
  have hn' : ¬ Guest.Batch.maxRecursions < input.children.length := Nat.not_lt.mpr hn
  have hr' : minLogInvRate ≤ input.logInvRate ∧ input.logInvRate ≤ maxLogInvRate := hr
  simp only [hr', and_self, ↓reduceIte, hn', hs, hp, hc, hb, Bool.false_eq_true]
  by_cases he : chs.isEmpty = true
  · simp only [he, ↓reduceIte]
    exact ⟨_, rfl⟩
  · have hne : chs ≠ [] := fun h => he (by simp [h])
    obtain ⟨hints, reduced, hag⟩ := hbat hne
    simp only [he, Bool.false_eq_true, ↓reduceIte]
    split
    · exact ⟨_, rfl⟩
    · rename_i heq
      exact absurd (hag.symm.trans heq) (by simp)

end X86Bridge.Wit

end
