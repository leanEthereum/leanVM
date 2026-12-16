module

public import LeanVM.Pcs.Sound.Ghost
public import LeanVM.Pcs.Sound.Rpm.WithHash

/-!
# An accepted opening is an accepting run of the ghost

The verifier of an opening with a hash of its own (`verifyWithHash`,
`LeanVM.Pcs.Sound.Rpm.WithHash`), on answers in `Option`. If it accepts at a valid shape
(`xrunC_of_verifyWithHash`), the answers hold both out-of-domain points of the commitment's root
and the seed, and the ghost program of the verifier's run (`verifyWhirI`, `LeanVM.Pcs.Sound.Ghost`)
accepts in the engine's reading with its extracted history (`xrunC`, with leanPCS's completion
`pcsCmp`), from the seed, the commitment's root and the statement's root history, the whole proof
read. It is the acceptance the random-oracle engine asks of a verifier
(`LeanVM.Protocol.Compile.Rom.AcceptsGen`), up to the seeding.
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

/-- Both out-of-domain points of a root have `n` coordinates. -/
theorem oodPointsWithHash_length {H : Bytes → Option Digest256} {shape : Shape}
    {root : Digest256} {o : List E × List E}
    (h : oodPointsWithHash (m := Option) H shape root = some o) :
    o.1.length = shape.n ∧ o.2.length = shape.n := by
  unfold oodPointsWithHash at h
  obtain ⟨first, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨second, h2, h⟩ := Option.bind_eq_some_iff.mp h
  obtain rfl : (first, second) = o := Option.some.inj h
  rw [List.mapM_eq_some_iff_forall₂] at h1 h2
  exact ⟨by rw [← h1.length_eq, List.length_range], by rw [← h2.length_eq, List.length_range]⟩

/-- **An accepted opening at a valid shape is an accepting run of the ghost**, on answers in
`Option`. The shape has levels `first :: rest`, the answers hold both out-of-domain points `o` of
the commitment's root and the seed, and from the seed, the root as commitment `0` and the
statement's root history of any word `W₀`, the ghost of `verifyWhir` on the three claims returns
`true` in the engine's reading with leanPCS's completion, and reads the whole proof. -/
theorem xrunC_of_verifyWithHash {H : Bytes → Option Digest256}
    {F : KeccakState → Option KeccakState} {shape : Shape} (hv : shape.Valid)
    {commitment : Commitment} {claim : PcsClaim shape.n} {proof : Proof}
    (h : verifyWithHash (m := Option) H F shape commitment claim proof = some true) :
    ∃ (first : Level) (rest : List Level) (o : List E × List E) (seed : KeccakState),
      ladder shape.n shape.logInvRate = some (first :: rest) ∧
      oodPointsWithHash (m := Option) H shape commitment.root = some o ∧
      claimSeedWithHash (m := Option) H F shape commitment claim = some seed ∧
      ∀ W₀ : Word, ∃ s' hist, Rom.xrunC (pcsCmp shape (first :: rest)) H F
          ((verifyWhirI (first :: rest) (inputClaims commitment claim o)).bind fun _ ↦
            VerifierProgram.ret true)
          ⟨⟨seed, [], none⟩, proof,
            [(commitment.root, first.logDomain, shape.lanes, shape.lanes)], {}⟩
          (rootHistory shape first W₀ claim.point.toList o.1 o.2 claim.value
            commitment.oodValues.1 commitment.oodValues.2) = some (true, s', hist) ∧
        s'.proof = [] := by
  unfold verifyWithHash at h
  split at h
  · rename_i levels first rest hl
    obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨seed, hseed, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨res, hres, h⟩ := Option.bind_eq_some_iff.mp h
    rcases res with _ | ⟨r, s⟩
    · cases h
    · refine ⟨first, rest, o, seed, hl, ho, hseed, fun W₀ ↦ ?_⟩
      obtain ⟨ho₁, ho₂⟩ := oodPointsWithHash_length ho
      obtain ⟨s', hist, hx, hobs⟩ := xrunC_of_pcsRunWithHash_valid hv hl W₀
        (Vector.length_toList ..) ho₁ ho₂ hres
      refine ⟨s', hist, hx, ?_⟩
      rw [show s'.proof = s.proof from congrArg (·.2.1) hobs]
      exact List.isEmpty_iff.mp (Option.some.inj h)
  · cases h

end LeanPcs

end
