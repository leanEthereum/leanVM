/-
  LeanVM.Guest.Pcs.Streams

  What the honest prover reads of a leanPCS opening (`Prover.pcsRead`), as the verifier's run.
-/

module

public import LeanVM.Guest.Pcs.Verify
public import LeanVM.Protocol.Pcs.Ladder
public import Spec.Guest.Prover

/-!
# The honest prover's read of a leanPCS opening

The statement's hints of a raw leanPCS statement (`Prover.pcsStatementHints`) are read off
`Prover.pcsRead`, the size of a claim and what the verifier read of its opening.

* `pcsRead_isSome`: it reads an opening exactly when `LeanPcs.verify` accepts it;
* `pcsRead_eq_some`: what it returns is the size `n` of a claim with these bytes, `16 ≤ n ≤ 32`,
  whose opening the verifier accepts, and what the run of the opening's program read (`openRead`),
  on which `runTyped_of_verifyWith` gives the typed run.
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Guest

/-- **The honest prover reads an opening exactly when the verifier accepts it.** -/
theorem pcsRead_isSome (bytes proof : Bytes) :
    (Prover.pcsRead bytes proof).isSome = LeanPcs.verify bytes proof := by
  rw [Prover.pcsRead, LeanPcs.verify, show Id.run (verifyBytesWith (M := Id) keccakF1600
    bytes proof) = verifyBytesWith (M := Id) keccakF1600 bytes proof from rfl, verifyBytesWith]
  rcases decodeClaim bytes with _ | ⟨n, commitment, claim⟩
  · rfl
  · show (Option.map _ (verifyReadWith (M := Id) keccakF1600 commitment claim proof)).isSome =
      (verifyReadWith (M := Id) keccakF1600 commitment claim proof).isSome
    rw [Option.isSome_map]

/-- **What the honest prover reads of an opening**: the size `n` of a claim with these bytes,
`16 ≤ n ≤ 32`, whose opening the verifier accepts, and what the run of the opening's program read
of the proof. -/
theorem pcsRead_eq_some {bytes proof : Bytes} {n : ℕ} {read : Read}
    (h : Prover.pcsRead bytes proof = some (n, read)) :
    ∃ (commitment : Commitment) (claim : PcsClaim n) (first : Level) (rest : List Level),
      16 ≤ n ∧ n ≤ 32 ∧ claimBytes commitment claim = bytes ∧
      ladder n = some (first :: rest) ∧
      verifyWith (M := Id) keccakF1600 commitment claim proof = true ∧
      openRead keccakF1600 commitment claim proof first rest = some read := by
  rw [Prover.pcsRead] at h
  rcases hd : decodeClaim bytes with _ | ⟨m, commitment, claim⟩
  · rw [hd] at h
    cases h
  · rw [hd] at h
    obtain ⟨hs, hb⟩ := decodeClaim_eq_some hd
    replace h : Option.map (fun r ↦ (m, r))
        (verifyReadWith (M := Id) keccakF1600 commitment claim proof) = some (n, read) := h
    rcases hv : verifyReadWith (M := Id) keccakF1600 commitment claim proof with _ | rd
    · rw [hv] at h
      cases h
    · rw [hv] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      have hl := ladder_eq hs.1 hs.2
      rw [levelsOf_eq_cons hs.1] at hl
      refine ⟨commitment, claim, _, _, hs.1, hs.2, hb, hl, ?_,
        openRead_of_verifyReadWith keccakF1600 hl hv⟩
      rw [verifyWith_id, hv]
      rfl

end LeanPcs

end
