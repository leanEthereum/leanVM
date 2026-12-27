/-
  LeanVM.Guest.Pcs.Streams

  What the honest prover reads of a leanPCS opening proof (`Prover.pcsRead`), as the verifier's run.
-/

module

public import LeanVM.Guest.Pcs.Verify
public import LeanVM.Protocol.Pcs.Ladder
public import Spec.Guest.Prover

/-!
# The honest prover's read of a leanPCS opening proof

The statement's hints of a raw leanPCS statement (`Prover.pcsStatementHints`) are read off
`Prover.pcsRead`, the size of a claim and what the verifier read of its opening proof.

* `pcsRead_isSome`: it reads an opening proof exactly when `LeanPcs.verify` accepts it;
* `pcsRead_eq_some`: what it returns is the size `n` of a claim with these bytes, `16 ≤ n ≤ 32`,
  whose opening proof the verifier accepts, and what the run of the opening proof's program read
  (`openRead`), on which `runTyped_of_verifyReadWith` gives the typed run;
* `length_point_of_pcsRead`: on a claim's bytes, that size is the claim's.
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Guest

/-- **The honest prover reads an opening proof exactly when the verifier accepts it.** -/
theorem pcsRead_isSome (bytes proof : Bytes) :
    (Prover.pcsRead bytes proof).isSome = LeanPcs.verify bytes proof := by
  rw [Prover.pcsRead, LeanPcs.verify, show Id.run (verifyBytesWith (M := Id) keccakF1600
    bytes proof) = verifyBytesWith (M := Id) keccakF1600 bytes proof from rfl, verifyBytesWith]
  rcases PcsClaim.decode bytes with _ | claim
  · rfl
  · show (Option.bind (verifyReadWith (M := Id) keccakF1600 claim proof) fun read ↦
        some (claim.point.length, read)).isSome =
      (verifyReadWith (M := Id) keccakF1600 claim proof).isSome
    rcases verifyReadWith (M := Id) keccakF1600 claim proof with _ | read <;> rfl

/-- **What the honest prover reads of an opening proof**: the size `n` of a claim with these bytes,
`16 ≤ n ≤ 32`, whose opening proof the verifier accepts, and what the run of the opening proof's
program read of the proof. -/
theorem pcsRead_eq_some {bytes proof : Bytes} {n : ℕ} {read : Read}
    (h : Prover.pcsRead bytes proof = some (n, read)) :
    ∃ (claim : PcsClaim) (first : Level) (rest : List Level),
      claim.point.length = n ∧ 16 ≤ n ∧ n ≤ 32 ∧ claim.encode = bytes ∧
      ladder n = some (first :: rest) ∧
      (verifyReadWith (M := Id) keccakF1600 claim proof).isSome = true ∧
      openRead keccakF1600 n claim proof first rest = some read := by
  rw [Prover.pcsRead] at h
  rcases hd : PcsClaim.decode bytes with _ | claim
  · rw [hd] at h
    cases h
  · rw [hd] at h
    obtain ⟨hs, hb⟩ := PcsClaim.decode_eq_some hd
    replace h : Option.bind (verifyReadWith (M := Id) keccakF1600 claim proof)
        (fun r ↦ some (claim.point.length, r)) = some (n, read) := h
    rcases hv : verifyReadWith (M := Id) keccakF1600 claim proof with _ | rd
    · rw [hv] at h
      cases h
    · rw [hv] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      have hl := ladder_eq hs.1 hs.2
      rw [levelsOf_eq_cons hs.1] at hl
      exact ⟨claim, _, _, rfl, hs.1, hs.2, hb, hl, by rw [hv, Option.isSome_some],
        openRead_of_verifyReadWith keccakF1600 rfl hl hv⟩

/-- The size the honest prover reads of a claim's bytes is the claim's. -/
theorem length_point_of_pcsRead {claim : PcsClaim} {proof : Bytes} {n : ℕ} {read : Read}
    (h : Prover.pcsRead claim.encode proof = some (n, read)) : claim.point.length = n := by
  obtain ⟨claim', -, -, hsz, h16, h32, hb, -⟩ := pcsRead_eq_some h
  obtain rfl : claim' = claim := PcsClaim.encode_inj (by rw [hsz]; exact ⟨h16, h32⟩) hb
  exact hsz

end LeanPcs

end
