module

public import X86.Pilot.GrindNDefs

/-!
# `ProverState::grind_sample`'s nonce

`grind_sample(bits, usable)` (`crates/fiat_shamir_prover/src/transcript.rs`), as `prove_layer` calls it
(`usable(c) = c.limb1 != 0`): the least nonce that passes the proof of work and whose challenge (the nonce's
permutation's first two lanes) has a nonzero second limb. `nonceS` is it as a least-witness choice below `u64::MAX`, as
`LeanVmCore.Prover.nonce` is `grind`'s; `none` where there is none. The state after is `PS.grind`'s at that nonce.
-/

namespace X86.Model.KeccakGkr.GrindSample

open X86.Model X86.Pilot.ProverTr

@[expose] public section

/-- Nonce `n`'s challenge has a nonzero second limb (`prove_layer`'s `usable`). -/
def Usable (t : T) (n : Nat) : Prop := (X86.Model.Keccak.lane (X86.Pilot.GrindN.permN t n) 1).toBitVec ≠ 0

/-- `n` is `grind_sample`'s nonce: the least below `2 ^ 64` that passes with a usable challenge. -/
def IsNonceS (t : T) (bits n : Nat) : Prop :=
  n < 2 ^ 64 ∧ X86.Pilot.GrindN.passes t bits n ∧ Usable t n ∧
    ∀ j, j < n → X86.Pilot.GrindN.passes t bits j → ¬Usable t j

open Classical in
/-- **`grind_sample`'s nonce**, if it is below `u64::MAX`. -/
noncomputable def nonceS (t : T) (bits : Nat) : Option Nat :=
  if h : ∃ n, IsNonceS t bits n ∧ n + 1 < 2 ^ 64 then some (Classical.choose h) else none

/-- `grind_sample`'s nonce is unique. -/
theorem isNonceS_unique {t : T} {bits n n' : Nat} (h : IsNonceS t bits n) (h' : IsNonceS t bits n') : n = n' := by
  rcases Nat.lt_trichotomy n n' with hlt | heq | hgt
  · exact absurd h.2.2.1 (h'.2.2.2 n hlt h.2.1)
  · exact heq
  · exact absurd h'.2.2.1 (h.2.2.2 n' hgt h'.2.1)

theorem nonceS_spec {t : T} {bits n : Nat} (h : nonceS t bits = some n) : IsNonceS t bits n ∧ n + 1 < 2 ^ 64 := by
  unfold nonceS at h
  split at h
  · rename_i hx
    cases h
    exact Classical.choose_spec hx
  · cases h

theorem nonceS_none {t : T} {bits : Nat} (h : nonceS t bits = none) :
    ¬∃ n, IsNonceS t bits n ∧ n + 1 < 2 ^ 64 := by
  unfold nonceS at h
  split at h
  · cases h
  · assumption

end

end X86.Model.KeccakGkr.GrindSample
