module

public import LeanSphincs.Proof.Rpm.Bridge
public import LeanSphincs.Proof.Rpm.Cost

@[expose] public section

/-! From the random-oracle model to the random-permutation model. `stronglyUnforgeable_of_ownBits`: `bits`
bits at the adversary's own count in the library's game, with the constant `slack`, give
`(q + slack + 1) · 2^-bits` at the adversary's own count `q` of calls of `π` and `π⁻¹`.
The adversary makes at most `N = signatureLimit` signing requests on every path: the game without counts
(`plainForgeryGame`) is then the game of `scheme` over `π`, whose winning condition has the limit
(`plainForgeryGame_rpmScheme`). -/

open OracleComp OracleSpec ENNReal leanSphincs.Model leanSphincs.Transfer

namespace leanSphincs.Rpm

variable [Params]

open _root_.leanSphincs.Rpm.Cost in
/-- The random-oracle bound at the adversary's own count, in the random-permutation model:
`StronglyUnforgeableOnPaths` with the constant `slack + 1`, when the honest parties make at most `2^70`
permutation calls with `N` signatures. -/
theorem stronglyUnforgeable_of_ownBits {bits slack : ℕ}
    (h : Game.HasSecurityBits bits slack)
    (hlow : 70 ≤ bits) (hhigh : 3 * bits + 2 ≤ 509)
    (hhonest : keygenCost + signatureLimit * signCost + verifierCost ≤ 2 ^ 70) :
    StronglyUnforgeableOnPaths rpmScheme signatureLimit (slack + 1) bits := by
  have hW : StronglyUnforgeableWithWin schemeOverPermutation signatureLimit (slack + 1) bits :=
    stronglyUnforgeable_of_romBoundOwn keccakReading shakeXofReading scheme (k := bits) le_rfl
      (by omega) (romBoundOwn_of_bits h signatureLimit)
      (fun seed ↦ rpmScheme_generateKeys seed ▸ rpm_keygen_cost seed)
      (fun sk r ↦ rpmScheme_sign sk r ▸ rpm_sign_cost sk r)
      (fun pk f ↦ rpmScheme_verify pk f.message f.signature ▸
        rpm_verify_cost pk f.message f.signature)
      (hhonest.trans (Nat.pow_le_pow_right (by norm_num) hlow)) hhonest
  intro q main hq hn
  rw [plainForgeryGame_rpmScheme main hn]
  exact hW q _ (fun pk ↦ isWeightBound_map _ (hq pk)) (fun pk ↦ isWeightBound_map _ (hn pk))

theorem stronglyUnforgeable_mono_slack {Seed PK SK M Sig : Type} [DecidableEq M] [DecidableEq Sig]
    {S : SignatureScheme Seed PK SK M Sig} {maxSignings slack slack' bits : ℕ}
    (h : StronglyUnforgeableOnPaths S maxSignings slack bits) (hle : slack ≤ slack') :
    StronglyUnforgeableOnPaths S maxSignings slack' bits := by
  intro q main hq hn
  refine (h q main hq hn).trans ?_
  gcongr

end leanSphincs.Rpm
