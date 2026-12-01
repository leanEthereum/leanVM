module

public import Statement.LeanSphincs
public import Common.EthLibSufCma
public import EthLib.Cryptography.Proofs.Sphincs.Unforgeability.Permutation

/-!
# leanSPHINCS in the random-permutation model

EthLib's theorem carried to the statement's game: `LeanVM.leanSphincs_rpm_security`.
-/

@[expose] public section

open EthLib.Cryptography.Sphincs in
open EthLib.Cryptography.Sphincs.Unforgeability.Bridge in
/-- **leanSPHINCS is strongly unforgeable in the random-permutation model**: EthLib's theorem
(`stronglyUnforgeable_randomPermutationModel_two_pow_nineteen`), whose scheme runs the statement's
algorithms. -/
theorem LeanVM.leanSphincs_rpm_security :
    LeanSphincs.RandomPermutationModel.LeanSphincsStronglyUnforgeable :=
  Common.EthLibGame.stronglyUnforgeable_of_ethLib (scheme := schemeRpm) (requestOf := id)
    (forgeryOf := fun f => ⟨f.message, f.signature⟩)
    ⟨rfl, fun _ => ⟨_, fun _ => rfl, fun _ => rfl⟩, fun _ _ => rfl, fun _ _ => by
      simp only [Common.EthLibGame.relabelLog, id_eq, List.map_id']; rfl⟩
    stronglyUnforgeable_randomPermutationModel_two_pow_nineteen le_rfl

/-- info: 'LeanVM.leanSphincs_rpm_security' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.leanSphincs_rpm_security

end
