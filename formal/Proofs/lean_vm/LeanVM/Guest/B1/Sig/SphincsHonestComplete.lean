/-
  LeanVM.Guest.B1.Sig.SphincsHonestComplete

  `verify_lean_sphincs` is complete at the honest words of a verifying signature.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsHonestRef
public import LeanVM.Guest.B1.Sig.SphincsComplete
import LeanVM.Core.Value.Bits

/-!
# `verify_lean_sphincs`, complete at the honest words

`verify_lean_sphincs_complete_honest`: the commands hold at the honest words (`sphincsRef_honest`),
whose FORS and index windows are exponents below their arm counts, so the check completes
(`verify_lean_sphincs_complete`) wherever the names' runs spell the signature's hints
(`HonestPops`), its layers' calls a hypothesis.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref
open LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Core.Value LeanVM.Protocol.Verifier

@[expose] public section

section Complete

variable {pk : Sphincs.PublicKey} {m : HashSig.Message} {σ : Sphincs.Signature} {rd : Reader} {bb p : E}

/-- **The FORS windows at the honest words** are exponents below the arm count. -/
theorem sph_honest_fw : ∀ i < 2 * spTrees, ∃ k < spArms, sphHonest pk m σ rd bb p (.fw i) = gpow k := by
  intro i hi
  have : spTrees = 17 := rfl
  have : spArms = 32 := rfl
  have h := shFw_le (pk := pk) (m := m) (σ := σ) (i := i) (by omega)
  refine ⟨shFw pk m σ i, by omega, ?_⟩
  exact (count_eq _).trans (gen_pow_eq_ofK _).symm

theorem shWin_lt' {j : ℕ} (hj : j < 5) : shWin pk m σ j < spWinArms j := by
  have h := shWin_le' (pk := pk) (m := m) (σ := σ) hj
  unfold spWinArms
  unfold spWinMax' at h
  split_ifs at h ⊢ <;> omega

/-- **The index windows at the honest words** are exponents below the arm counts. -/
theorem sph_honest_win : ∀ j < 5, ∃ k < spWinArms j, sphHonest pk m σ rd bb p (.win j) = gpow k :=
  fun j hj => ⟨shWin pk m σ j, shWin_lt' hj, (count_eq _).trans (gen_pow_eq_ofK _).symm⟩

/-- **`verify_lean_sphincs` is complete at the honest words** of a verifying signature: where `C`
reads `sp_layer` as `spLayerR`, with the pointer's and the table's words the claim's and the window
table's, the statements hold of `sphPatch σ' ρ`, popping the signature's hints. -/
theorem verify_lean_sphincs_complete_honest {C : CallRel} {σ' : Val}
    (hC : ∀ args rets, C fn_idx% «sp_layer» args rets ↔ spLayerR rd args rets)
    (hm : ∀ i < 256, (rd (addressOfIndex i)).isSome)
    (hbbL : ∀ v < 256, LoadHolds rd bb v (word v 0))
    (hc : ClaimCellsAt rd p (Prover.cellsOfBytes (Node.LeanSphincsClaim.bytes (pk, m))))
    (hv : Sphincs.OverPermutation.verifyWithKeccak pk m σ = true)
    (hcall : ∀ l < 3, (spLayerCall l).Sat rd (sphHonest pk m σ rd bb p))
    (hsg : p = σ' sphSigner) (hbb : bb = σ' sphBb)
    (hp : HonestPops (sphHonest pk m σ rd bb p) pk m σ) :
    Completes C rd sphLo sphHi sphSeg σ' fun σ'' =>
      σ'' = sphPatch σ' (sphHonest pk m σ rd bb p) ∧ ∀ σ''', AgreeBelow sphHi σ'' σ''' →
        SplicePops rd σ''' sphSeg [spLayerPops pk m σ 0, spLayerPops pk m σ 1, spLayerPops pk m σ 2]
          (sphSegPops pk m σ) :=
  verify_lean_sphincs_complete hC (sphincsRef_honest hm hbbL hc hv hcall) hsg hbb sph_honest_fw sph_honest_win hp

end Complete

end
end LeanVM.Guest.B1.Sig
