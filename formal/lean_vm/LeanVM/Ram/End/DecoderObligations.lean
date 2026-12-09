module

public import LeanVM.Guest.EndFinal
import LeanVM.Guest.B1.Sig.DecoderObl
import LeanVM.Guest.B1.Digest.ClaimDigest
import LeanVM.Guest.B1.Digest.ChildDigest
import LeanVM.Guest.B1.Sig.SphincsObl

/-!
# The decoder's obligations at the deployed positions

**`decoderObligations_hold`**: `DecoderObligations decoderPcs`. The leanXMSS and leanSPHINCS rows fit
(`B1.Sig.xmss_obligation_proved`, `B1.Sig.sphincs_obligation_proved`), `sp_layer`'s calls are in its relation
(`B1.Sig.layer_obligation_proved`), the leanSPHINCS check's statement (`B1.Sig.sphincsSound_proved`), the claim
lists' statements (`B1.Digest.claim_list_digest_sound`, `B1.Digest.child_claim_list_digest_sound`).
-/

namespace LeanVM.Ram.End

open LeanVM.Semantics LeanVM.Guest

/-- **The decoder's obligations at the deployed positions.** -/
public theorem decoderObligations_hold : End.DecoderObligations End.decoderPcs :=
  ⟨B1.Sig.xmss_obligation_proved, B1.Sig.sphincs_obligation_proved, B1.Sig.layer_obligation_proved,
    B1.Sig.sphincsSound_proved, B1.Digest.claim_list_digest_sound,
    B1.Digest.child_claim_list_digest_sound⟩

/--
info: 'LeanVM.Ram.End.decoderObligations_hold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms decoderObligations_hold

end LeanVM.Ram.End
