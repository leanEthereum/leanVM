module

public import LeanVM.Guest.EndFinal
import LeanVM.Guest.B1.Sig.SpLayerLinksAll
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Digest.ClaimDigest
import LeanVM.Guest.B1.Digest.ChildDigest
import LeanVM.Guest.B1.LeanPcs.Sound

/-!
# The decoder's obligations

**`decoderObligations_hold`**: `DecoderObligations`. `sp_layer`'s calls are in its relation
(`layer_obligation_proved`: a located call runs its body at some frame, `Program.RelL`, so its words are
in `sp_layer`'s relation, `sp_layer_sem_iff`), the claim lists' statements (`B1.Digest.claim_list_digest_sound`,
`B1.Digest.child_claim_list_digest_sound`), and `verify_lean_pcs_statement`'s on the claims and
opening proofs read off the frames (`B1.LeanPcs.leanPcsSoundW`).
-/

namespace LeanVM.Ram.End

open LeanVM.Semantics LeanVM.Core LeanVM.Guest

/-- **`sp_layer`'s located calls are in its relation** on every valid execution. -/
theorem layer_obligation_proved : ∀ input (t : Execution guestProgram), ValidExecution guestProgram input t →
    B1.Main.LayerAt (Located.RLg t.memory) t.memory.read := by
  intro input t _ args rets h
  obtain ⟨n, hn⟩ := Located.rlg_le_rel t.memory _ _ _ h
  cases n with
  | zero => exact hn.elim
  | succ n =>
    obtain ⟨fn, hf, hs⟩ := hn
    rw [find% «sp_layer», Option.some.injEq] at hf
    subst hf
    exact (B1.Sig.sp_layer_sem_iff args rets).mp hs

/-- **The decoder's obligations.** -/
public theorem decoderObligations_hold : End.DecoderObligations :=
  ⟨layer_obligation_proved, B1.Digest.claim_list_digest_sound,
    B1.Digest.child_claim_list_digest_sound, B1.LeanPcs.leanPcsSoundW⟩

/--
info: 'LeanVM.Ram.End.decoderObligations_hold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms decoderObligations_hold

end LeanVM.Ram.End
