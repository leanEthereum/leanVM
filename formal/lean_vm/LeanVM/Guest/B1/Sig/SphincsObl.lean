/-
  LeanVM.Guest.B1.Sig.SphincsObl

  The leanSPHINCS check's two decoder obligations beyond its rows: `sp_layer`'s located calls are
  in its relation, and the check's statement.
-/

module

public import LeanVM.Guest.EndFinal
import LeanVM.Guest.B1.Sig.SphincsEnd
import LeanVM.Guest.B1.Sig.SpLayerLinksAll
import LeanVM.Guest.B1.Common.Find

/-!
# The leanSPHINCS check's obligations

`layer_obligation_proved`: a located call of `sp_layer` runs its body at some frame
(`Program.RelL`), so its words are in `sp_layer`'s relation (`sp_layer_sem_iff`): the field
`End.DecoderObligations.layer`. `sphincsSound_proved`: `verify_lean_sphincs_sound` at `main_loop3`'s
names, the field `End.DecoderObligations.sphincsSound`.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core

@[expose] public section

/-- **`sp_layer`'s located calls are in its relation** on every valid execution. -/
theorem layer_obligation_proved : ∀ input (t : Execution guestProgram), ValidExecution guestProgram input t →
    B1.Main.LayerAt (Located.RLg t.memory t.keccakRows) (Check.rdG t.memory t.keccakRows) := by
  intro input t _ args rets h
  obtain ⟨n, hn⟩ := Located.rlg_le_rel t.memory t.keccakRows _ _ _ h
  cases n with
  | zero => exact hn.elim
  | succ n =>
    obtain ⟨fn, hf, hs⟩ := hn
    rw [coreProgram_find?_at (j := idx% «sp_layer») rfl, Option.some.injEq] at hf
    subst hf
    exact (sp_layer_sem_iff args rets).mp hs

/-- **The leanSPHINCS check's statement**, at `main_loop3`'s names. -/
theorem sphincsSound_proved : B1.Main.SphincsSoundV := verify_lean_sphincs_sound

end
end LeanVM.Guest.B1.Sig
