/-
  LeanVM.Guest.B1.Sig.DecoderObl

  The signature checks' decoder obligations, closed: the frame link and the generated positions.
-/

module

public import LeanVM.Guest.B1.Sig.DecoderRan
public import LeanVM.Guest.Fast.DecoderPcsAt
import LeanVM.Guest.Located.KeccakRan
import LeanVM.Guest.B1.Sig.PathsCheck.X0
import LeanVM.Guest.B1.Sig.PathsCheck.X1
import LeanVM.Guest.B1.Sig.PathsCheck.X2
import LeanVM.Guest.B1.Sig.PathsCheck.S0
import LeanVM.Guest.B1.Sig.PathsCheck.S1
import LeanVM.Guest.B1.Sig.PathsCheck.S2
import LeanVM.Guest.B1.Sig.PathsCheck.S3

/-!
# The signature checks' obligations, closed

`locatedRan_proved`: the located calls' `KECCAK`s ran (`Located.located_keccak_ran`,
`Located.replayFrameV_eq`). `xPaths_checked`, `spPaths_checked`: the generated tables of paths pass
the slots' checks (`xPathsOk_of_K`, `spPathsOk_of_K`, their kernel checks in pieces in `PathsCheck/`). With the generated positions' agreement with the
paths (`Fast.xmssPcs_atA`, `Fast.sphincsPcs_atA`), `xmss_obligation_proved` and
`sphincs_obligation_proved` are `End.DecoderObligations.xmss` and `.sphincs`.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core

@[expose] public section

/-- **The located calls' `KECCAK`s ran** (`Located.located_keccak_ran`, `Located.replayFrameV_eq`). -/
theorem locatedRan_proved : LocatedRan := fun _ _ hv _ _ _ hC =>
  ⟨fun _ _ _ _ _ _ htk hpok hat => Located.located_keccak_ran hv hC hpok htk hat, fun v w hw => by
    rw [Located.replayFrameV_eq hv hC v, Located.wordWith, hw]
    rfl⟩

theorem xPaths_checked : xPathsOk Fast.xmssPathsA = true := by
  rw [Fast.xmssPathsA_parts]
  refine xPathsOk_of_K Fast.xmssPathsA_partsOk ?_
  have hc := xChainsK_split xChains0_checked xChains1_checked
  rw [show 36 + 36 = 72 from rfl] at hc
  rw [xPathsOkK, xHead_checked, hc]
  rfl

theorem spPaths_checked : spPathsOk Fast.sphincsPathsA = true := by
  rw [Fast.sphincsPathsA_parts]
  refine spPathsOk_of_K Fast.sphincsPathsA_partsOk ?_
  obtain ⟨hh, hf0⟩ := Bool.and_eq_true_iff.mp spHead_checked
  obtain ⟨hf1, hr⟩ := Bool.and_eq_true_iff.mp spRest_checked
  have hf := spForsK_split hf0 hf1
  rw [Nat.add_sub_cancel' (Nat.div_le_self _ _)] at hf
  have hc := spChainsK_split spChains0_checked spChains1_checked
  rw [show 36 + 36 = 72 from rfl] at hc
  rw [spPathsOkK, hh, hf, hr, hc]
  rfl

/-- **The leanXMSS check's hinted values fit its rows** (`End.DecoderObligations.xmss`). -/
theorem xmss_obligation_proved :
    ∀ input (t : Execution guestProgram), ValidExecution guestProgram input t →
      B1.Main.XFitsV (End.xvalsOf End.decoderPcs t.keccakRows (End.replayFp t.memory))
        (Located.RLg t.memory t.keccakRows) (Check.rdG t.memory t.keccakRows) (Located.replayFrameV t.memory) :=
  xmss_obligation locatedRan_proved (xPcsAll_of xPaths_checked Fast.xmssPcs_atA)

/-- **The leanSPHINCS check's hinted values fit its rows** (`End.DecoderObligations.sphincs`). -/
theorem sphincs_obligation_proved :
    ∀ input (t : Execution guestProgram), ValidExecution guestProgram input t →
      B1.Main.SFitsV (End.svalsOf End.decoderPcs t.keccakRows (End.replayFp t.memory))
        (Located.RLg t.memory t.keccakRows) (Check.rdG t.memory t.keccakRows) (Located.replayFrameV t.memory) :=
  sphincs_obligation locatedRan_proved (spPcsAll_of spPaths_checked Fast.sphincsPcs_atA)

end

end LeanVM.Guest.B1.Sig
