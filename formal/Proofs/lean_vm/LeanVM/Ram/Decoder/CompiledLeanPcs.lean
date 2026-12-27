module

public import LeanVM.Ram.Decoder.LeanPcsWalk
public import LeanVM.Ram.Decoder.CompiledSigs
public import LeanVM.Guest.DecodeR.LeanPcs
import LeanVM.Ram.Compiler
import LeanVM.Ram.Decoder.CompiledLog
import LeanVM.Ram.Decoder.CompiledReplay
import LeanVM.Ram.Decoder.CompiledFlat

/-!
# The fast decoder compiled: a raw leanPCS statement's claims and opening proofs

`Guest/DecodeR/LeanPcs.lean`: a frame's words at a site (`siteWords`), a hashed window's data
(`shakeDataR`), a walked path (`pathWitnessR`, `walkedAtP`), a level's walked paths and its phase
of openings (`leanPcsWalkR`, `leanPcsPhaseR`, `leanPcsLevelR`), a claim with its opening proof (`leanPcsOpeningProofR`)
and a statement's (`leanPcsWitR`). The opening proof is written by the walk of
`Ram/Decoder/LeanPcsWalk.lean` (`proofOfRead_eq`).
-/

namespace LeanVM.Ram.Decoder

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR LeanVM.Guest.Located

@[expose] public section

/-- `proofOfRead` is the walk the program runs. -/
theorem proofOfRead_eq (n : ℕ) (root : LeanPcs.Digest320) (xs : List E)
    (os : List (List LeanPcs.Opening)) :
    LeanPcs.proofOfRead n root xs os = LeanPcs.proofOfReadK n root xs os :=
  (LeanPcs.proofOfReadK_eq n root xs os).symm

ram_rewrite proofOfRead_eq

ram_enc LeanPcs.Tie
ram_enc LeanPcs.Walked

-- The recursions compiled on demand here, by the parameter they decrease.
ram_measure LeanVM.Guest.DecodeR.walkFramesR := fun _ _ _ _ _ n _ ↦ n
ram_measure LeanVM.Guest.DecodeR.walkedsP := fun _ _ _ _ _ _ _ _ _ _ _ _ _ n _ _ ↦ n
ram_measure LeanVM.Guest.DecodeR.capDownR := fun _ _ _ _ _ _ m _ _ _ ↦ m
ram_measure LeanVM.Guest.DecodeR.withCapR := fun _ _ _ _ _ _ ws ↦ ws.length
ram_measure LeanVM.Guest.DecodeR.fullFromP := fun _ _ ps _ ↦ ps.length
ram_measure LeanVM.Guest.DecodeR.queryMarksR := fun _ _ _ _ _ n _ ↦ n
ram_measure LeanVM.Guest.DecodeR.leanPcsLevelsR := fun _ _ _ _ _ _ _ m _ ↦ m
ram_measure LeanVM.Guest.DecodeR.leanPcsOpeningProofsR := fun _ _ _ _ _ _ m _ ↦ m

ram_compile siteWordsC := @siteWords

ram_compile shakeDataRC := @shakeDataR

ram_compile walkFramesRC := @walkFramesR

ram_compile partFrameRC := @partFrameR

ram_compile pathWitnessRC := @pathWitnessR

ram_compile leafRowRC := @leafRowR

ram_compile walkedAtPC := @walkedAtP

ram_compile walkedsPC := @walkedsP

ram_compile capPathRC := @capPathR

ram_compile withCapRC := @withCapR

ram_compile fullStepPC := fullStepP

ram_compile fullFromPC := fullFromP

ram_compile queryMarksRC := @queryMarksR

ram_compile leanPcsWalkRC := @leanPcsWalkR

ram_compile leanPcsPhaseRC := @leanPcsPhaseR

ram_compile leanPcsLevelRC := @leanPcsLevelR

ram_compile leanPcsLevelsRC := @leanPcsLevelsR

ram_compile claimBytesLC := claimBytesL

ram_compile leanPcsOpeningProofRC := @leanPcsOpeningProofR

ram_compile leanPcsOpeningProofsRC := @leanPcsOpeningProofsR

ram_compile leanPcsWitRC := @leanPcsWitR

end

end LeanVM.Ram.Decoder
