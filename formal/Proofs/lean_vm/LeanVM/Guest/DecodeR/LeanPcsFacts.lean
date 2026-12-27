module

public import LeanVM.Guest.DecodeR.CoverFacts
public import LeanVM.Guest.DecodeR.Counts
public import LeanVM.Guest.DecodeR.DecodeSites
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main
import LeanVM.Guest.B1.Main.Decode
import LeanVM.Core.Value.Bits

/-!
# The raw leanPCS claims the readers read, on a valid execution

On a valid execution of the guest:

* `rawLeanPcsCount_lane`: the raw statements' count the decoder reads is `g^0` or `g^1`
  (`MainFacts.rawpOne`), so the lane table answers its logarithm;
* `decodeSites_rawLeanPcsCapped`: the raw claims `decodeSites` reads are at most
  `LeanPcs.maxClaimsPerStatement` (`End.guest_rawLeanPcsCapped`).
-/

namespace LeanVM.Guest.DecodeR

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Guest.B1.Main LeanVM.Guest.Check LeanVM.Guest.Located LeanVM.Ram LeanVM.Guest.B1.Digest
open LeanVM.Protocol.Verifier

@[expose] public section

set_option linter.concreteInstances false

variable [Compiled.Cpl.GuestChecks]

variable {input : PublicInput} {t : Execution guestProgram}

/-- **The lane table answers the logarithm of the raw leanPCS statements' count**, `0` or `1`,
never the fallback, where it holds two powers at least. -/
theorem rawLeanPcsCount_lane (hD : End.DecoderObligations)
    (hv : ValidExecution guestProgram input t) {d : Dict} {N : ℕ} (hd : PowsOK d tagLanes N)
    (hN : N ≤ 2 ^ 64 - 1) (hκ : 2 ^ t.logMemorySize ≤ N) (h1 : 1 < N) :
    ∃ A ≤ 1, d.get (tagKey tagLanes (laneCode
      ((mw cellTabs d t.memory (val% «main» "meta[8]")).limb 0))) = A + 1 := by
  have MF := mainFacts_valid hD hv
  have h : (mw cellTabs d t.memory (val% «main» "meta[8]")).limb 0 =
      addressOfIndex (lg (End.mainValWith t.memory.read) 8) := by
    rw [mw_eq d t.memory, rdR_eq hd hN hκ, (MF.counts 8 (by simp)).1, gen_pow_eq_ofK]
    rfl
  exact ⟨_, MF.rawpOne, by rw [h, get_lanes_addressOfIndex hd (by have := MF.rawpOne; omega)]⟩

/-- **The raw leanPCS claims `decodeSites` reads are at most `LeanPcs.maxClaimsPerStatement`**, on
a valid execution, for any fallback logarithm and any dictionary whose two tables are empty. -/
theorem decodeSites_rawLeanPcsCapped (hD : End.DecoderObligations)
    (hv : ValidExecution guestProgram input t) {d : Dict} (hl : Fresh d tagLanes)
    (he : Fresh d tagEntries) {dl₀ : K → Option ℕ} (hdl : DiscreteLogSpec dl₀) :
    (decodeSites d dl₀ guestProgram t.memory t.stepCount).witness.leanPcsClaims.length ≤
      LeanPcs.maxClaimsPerStatement := by
  rw [decodeSites_eq hl he hdl hv]
  exact End.guest_rawLeanPcsCapped hD hv

end

end LeanVM.Guest.DecodeR
