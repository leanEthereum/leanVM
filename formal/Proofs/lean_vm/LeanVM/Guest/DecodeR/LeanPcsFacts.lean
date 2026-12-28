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

The lane table answers the logarithm of each count of `main` the decoder reads off it
(`count_lane`), and on a valid execution the raw claims `decodeSites` reads are at most
`Node.maxRawLeanPcsClaims`.
-/

namespace LeanVM.Guest.DecodeR

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Guest.B1.Main LeanVM.Guest.Check LeanVM.Guest.Located LeanVM.Ram LeanVM.Guest.B1.Digest
open LeanVM.Protocol.Verifier

@[expose] public section

set_option linter.concreteInstances false

variable [Compiled.Cpl.GuestChecks]

variable {input : PublicInput} {t : Execution guestProgram}

omit [Compiled.Cpl.GuestChecks] in
/-- **The lane table answers the logarithm of a count of `main`** that is `g^j`, `j` below the
table's size: never the fallback. -/
theorem count_lane {d : Dict} {N : ℕ} (hd : PowsOK d tagLanes N) (hN : N ≤ 2 ^ 64 - 1)
    (hκ : 2 ^ t.logMemorySize ≤ N) {k j : ℕ} (hk : End.mainValWith t.memory.read (.n k) = gen ^ j)
    (hj : j < N) :
    d.get (tagKey tagLanes (laneCode ((mw cellTabs d t.memory k).limb 0))) = j + 1 := by
  have h : (mw cellTabs d t.memory k).limb 0 = addressOfIndex j := by
    rw [mw_eq d t.memory, rdR_eq hd hN hκ, hk, gen_pow_eq_ofK]
    rfl
  rw [h, get_lanes_addressOfIndex hd hj]

/-- **The raw leanPCS claims `decodeSites` reads are at most `Node.maxRawLeanPcsClaims`**, on
a valid execution, for any fallback logarithm and any dictionary whose two tables are empty. -/
theorem decodeSites_rawLeanPcsCapped (hD : End.DecoderObligations)
    (hv : ValidExecution guestProgram input t) {d : Dict} (hl : Fresh d tagLanes)
    (he : Fresh d tagEntries) {dl₀ : K → Option ℕ} (hdl : DiscreteLogSpec dl₀) :
    (decodeSites d dl₀ guestProgram t.memory t.stepCount).witness.leanPcsClaims.length ≤
      LeanVM.Node.maxRawLeanPcsClaims := by
  rw [decodeSites_eq hl he hdl hv]
  exact End.guest_rawLeanPcsCapped hD hv

end

end LeanVM.Guest.DecodeR
