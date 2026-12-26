module

public import LeanVM.Guest.DecodeR.CoverFacts
public import LeanVM.Guest.DecodeR.Counts
public import LeanVM.Guest.DecodeR.DecodeSites
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main
import LeanVM.Guest.B1.Main.Decode
import LeanVM.Core.Value.Bits

/-!
# The raw leanPCS statements the readers read, on a valid execution

On a valid execution of the guest:

* `pcsOpened_words_pow`, `pcsOpened_words_lane`: each cell of `main`'s chain `pcs_opened` that the
  decoder reads, up to the raw statements' count, holds `g^A` with `A ≤ PCS_MAX_OPENINGS`
  (`End.guest_rawPcsCapped`), so the lane table answers its logarithm;
* `decodeSites_rawPcsCapped`: the raw statements `decodeSites` reads hold at most
  `PCS_MAX_OPENINGS` claims together (`End.guest_rawPcsCapped`).
-/

namespace LeanVM.Guest.DecodeR

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Guest.B1.Main LeanVM.Guest.Check LeanVM.Guest.Located LeanVM.Ram LeanVM.Guest.B1.Digest
open LeanVM.Protocol.Verifier

@[expose] public section

set_option linter.concreteInstances false

variable [Compiled.Cpl.GuestChecks]

variable {input : PublicInput} {t : Execution guestProgram}

/-- **Each chain cell the decoder reads holds `g^A`, `A ≤ PCS_MAX_OPENINGS`**: the cells of
`main`'s `pcs_opened` up to the raw statements' count, read off a dictionary holding the lane
table. -/
theorem pcsOpened_words_pow (hD : End.DecoderObligations)
    (hv : ValidExecution guestProgram input t) {d : Dict} {N : ℕ} (hd : PowsOK d tagLanes N)
    (hN : N ≤ 2 ^ 64 - 1) (hκ : 2 ^ t.logMemorySize ≤ N) {dl₀ : K → Option ℕ}
    (hdl : DiscreteLogSpec dl₀) {j : ℕ}
    (hj : j ≤ gLogR d dl₀ (mw cellTabs d t.memory (val% «main» "meta[8]"))) :
    ∃ A ≤ pcsMaxOpenings,
      (wordR d t.memory ((mw cellTabs d t.memory (val% «main» "pcs_opened")).limb 0 *
        addressOfIndex j)).limb 0 = addressOfIndex A := by
  rw [gLogR_mw hd hN hκ hdl t.memory] at hj
  have hw : wordR d t.memory ((mw cellTabs d t.memory (val% «main» "pcs_opened")).limb 0 *
        addressOfIndex j) =
      memAt t.memory.read (End.mainValWith t.memory.read (.n (val% «main» "pcs_opened"))) j := by
    rw [mw_eq d t.memory, wordR, rdR_eq hd hN hκ]
    rfl
  obtain ⟨A, hA, h⟩ := (End.guest_rawPcsCapped hD hv).2 j (by rw [lg_eq_gLog]; exact hj)
  have h' : memAt t.memory.read
      (End.mainValWith t.memory.read (.n (val% «main» "pcs_opened"))) j = gen ^ A := by
    -- on `h`: matching it against the goal would evaluate the table of places
    unfold B1.Main.pcsOpened at h
    exact memAt_of_load h
  refine ⟨A, hA, ?_⟩
  rw [hw, h', gen_pow_eq_ofK]
  rfl

/-- **The lane table answers the logarithm of each chain cell the decoder reads**, never the
fallback, where it holds more than `PCS_MAX_OPENINGS` powers. -/
theorem pcsOpened_words_lane (hD : End.DecoderObligations)
    (hv : ValidExecution guestProgram input t) {d : Dict} {N : ℕ} (hd : PowsOK d tagLanes N)
    (hN : N ≤ 2 ^ 64 - 1) (hκ : 2 ^ t.logMemorySize ≤ N) (hcap : pcsMaxOpenings < N)
    {dl₀ : K → Option ℕ} (hdl : DiscreteLogSpec dl₀) {j : ℕ}
    (hj : j ≤ gLogR d dl₀ (mw cellTabs d t.memory (val% «main» "meta[8]"))) :
    ∃ A ≤ pcsMaxOpenings, d.get (tagKey tagLanes (laneCode
      ((wordR d t.memory ((mw cellTabs d t.memory (val% «main» "pcs_opened")).limb 0 *
        addressOfIndex j)).limb 0))) = A + 1 := by
  obtain ⟨A, hA, h⟩ := pcsOpened_words_pow hD hv hd hN hκ hdl hj
  exact ⟨A, hA, by rw [h, get_lanes_addressOfIndex hd (by omega)]⟩

/-- **The raw leanPCS statements `decodeSites` reads hold at most `PCS_MAX_OPENINGS` claims
together**, on a valid execution, for any fallback logarithm and any dictionary whose two tables
are empty. -/
theorem decodeSites_rawPcsCapped (hD : End.DecoderObligations)
    (hv : ValidExecution guestProgram input t) {d : Dict} (hl : Fresh d tagLanes)
    (he : Fresh d tagEntries) {dl₀ : K → Option ℕ} (hdl : DiscreteLogSpec dl₀) :
    RawPcsCapped pcsMaxOpenings
      (decodeSites d dl₀ guestProgram t.memory t.stepCount).witness := by
  rw [decodeSites_eq hl he hdl hv]
  exact (End.guest_rawPcsCapped hD hv).1

end

end LeanVM.Guest.DecodeR
