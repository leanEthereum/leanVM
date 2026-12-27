module

public import LeanVM.Ram.Price.Decoder.LinkReaders
public import LeanVM.Ram.Price.Decoder.LinkLeanPcsOpen
import LeanVM.Guest.DecodeR.LeanPcsFacts
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main
import LeanVM.Guest.Fast.DiscreteLog
import LeanVM.Ram.Price.Decoder.LinkKit
import LeanVM.Ram.Price.Decoder.LinkLanes

/-!
# The decoder's readers within their bounds: a node's raw leanPCS statement, on a valid execution

On a valid execution of the guest, the decoder's obligations holding:

* `rawLeanPcsCount_le`: the node's raw leanPCS claims are at most `LeanPcs.maxClaimsPerStatement`
  (`Guest/DecodeR/LeanPcsFacts.lean`);
* **`rawLeanPcs_valid_le`**: their reader costs at most `rawLeanPcsConst`, `openingProofM` a claim and the
  statement's own readers: the slot's search, the window table, the count's logarithm off the lane
  table;
* **`readers_valid_le`**: the readers' price (`readers_le`) with it.
-/

namespace LeanVM.Ram.Price.Dec

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Auto LeanVM.Ram.Decoder LeanVM.Ram.Price.Ext
open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.DecodeR

@[expose] public section

set_option linter.concreteInstances false

variable [Guest.Compiled.Cpl.GuestChecks]

variable {input : PublicInput} {t : Execution guestProgram}

/-- The raw leanPCS statement's own readers, at the core's numbers: the slot's search three times,
the window table, the count's logarithm off the lane table, five words and the rest. -/
def rawLeanPcsOwnM : ℕ := 3 * 14210 + (1086 + 4400) + 556 + 5 * 1086 + 1000000

/-- **The bound on a node's raw leanPCS statement**: `LeanPcs.maxClaimsPerStatement` claims with
their opening proofs, and the statement's own readers. -/
def rawLeanPcsConst : ℕ :=
  LeanPcs.maxClaimsPerStatement * (openingProofM 1086 + 108000) + rawLeanPcsOwnM

omit [Guest.Compiled.Cpl.GuestChecks] in
/-- The bound's value. -/
theorem rawLeanPcsConst_eq : rawLeanPcsConst = 18862049750 := by decide

/-- **A node's raw leanPCS claims are at most `LeanPcs.maxClaimsPerStatement`**, on a valid
execution. -/
theorem rawLeanPcsCount_le (hD : End.DecoderObligations) (hv : ValidExecution guestProgram input t) :
    (rawLeanPcsClaimsR cellTabs (replayDict t) t.memory dlFallback
      (regionsR cellTabs (replayDict t) t.memory dlFallback).2.2
      (gLogR (replayDict t) dlFallback
          (mw cellTabs (replayDict t) t.memory (val% «main» "meta[2]")) +
        gLogR (replayDict t) dlFallback
          (mw cellTabs (replayDict t) t.memory (val% «main» "meta[5]")))).length ≤
      LeanPcs.maxClaimsPerStatement :=
  decodeSites_rawLeanPcsCapped hD hv (fresh_empty tagLanes) (fresh_empty tagEntries)
    (dl₀ := dlFallback) Fast.discreteLog_discreteLogSpec

/-- **A node's raw leanPCS statement's reader on a valid execution**: at most `rawLeanPcsConst`. -/
theorem rawLeanPcs_valid_le (hD : End.DecoderObligations)
    (hv : ValidExecution guestProgram input t) (pdl₀ : K → ℕ) {Dl : ℕ} (hdl : ∀ x, pdl₀ x ≤ Dl) :
    rawLeanPcsClaimsRC.price cellTabs (replayDict t) t.memory dlFallback
        pdl₀ (regionsR cellTabs (replayDict t) t.memory dlFallback).2.2
        (gLogR (replayDict t) dlFallback
            (mw cellTabs (replayDict t) t.memory (val% «main» "meta[2]")) +
          gLogR (replayDict t) dlFallback
            (mw cellTabs (replayDict t) t.memory (val% «main» "meta[5]"))) ≤ rawLeanPcsConst := by
  have hκ := logMemorySize_le hv
  have hR := readOK_replayDict hv hdl
  have hT := cellTabs_small
  have hpw := powsOK_replayDict hv
  have hN : 2 ^ max t.logMemorySize 19 ≤ 2 ^ 64 - 1 := by
    have : 2 ^ max t.logMemorySize 19 ≤ 2 ^ 63 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hκN : 2 ^ t.logMemorySize ≤ 2 ^ max t.logMemorySize 19 :=
    Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h1N : 1 < 2 ^ max t.logMemorySize 19 :=
    lt_of_lt_of_le (by decide : 1 < 2 ^ 19) (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  obtain ⟨A, -, hA⟩ := rawLeanPcsCount_lane hD hv hpw hN hκN h1N
  have hrg := (regionsR_region cellTabs (d := replayDict t) (dl₀ := dlFallback) t.memory).2.2
  have hlen := rawLeanPcsCount_le hD hv
  have l2 := gLogR_lt (replayDict t) dlFallback
    (mw cellTabs (replayDict t) t.memory (val% «main» "meta[2]"))
  have l5 := gLogR_lt (replayDict t) dlFallback
    (mw cellTabs (replayDict t) t.memory (val% «main» "meta[5]"))
  have e := rawLeanPcsClaimsR_le (hR t.memory) hT (cS := 14210) (cT := 1086 + 4400)
    (cD := 556)
    (fun e he ↦ slotIn_le hrg.marks _ he) (fun e ↦ slotIn_lt hrg e)
    (tabsR_le hR hT t.memory)
    (gLogR_le_of (dlRC_le_hit (replayOK_replayDict hv).lanes dlFallback hA))
    (base := gLogR (replayDict t) dlFallback
        (mw cellTabs (replayDict t) t.memory (val% «main» "meta[2]")) +
      gLogR (replayDict t) dlFallback
        (mw cellTabs (replayDict t) t.memory (val% «main» "meta[5]")))
    (by omega)
  have p1 := Nat.mul_le_mul_right (openingProofM 1086 + 108000) hlen
  exact e.trans (Nat.add_le_add_right p1 rawLeanPcsOwnM)

/-- **The readers' prices on a valid execution**, the node's raw leanPCS statement within
`rawLeanPcsConst`. -/
theorem readers_valid_le (hD : End.DecoderObligations)
    (hv : ValidExecution guestProgram input t) (pdl₀ : K → ℕ) {Dl : ℕ} (hdl : ∀ x, pdl₀ x ≤ Dl)
    {n : ℕ} (hn : n < 2 ^ 64) :
    decIvRC.price cellTabs (replayDict t) t.memory +
        decStmtRC.price cellTabs (replayDict t) t.memory dlFallback pdl₀ +
        kidOutsKC.price cellTabs Fast.whirTabs n (replayDict t) t.memory dlFallback pdl₀
          (gLogR (replayDict t) dlFallback
            (mw cellTabs (replayDict t) t.memory (val% «main» "meta[9]"))) 0 +
        decWitRC.price cellTabs (replayDict t) t.memory dlFallback pdl₀
          (kidOutsK cellTabs Fast.whirTabs n (replayDict t) t.memory dlFallback
            (gLogR (replayDict t) dlFallback
              (mw cellTabs (replayDict t) t.memory (val% «main» "meta[9]"))) 0) ≤
      readersConst + rawLeanPcsConst + 110 * Dl + readersWord * 2 ^ t.logMemorySize := by
  have h := readers_le hD hv pdl₀ hdl hn (rawLeanPcs_valid_le hD hv pdl₀ hdl)
  omega

end

end LeanVM.Ram.Price.Dec
