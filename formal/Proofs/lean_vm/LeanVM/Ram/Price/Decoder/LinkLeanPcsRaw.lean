module

public import LeanVM.Ram.Price.Decoder.LinkReaders
public import LeanVM.Ram.Price.Decoder.LinkLeanPcsOpen
public import LeanVM.Ram.Price.Decoder.LinkLeanPcsMerge
import LeanVM.Guest.DecodeR.LeanPcsFacts
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main
import LeanVM.Guest.Fast.DiscreteLog
import LeanVM.Ram.Price.Decoder.LinkKit
import LeanVM.Ram.Price.Decoder.LinkLanes

/-!
# The decoder's readers within their bounds: a node's raw leanPCS statement, on a valid execution

On a valid execution of the guest, the decoder's obligations holding, the reader of the node's raw
leanPCS statement costs at most `rawLeanPcsConst` (`rawLeanPcs_valid_le`), that of its merge at most
`mergeConst` (`merge_valid_le`), which `readers_valid_le` puts in the readers' price (`readers_le`).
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

/-- **The bound on a node's raw leanPCS statement**: `Node.maxRawLeanPcsClaims` claims with
their opening proofs, and the statement's own readers. -/
def rawLeanPcsConst : ℕ :=
  LeanVM.Node.maxRawLeanPcsClaims * (openingProofM 1086 + 108000) + rawLeanPcsOwnM

/-- **The bound on a node's merge**: two lists of `LeanPcs.maxClaimsPerStatement` claim hashes, `510`,
and its own readers, at the core's numbers as `rawLeanPcsOwnM`. -/
def mergeConst : ℕ :=
  510 * (5 * 1086 + 80000 + 2000) + (3 * 14210 + (1086 + 4400) + 556 + 8 * 1086 + 1000000)

omit [Guest.Compiled.Cpl.GuestChecks] in
/-- The bound's value. -/
theorem rawLeanPcsConst_eq : rawLeanPcsConst = 18862049750 := by decide

omit [Guest.Compiled.Cpl.GuestChecks] in
/-- The merge's bound's value. -/
theorem mergeConst_eq : mergeConst = 45646660 := by decide

omit [Guest.Compiled.Cpl.GuestChecks] in
/-- **A count of `main` that is `g^0` or `g^1` costs one logarithm off the lane table**, never the
fallback. -/
private theorem count_gLog_le (hv : ValidExecution guestProgram input t) (pdl₀ : K → ℕ) {k j : ℕ}
    (hk : End.mainValWith t.memory.read (.n k) = Protocol.Verifier.gen ^ j) (hj : j ≤ 1) :
    gLogRC.price (replayDict t) dlFallback pdl₀ (mw cellTabs (replayDict t) t.memory k) ≤ 556 := by
  have hκ := logMemorySize_le hv
  have hN : 2 ^ max t.logMemorySize 19 ≤ 2 ^ 64 - 1 := by
    have : 2 ^ max t.logMemorySize 19 ≤ 2 ^ 63 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have h19 : 2 ^ 19 ≤ 2 ^ max t.logMemorySize 19 := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  exact gLogR_le_of (dlRC_le_hit (replayOK_replayDict hv).lanes dlFallback
    (count_lane (powsOK_replayDict hv) hN (Nat.pow_le_pow_right (by omega) (le_max_left _ _)) hk
      (by omega)))

/-- **A node's raw leanPCS claims are at most `Node.maxRawLeanPcsClaims`**, on a valid
execution. -/
theorem rawLeanPcsCount_le (hD : End.DecoderObligations) (hv : ValidExecution guestProgram input t) :
    (rawLeanPcsClaimsR cellTabs (replayDict t) t.memory dlFallback
      (regionsR cellTabs (replayDict t) t.memory dlFallback).2.2
      (gLogR (replayDict t) dlFallback
          (mw cellTabs (replayDict t) t.memory (val% «main» "meta[2]")) +
        gLogR (replayDict t) dlFallback
          (mw cellTabs (replayDict t) t.memory (val% «main» "meta[5]")))).length ≤
      LeanVM.Node.maxRawLeanPcsClaims :=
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
  have hR := readOK_replayDict hv hdl
  have hT := cellTabs_small
  have MF := mainFacts_valid hD hv
  have hc := count_gLog_le hv pdl₀ (MF.counts 8 (by simp)).1 MF.rawpOne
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
    hc
    (base := gLogR (replayDict t) dlFallback
        (mw cellTabs (replayDict t) t.memory (val% «main» "meta[2]")) +
      gLogR (replayDict t) dlFallback
        (mw cellTabs (replayDict t) t.memory (val% «main» "meta[5]")))
    (by omega)
  have p1 := Nat.mul_le_mul_right (openingProofM 1086 + 108000) hlen
  exact e.trans (Nat.add_le_add_right p1 rawLeanPcsOwnM)

/-- **A node's merge's reader on a valid execution**: at most `mergeConst`. -/
theorem merge_valid_le (hD : End.DecoderObligations)
    (hv : ValidExecution guestProgram input t) (pdl₀ : K → ℕ) {Dl : ℕ} (hdl : ∀ x, pdl₀ x ≤ Dl) :
    mergeOptRC.price cellTabs (replayDict t) t.memory dlFallback
        pdl₀ (regionsR cellTabs (replayDict t) t.memory dlFallback).2.2
        (gLogR (replayDict t) dlFallback
            (mw cellTabs (replayDict t) t.memory (val% «main» "meta[2]")) +
          gLogR (replayDict t) dlFallback
            (mw cellTabs (replayDict t) t.memory (val% «main» "meta[5]")) +
          gLogR (replayDict t) dlFallback
            (mw cellTabs (replayDict t) t.memory (val% «main» "meta[8]"))) ≤ mergeConst := by
  have hR := readOK_replayDict hv hdl
  have hT := cellTabs_small
  have MF := mainFacts_valid hD hv
  have hc := count_gLog_le hv pdl₀ MF.mergeOne.1 MF.mergeOne.2
  have hrg := (regionsR_region cellTabs (d := replayDict t) (dl₀ := dlFallback) t.memory).2.2
  have l2 := gLogR_lt (replayDict t) dlFallback
    (mw cellTabs (replayDict t) t.memory (val% «main» "meta[2]"))
  have l5 := gLogR_lt (replayDict t) dlFallback
    (mw cellTabs (replayDict t) t.memory (val% «main» "meta[5]"))
  have l8 := gLogR_lt (replayDict t) dlFallback
    (mw cellTabs (replayDict t) t.memory (val% «main» "meta[8]"))
  exact mergeOptR_le (hR t.memory) hT (cS := 14210) (cT := 1086 + 4400) (cD := 556)
    (fun e he ↦ slotIn_le hrg.marks _ he) (fun e ↦ slotIn_lt hrg e)
    (tabsR_le hR hT t.memory)
    hc (by omega)

/-- **The readers' prices on a valid execution**, the node's raw leanPCS statement within
`rawLeanPcsConst`, its merge within `mergeConst`. -/
theorem readers_valid_le (hD : End.DecoderObligations)
    (hv : ValidExecution guestProgram input t) (pdl₀ : K → ℕ) {Dl : ℕ} (hdl : ∀ x, pdl₀ x ≤ Dl)
    {n : ℕ} (hn : n < 2 ^ 64) :
    decIvRC.price cellTabs (replayDict t) t.memory +
        decStmtRC.price cellTabs (replayDict t) t.memory dlFallback pdl₀ +
        kidOutsKC.price cellTabs Fast.whirTabs n (replayDict t) t.memory dlFallback pdl₀
          (gLogR (replayDict t) dlFallback
            (mw cellTabs (replayDict t) t.memory (val% «main» "n_children"))) 0 +
        decWitRC.price cellTabs (replayDict t) t.memory dlFallback pdl₀
          (kidOutsK cellTabs Fast.whirTabs n (replayDict t) t.memory dlFallback
            (gLogR (replayDict t) dlFallback
              (mw cellTabs (replayDict t) t.memory (val% «main» "n_children"))) 0) ≤
      readersConst + rawLeanPcsConst + mergeConst + 112 * Dl + readersWord * 2 ^ t.logMemorySize := by
  have h := readers_le hD hv pdl₀ hdl hn (rawLeanPcs_valid_le hD hv pdl₀ hdl) (merge_valid_le hD hv pdl₀ hdl)
  omega

end

end LeanVM.Ram.Price.Dec
