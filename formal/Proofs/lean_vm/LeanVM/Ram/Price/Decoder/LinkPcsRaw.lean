module

public import LeanVM.Ram.Price.Decoder.LinkReaders
public import LeanVM.Ram.Price.Decoder.LinkPcsOpen
import LeanVM.Guest.DecodeR.PcsFacts
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main
import LeanVM.Guest.Fast.DiscreteLog
import LeanVM.Ram.Price.Decoder.LinkKit
import LeanVM.Ram.Price.Decoder.LinkLanes

/-!
# The decoder's readers within their bounds: a node's raw leanPCS statements, on a valid execution

On a valid execution of the guest, the decoder's obligations holding:

* `rawPcsCount_le`: the node's raw leanPCS statements are at most `PCS_MAX_OPENINGS`, and so are
  their claims together (`Guest/DecodeR/PcsFacts.lean`);
* **`rawPcs_valid_le`**: their readers cost at most `rawPcsConst`, `openingM` a claim and a
  statement's own readers each: the slot's search and the statement off the third region, the
  window table, the chain cells' logarithms off the lane table;
* **`readers_valid_le`**: the readers' price (`readers_le`) with it.
-/

namespace LeanVM.Ram.Price.Dec

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Auto LeanVM.Ram.Decoder LeanVM.Ram.Price.Ext
open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.DecodeR
open LeanVM.Guest.B1.Main (pcsMaxOpenings)

@[expose] public section

variable {input : PublicInput} {t : Execution guestProgram}

/-- A raw leanPCS statement's own readers, at the core's numbers: the slot's search four times,
the statement off its cells, the window table, two chain cells' logarithms off the lane table,
seven words and the rest. -/
def rawPcsOwnM : ℕ := 4 * 14210 + (3 * 1086 + pcsAtM) + (1086 + 4400) + 2 * 556 + 7 * 1086 + 1000500

/-- **The bound on a node's raw leanPCS statements**: `PCS_MAX_OPENINGS` claims with their
openings, as many statements' own readers. -/
def rawPcsConst : ℕ :=
  pcsMaxOpenings * (openingM 1086 + 108000) + pcsMaxOpenings * rawPcsOwnM + 200

/-- The bound's value. -/
theorem rawPcsConst_eq : rawPcsConst = 18874023528 := by decide

/-- **A node's raw leanPCS statements and their claims are at most `PCS_MAX_OPENINGS`**, on a
valid execution. -/
theorem rawPcsCount_le (hD : End.DecoderObligations) (hv : ValidExecution guestProgram input t) :
    gLogR (replayDict t) dlFallback
        (mw cellTabs (replayDict t) t.memory (val% «main» "meta[8]")) ≤ pcsMaxOpenings ∧
      ((rawPcsListR cellTabs (replayDict t) t.memory dlFallback
        (regionsR cellTabs (replayDict t) t.memory dlFallback).2.2
        (gLogR (replayDict t) dlFallback
            (mw cellTabs (replayDict t) t.memory (val% «main» "meta[2]")) +
          gLogR (replayDict t) dlFallback
            (mw cellTabs (replayDict t) t.memory (val% «main» "meta[5]")))
        (gLogR (replayDict t) dlFallback
          (mw cellTabs (replayDict t) t.memory (val% «main» "meta[8]"))) 0).map
            (·.2.length)).sum ≤ pcsMaxOpenings := by
  have hcap := decodeSites_rawPcsCapped hD hv (fresh_empty tagLanes) (fresh_empty tagEntries)
    (dl₀ := dlFallback) Fast.discreteLog_discreteLogSpec
  have hsum : ((rawPcsListR cellTabs (replayDict t) t.memory dlFallback
      (regionsR cellTabs (replayDict t) t.memory dlFallback).2.2
      (gLogR (replayDict t) dlFallback
          (mw cellTabs (replayDict t) t.memory (val% «main» "meta[2]")) +
        gLogR (replayDict t) dlFallback
          (mw cellTabs (replayDict t) t.memory (val% «main» "meta[5]")))
      (gLogR (replayDict t) dlFallback
        (mw cellTabs (replayDict t) t.memory (val% «main» "meta[8]"))) 0).map
          (·.2.length)).sum ≤ pcsMaxOpenings := hcap
  exact ⟨(rawPcsListR_count_le _ _ _ _ _ _ _ 0).trans hsum, hsum⟩

/-- **A node's raw leanPCS statements' readers on a valid execution**, the two lower layers
given: at most `rawPcsConst`. -/
theorem rawPcs_valid_le (hP : Pcs.PathOwed) (hF : Pcs.FullOwed) (hD : End.DecoderObligations)
    (hv : ValidExecution guestProgram input t) (pdl₀ : K → ℕ) {Dl : ℕ} (hdl : ∀ x, pdl₀ x ≤ Dl) :
    Auto.LeanVM.Guest.DecodeR.rawPcsListR.c0.price cellTabs (replayDict t) t.memory dlFallback
        pdl₀ (regionsR cellTabs (replayDict t) t.memory dlFallback).2.2
        (gLogR (replayDict t) dlFallback
            (mw cellTabs (replayDict t) t.memory (val% «main» "meta[2]")) +
          gLogR (replayDict t) dlFallback
            (mw cellTabs (replayDict t) t.memory (val% «main» "meta[5]")))
        (gLogR (replayDict t) dlFallback
          (mw cellTabs (replayDict t) t.memory (val% «main» "meta[8]"))) 0 ≤ rawPcsConst := by
  have hκ := logMemorySize_le hv
  have hR := readOK_replayDict hv hdl
  have hT := cellTabs_small
  have hpw := powsOK_replayDict hv
  have hN : 2 ^ max t.logMemorySize 19 ≤ 2 ^ 64 - 1 := by
    have : 2 ^ max t.logMemorySize 19 ≤ 2 ^ 63 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hκN : 2 ^ t.logMemorySize ≤ 2 ^ max t.logMemorySize 19 :=
    Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have hcN : pcsMaxOpenings < 2 ^ max t.logMemorySize 19 :=
    lt_of_lt_of_le (by decide : pcsMaxOpenings < 2 ^ 19)
      (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  have hrg := (regionsR_region cellTabs (d := replayDict t) (dl₀ := dlFallback) t.memory).2.2
  obtain ⟨hn8, hsum⟩ := rawPcsCount_le hD hv
  have l2 := gLogR_lt (replayDict t) dlFallback
    (mw cellTabs (replayDict t) t.memory (val% «main» "meta[2]"))
  have l5 := gLogR_lt (replayDict t) dlFallback
    (mw cellTabs (replayDict t) t.memory (val% «main» "meta[5]"))
  have l8 := gLogR_lt (replayDict t) dlFallback
    (mw cellTabs (replayDict t) t.memory (val% «main» "meta[8]"))
  have e := rawPcsListR_le hP hF (hR t.memory) hT (cS := 14210) (cA := 3 * 1086 + pcsAtM)
    (cT := 1086 + 4400) (cD := 556)
    (m := gLogR (replayDict t) dlFallback
      (mw cellTabs (replayDict t) t.memory (val% «main» "meta[8]")))
    (fun e he ↦ slotIn_le hrg.marks _ he) (fun e ↦ slotIn_lt hrg e)
    (fun a s hs ↦ pcsAt_le (hR t.memory) a hs) (tabsR_le hR hT t.memory)
    (fun i hi ↦ by
      obtain ⟨A, -, hA⟩ := pcsOpened_words_lane hD hv hpw hN hκN hcN
        Fast.discreteLog_discreteLogSpec hi
      exact gLogR_le_of (dlRC_le_hit (replayOK_replayDict hv).lanes dlFallback hA))
    (base := gLogR (replayDict t) dlFallback
        (mw cellTabs (replayDict t) t.memory (val% «main» "meta[2]")) +
      gLogR (replayDict t) dlFallback
        (mw cellTabs (replayDict t) t.memory (val% «main» "meta[5]")))
    (by omega)
    (gLogR (replayDict t) dlFallback
      (mw cellTabs (replayDict t) t.memory (val% «main» "meta[8]"))) 0 (by omega) (by omega)
  have p1 := Nat.mul_le_mul_right (openingM 1086 + 108000) hsum
  have p2 := Nat.mul_le_mul_right rawPcsOwnM hn8
  exact e.trans (Nat.add_le_add_right (Nat.add_le_add p1 p2) 200)

/-- **The readers' prices on a valid execution**, the two lower layers given, the node's raw
leanPCS statements within `rawPcsConst`. -/
theorem readers_valid_le (hP : Pcs.PathOwed) (hF : Pcs.FullOwed) (hD : End.DecoderObligations)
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
      readersConst + rawPcsConst + 110 * Dl + readersWord * 2 ^ t.logMemorySize := by
  have h := readers_le hD hv pdl₀ hdl hn (rawPcs_valid_le hP hF hD hv pdl₀ hdl)
  omega

end

end LeanVM.Ram.Price.Dec
