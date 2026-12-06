module

public import LeanVM.Ram.Price.Decoder.LinkReaders
import LeanVM.Ram.Price.Decoder.LinkTables
import LeanVM.Ram.Price.Decoder.LinkConst
import LeanVM.Ram.Price.Decoder.LinkInput
import LeanVM.Ram.Price.Decoder.LinkFlat
import LeanVM.Guest.DecodeBounds
public import LeanVM.Ram.End.DecoderProgram
import LeanVM.Ram.Side
public import LeanVM.Ram.Price.Decoder.LinkLog
import LeanVM.Guest.Fast.DiscreteLog
import LeanVM.Guest.Bytecode

/-!
# The decoder compiled: its price

**`decoderPrice_le`**: on a valid execution of the guest of `S` steps and a memory of `2^κ` words,
an input of `n` numbers and an output of `o`, the decoder's function `0` costs at most

  `1100·n + 600·o + 217700·S + (698 + readersWord)·2^κ + decConst`:

the input read (`1100` a number), the baby-step tables (`2^33`, once), the powers table, the lane
table (`698` a power, `2^max(κ, 19)` of them) and the pc table, the replay (`217700` a step, every
bound off the lane table), the sites' cells, the readers and the children's walks (`readers_le`,
`60` fallback logarithms of `dlB` each), the decoding flattened (`600` a number,
`flatDecodingC_le`).
-/

namespace LeanVM.Ram.Price.Dec

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Price.Ext LeanVM.Ram.Decoder LeanVM.Ram.Auto
open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.DecodeR LeanVM.Extraction.Fast

@[expose] public section

/-- The decoder's constant price: the baby-step tables, the readers', the rest. -/
def decConst : ℕ := 2 ^ 33 + readersConst + 60 * dlB + 381600000

/-- **The decoder's price** on a valid execution of the guest. -/
theorem decoderPrice_le {input : PublicInput} {t : Execution guestProgram}
    (hv : ValidExecution guestProgram input t) :
    LeanVM.Ram.End.decoderPrice (CostMachine.encodeGuestWitnessDecoderInput guestProgram t).toArray ≤
      1100 * (CostMachine.encodeGuestWitnessDecoderInput guestProgram t).length +
        600 * (CostMachine.encode (End.decode t.memory)).length +
        217700 * t.stepCount + (698 + readersWord) * 2 ^ t.logMemorySize + decConst := by
  have hκ : t.logMemorySize ≤ 30 := hv.1.2.1
  have hS := hv.stepCount_lt
  have hℓ : guestProgram.logSize = 19 := guest_logSize
  have hm : max t.logMemorySize guestProgram.logSize < 64 := by omega
  have hn := LeanVM.Guest.End.decoderInput_length_le t
  have hp30 : 2 ^ t.logMemorySize ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hκ
  have c1 := readDecoderInputC_le guestProgram t (by omega) (by omega)
  have c2 := discreteLogTablesC_le
  have c3 := genPows_c0_le
  have c4 := tablesRC_le (d := Dict.empty) (fresh_empty tagEntries) hm
  have c5 := replayR_c0_le guestProgram (by omega) (by omega) t.memory
    (discreteLogWith discreteLogTables)
    (pdl₀ := fun x ↦ decoderFlatDC.lam0.price discreteLogTables x + capture 1) Fast.genPows
    t.stepCount Registers.initial hS (replayOK_tablesR hm)
  have c6 := cellTabs_c0_le
  have hR := readOK_replayDict hv pdl_le
  have c7 := readers_le hv _ pdl_le (n := 16 * 2 ^ guestProgram.logSize) (by rw [hℓ]; norm_num)
  have c8 := mw_le (hR t.memory) cellTabs_small.main (k := 6) (by omega)
  have c9 := gLogR_le (hR t.memory) (mw cellTabs (replayDict t) t.memory 6)
  have c11 := op_shl_one_le_word (k := guestProgram.logSize) (by omega)
  have c12 := Ext.op_le_word (o := .multiply) (a := 16) (b := 2 ^ guestProgram.logSize)
    (by norm_num) (by rw [hℓ]; norm_num)
  have hD : (decodeSitesD Dict.empty (discreteLogWith discreteLogTables) guestProgram t.memory
      t.stepCount).2 = End.decode t.memory := by
    rw [decodeSitesD_snd]
    exact decodeSites_eq (fresh_empty tagLanes) (fresh_empty tagEntries)
      Fast.discreteLog_discreteLogSpec hv
  have ho := LeanVM.Guest.End.encode_decode_length_le hv
  have c10 := flatDecodingC_le (End.decode t.memory) (by
    rw [LeanVM.Ram.Lang.Flat.flatDecoding_eq]; unfold LeanVM.Guest.End.outBound at ho; omega)
  rw [LeanVM.Ram.Lang.Flat.flatDecoding_eq] at c10
  have hmax := pow_max_le t.logMemorySize 19
  rw [hℓ] at c4
  have hosW : Fast.osWordsTab.length = 44 := rfl
  have hosC : Fast.osCallsTab.length = 44 := rfl
  have hdl : dlB = 1402481 := rfl
  have hnF : LeanVM.Guest.nFns = fn_count% := by decide
  unfold replayDict dlFallback at c7 c8 c9
  rw [LeanVM.Ram.End.decoderPrice, decoderFlatDC.price_eq,
    LeanVM.Ram.Lang.Flat.readDecoderInput_encode]
  simp only []
  rw [decodeSitesDC.price_eq, hosW, hosC]
  rcases hr : decodeSitesD Dict.empty (discreteLogWith discreteLogTables) guestProgram t.memory
    t.stepCount with ⟨d', D⟩
  rw [hr] at hD
  simp only [] at hD ⊢
  rw [hD]
  unfold decConst readersConst readersWord at *
  link_norm
  omega

end

end LeanVM.Ram.Price.Dec
