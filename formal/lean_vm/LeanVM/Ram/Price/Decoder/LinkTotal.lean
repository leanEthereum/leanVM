module

public import LeanVM.Ram.Price.Decoder.LinkReaders
public import LeanVM.Ram.Price.Decoder.LinkTables
public import LeanVM.Ram.Price.Decoder.LinkConst
public import LeanVM.Ram.Price.Decoder.LinkInput
public import LeanVM.Ram.Price.Decoder.LinkFlat
public import LeanVM.Cost.Flat.DecodeLength
public import LeanVM.Ram.End.DecoderProgram
public import LeanVM.Ram.Side
public import LeanVM.Guest.DecoderProgram

/-!
# The decoder compiled: its price

**`decoderPrice_le`**: on a valid execution of the guest of `S` steps and a memory of `2^κ` words,
an input of `n` numbers and an output of `o`, the decoder's function `0` costs at most

  `1100·n + 600·o + (198858 + 8·dlB)·S + 698·2^κ + the readers' + decConst`:

the input read (`1100` a number), the baby-step tables (`2^33`, once), the powers table, the lane
table (`698` a power, `2^max(κ, 19)` of them) and the pc table, the replay (`198858` a step and at
most eight fallback logarithms, `dlB` each), the sites' cells, the readers (`ReaderParts`), the
decoding flattened (`600` a number, `flatDecodingC_le`).
-/

namespace LeanVM.Ram.Price.Dec

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Price.Ext LeanVM.Ram.Decoder LeanVM.Ram.Auto
open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.DecodeR LeanVM.Extraction.Fast

@[expose] public section

/-- The decoder's price but its readers', its input's and output's and its steps' and words'. -/
def decConst : ℕ := 2 ^ 33 + 8 * dlB + 380580000

/-- The tables the replay starts from hold its invariant. -/
theorem replayOK_tablesR {κ : ℕ} {prog : LeanIsaProgram} (hm : max κ prog.logSize < 64) :
    ReplayOK (tablesR Dict.empty κ prog) := by
  have hN : 2 ^ max κ prog.logSize ≤ 2 ^ 64 - 1 := by
    have := Nat.pow_lt_pow_right (show 1 < 2 by omega) hm
    omega
  obtain ⟨hp, hc, he⟩ := tablesR_ok (fresh_empty tagLanes) (fresh_empty tagEntries) hN
  refine ⟨⟨_, hN, hp⟩, hc, fun k ↦ ?_⟩
  have := he k
  unfold emGet at this
  split at this
  · rename_i h; omega
  · cases this

/-- **The decoder's price** on a valid execution of the guest. -/
theorem decoderPrice_le {seed stmt wit : RBound} (R : ReaderParts seed stmt wit)
    {input : PublicInput} {t : Execution guestProgram}
    (hv : ValidExecution guestProgram input t) :
    LeanVM.Ram.End.decoderPrice (Machine.encodeGuestWitnessDecoderInput guestProgram t).toArray ≤
      1100 * (Machine.encodeGuestWitnessDecoderInput guestProgram t).length +
        600 * (Machine.encode (End.decode t.memory)).length +
        (198858 + 8 * dlB) * t.stepCount + 698 * 2 ^ t.logMemorySize +
        seed.at t.logMemorySize 0 + stmt.at t.logMemorySize dlB + wit.at t.logMemorySize dlB +
        decConst := by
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
    (discreteLogWith discreteLogTables) pdl_le Fast.genPows t.stepCount Registers.initial hS
    (replayOK_tablesR hm)
  have c6 := cellTabs_c0_le
  have c7 := R.seed hv
  have c8 := R.stmt hv _ dlB pdl_le
  have c9 := R.wit hv _ dlB pdl_le
  have hD : (decodeR2D Dict.empty (discreteLogWith discreteLogTables) guestProgram t.memory
      t.stepCount).2 = End.decode t.memory := by
    rw [decodeR2D_snd]
    exact decodeR2_eq (fresh_empty tagLanes) (fresh_empty tagEntries)
      Fast.discreteLog_discreteLogSpec hv
  have ho := LeanVM.Cost.Flat.encode_decode_length_le hv
  have c10 := flatDecodingC_le (End.decode t.memory) (by
    rw [LeanVM.Cost.Flat.flatDecoding_eq]; unfold LeanVM.Cost.Flat.outBound at ho; omega)
  rw [LeanVM.Cost.Flat.flatDecoding_eq] at c10
  have hmax := pow_max_le t.logMemorySize 19
  rw [hℓ] at c4
  have hosW : Fast.osWordsTab.length = 44 := rfl
  have hosC : Fast.osCallsTab.length = 44 := rfl
  have hdl : dlB = 1402481 := rfl
  have hnF : LeanVM.Guest.nFns = 984 := by decide
  unfold replayDict dlFallback at c7 c8 c9
  rw [LeanVM.Ram.End.decoderPrice, decoderFlatDC.price_eq, LeanVM.Cost.Flat.readDecoderInput_encode]
  simp only []
  rw [decodeR2DC.price_eq, hosW, hosC]
  rcases hr : decodeR2D Dict.empty (discreteLogWith discreteLogTables) guestProgram t.memory
    t.stepCount with ⟨d', D⟩
  rw [hr] at hD
  simp only [] at hD ⊢
  rw [hD]
  unfold decConst
  link_norm
  omega

end

end LeanVM.Ram.Price.Dec
