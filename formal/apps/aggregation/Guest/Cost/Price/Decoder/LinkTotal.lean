module

public import Guest.Cost.Lang.Flat.Read
public import Guest.Cost.Price.Decoder.LinkReaders
import Guest.Cost.Price.Decoder.LinkConst
import Guest.Cost.Price.Decoder.LinkFlat
import Guest.DecodeBounds
public import Guest.Cost.End.DecoderProgram
import Zkvm.Cost.Side
public import Guest.Cost.Price.Decoder.LinkLog
import Guest.Fast.DiscreteLog
import Guest.Bytecode
import Zkvm.Cost.Price.Extractor.LinkAsmRead
public import Guest.Cost.Decoder.CompiledFlat
import Guest.Cost.Price.Decoder.LinkKit
import Zkvm.Cost.Price.Extractor.LinkKit
import Zkvm.Cost.Price.Extractor.LinkAsmRunner
public import Guest.Cost.Decoder.CompiledTables
public import Cost.Price.Kit
import Guest.Cost.Price.Decoder.LinkLanes
import Guest.Cost.Price.Decoder.Replay
public import Zkvm.Cost.Price.KeccakCount
import all Guest.Statement.Data.Bytecode
import Guest.Cost.Price.Decoder.LinkSigsXmss

/-!
# The decoder compiled: the tables

* **the pc table's fill** (`fillPcs_c0_le`): `14900` a function, each function's word read at most
  `nFns` as filled so far (`PcsUpTo`: at most one function at a pc);
* **the tables** (`tablesRC_le`): the lane table of `2^max(κ, ℓ)` powers (`698` a power,
  `powTableD_price_le`) and the pc table;
* the powers table (`genPows_c0_le`): `34` squarings and `128` products.
-/

namespace LeanVM.Ram.Price.Dec

open LeanVM.Ram Cost.Ram LeanVM.Ram.Price Cost.Ram.Price LeanVM.Ram.Price.Ext Cost.Ram.Price.Ext LeanVM.Ram.Decoder Cost.Ram.Auto
open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR LeanVM.Guest.Located
open Common.Parameters

@[expose] public section

theorem pow_max_le (a b : ℕ) : 2 ^ max a b ≤ 2 ^ a + 2 ^ b := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; exact Nat.le_add_left _ _
  · rw [max_eq_left h]; exact Nat.le_add_right _ _

/-- **The deployed guest's `KECCAK` instructions**: at most `140000`. -/
theorem keccakCount_guest_le :
    keccakCount (List.ofFn Guest.guestProgram.instructions) ≤ 140000 := by
  -- The kernel's walk of one `2048`-instruction block nests past the default depth (`512`).
  have h : blocksA Guest.Data.blocks 0 ≤ 140000 := by
    set_option maxRecDepth 1024 in decide +kernel
  rw [blocksA_eq, Nat.zero_add] at h
  refine Nat.le_trans ?_ h
  show keccakCount (List.ofFn fun i ↦ Guest.guestCode.getD i.val _) ≤ _
  rw [Guest.guestCode]
  exact keccakCount_ofFn_getD_le _ _ rfl

/-! ## The pc table -/

/-- **The pc table filled with the functions below `j`.** -/
def PcsUpTo (j : ℕ) (d : Dict) : Prop :=
  ∀ l < 2 ^ 64, unpackFns (d.get (pcKey l)) =
    ((List.range j).foldl Guest.DecoderTables.addEntry .empty).getD l []

/-- A function more filed. -/
theorem PcsUpTo.succ {j : ℕ} {d : Dict} (h : PcsUpTo j d) (hj : j < LeanVM.Guest.nFns) :
    PcsUpTo (j + 1) (fillPcs d j 1) := fun l hl ↦ by
  rw [fillPcs_spec 1 j d _ (by omega) h l hl, List.range_succ, List.foldl_append]
  rfl

/-- So far, a pc's word is at most `nFns`. -/
theorem PcsUpTo.get_le {j : ℕ} {d : Dict} (h : PcsUpTo j d) (hj : j ≤ LeanVM.Guest.nFns) {l : ℕ}
    (hl : l < 2 ^ 64) : d.get (pcKey l) ≤ LeanVM.Guest.nFns := by
  obtain ⟨h1, h2⟩ := pcFold_getD_le hj l
  rw [← h l hl] at h1 h2
  exact le_of_unpackFns h1 fun i hi ↦ by have := h2 i hi; omega

/-- `2^64 · v`, `v` a word: at most `wide`. -/
theorem op_mul_pow64_le {v : ℕ} (hv : v < 2 ^ 64) :
    op .multiply (2 ^ 64) v ≤ Cost.Ram.Glue.wide := by
  have := Glue.op_mul_le_limbs (a := 2 ^ 64) (b := v) (m := 2) (by omega) (by norm_num)
    (by omega) (by have := Nat.mul_lt_mul_of_pos_left hv (show 0 < 2 ^ 64 by positivity); omega)
  simp only [Glue.wide] at *
  omega

/-- **The pc table's fill, functions `j, …, j + n − 1`**: `14900` a function. -/
theorem fillPcs_c0_le : ∀ (n j : ℕ) (d : Dict), j + n ≤ LeanVM.Guest.nFns → PcsUpTo j d →
    LeanVM.Guest.DecodeR.fillPcs.c0.price d j n ≤ 14900 * n + 76
  | 0, j, d, _, _ => by
    rw [LeanVM.Guest.DecodeR.fillPcs.c0.price_eq]
    simp only [Nat.rec_zero]
    dl_ops; dl_omega
  | n + 1, j, d, hn, h => by
    have hn' : LeanVM.Guest.nFns < 2 ^ 12 := by decide
    have he := Guest.DecoderTables.entry_lt j
    have hk := laneCode_lt64 (addressOfIndex (Guest.DecoderTables.guestEntries.getD j 0))
    have hv := h.get_le (by omega) hk
    have ih := fillPcs_c0_le n (j + 1) (fillPcs d j 1) (by omega) (h.succ (by omega))
    have h1 := cellPow_le (c := Guest.DecoderTables.guestEntries.getD j 0) (k := 19) he (by omega)
    have h2 := tagKey_c0_le (t := tagEntries) (by decide)
      (addressOfIndex (Guest.DecoderTables.guestEntries.getD j 0))
    have h3 := dict_lane_le (t := tagEntries) (by decide) hk
    rw [LeanVM.Guest.DecodeR.fillPcs.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    rw [show d.set (pcKey (laneCode (addressOfIndex (Guest.DecoderTables.guestEntries.getD j 0))))
        (j + 1 + 2 ^ 64 * d.get (pcKey (laneCode (addressOfIndex
          (Guest.DecoderTables.guestEntries.getD j 0))))) = fillPcs d j 1 from rfl]
    unfold pcKey at *
    generalize d.get (tagKey tagEntries (laneCode (addressOfIndex
      (Guest.DecoderTables.guestEntries.getD j 0)))) = v at *
    have h4 := op_mul_pow64_le (v := v) (by omega)
    have h5 := Glue.op_le_wide (o := .add) (a := j + 1) (b := 2 ^ 64 * v) (by omega) (by omega)
      (by decide) (by decide) (by decide)
    dl_ops; dl_omega

/-- **The tables**: the lane table of `2^max(κ, ℓ)` powers, the pc table. -/
theorem tablesRC_le {d : Dict} (he : Fresh d tagEntries) {κ : ℕ} {prog : LeanIsaProgram}
    (hm : max κ prog.logSize < 64) :
    tablesRC.price d κ prog ≤ 698 * 2 ^ max κ prog.logSize + 14900 * LeanVM.Guest.nFns + 453 := by
  have hp : 2 ^ max κ prog.logSize < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hm
  have h1 := powTableD_price_le (t := tagLanes) (by decide) (2 ^ max κ prog.logSize) d 0 1
    (by omega)
  have hP : PcsUpTo 0 (powTableD tagLanes d (2 ^ max κ prog.logSize) 0 1) := fun l _ ↦ by
    rw [pcKey, get_powTableD_of_ne (by decide) (by decide) (by decide), he, unpackFns_zero]
    rfl
  have h2 := fillPcs_c0_le LeanVM.Guest.nFns 0 _ (by omega) hP
  have hκ : κ < 64 := by omega
  have hℓ : prog.logSize < 64 := by omega
  rw [tablesRC.price_eq]
  simp only [tableEntryC] at h1
  dl_ops; dl_omega

end

end LeanVM.Ram.Price.Dec

/-!
# The decoder compiled: its input read

The decoder's input (the program, then the execution, `Cost/Lang/Flat/Read.lean`'s
`readDecoderInput`) read off an honest encoding in place: the memory `913` a number
(`readMemory_c0_le`), the execution (`readExecution_c0_le`), **the input** at most `1100` a number and `25000` a `KECCAK` instruction
of the program (`readDecoderInputC_le`, the program's read `readProgram_price`).
-/

namespace LeanVM.Ram.Price.Dec

open LeanVM.Ram Cost.Ram LeanVM.Ram.Price Cost.Ram.Price LeanVM.Ram.Price.Ext Cost.Ram.Price.Ext LeanVM.Ram.Decoder Cost.Ram.Auto
open LeanVM.Ram.Lang.Flat LeanVM.Ram.Lang.Parse LeanVM.Parameters LeanVM.Semantics
open Common.Parameters

@[expose] public section

variable {A : Array ℕ}

/-- Words of `E` in a row: `900` a number. -/
theorem readEs_price (hA : A.size < 2 ^ 190) :
    ∀ (l : List E) i, At A i (l.flatMap Cost.Machine.encode) →
      readEs.c0.price A l.length i ≤ 900 * (l.flatMap Cost.Machine.encode).length + 200 :=
  loop_price (fun n i ↦ readEs.c0.price A n i) 900 200
    (fun i ↦ by rw [readEs.c0.price_eq]; loop_zero) fun x xs i h ↦ by
      have hs := at_le_size h
      have hl := length_le_flatMap (fun x : E ↦ by simp) xs
      rw [At.append, len_e] at h
      simp only [List.length_append, len_e] at hs
      rw [readEs.c0.price_eq]
      simp only [Nat.lt_add_one, ↓reduceIte, readE_at h.1, len_e, readEs_at h.2]
      have := readE_price h.1 hA
      ops3
      kit_omega [read_atoms]

/-- **A memory image read**: `913` a number. -/
theorem readMemory_c0_le {κ : ℕ} {f : MemoryImage κ} {i : ℕ} (h : At A i (Cost.Machine.encode f))
    (hA : A.size < 2 ^ 190) (hκ : κ < 64) :
    LeanVM.Ram.Lang.Flat.readMemory.c0.price κ A i ≤ 913 * (Cost.Machine.encode f).length + 700 := by
  have h' : At A i ((List.ofFn f).flatMap Cost.Machine.encode) := h
  have hc := readEs_price hA (List.ofFn f) i h'
  have hr := readEs_at h'
  have hl : (Cost.Machine.encode f).length = 2 * 2 ^ κ := by
    change ((List.ofFn f).flatMap Cost.Machine.encode).length = _
    simp [List.length_flatMap, Function.comp_def, Nat.mul_comm]
  rw [List.length_ofFn] at hc hr
  change readEs.c0.price A (2 ^ κ) i ≤ 900 * (Cost.Machine.encode f).length + 200 at hc
  have hp : 2 ^ κ < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hκ
  rw [readMemory.c0.price_eq, hr]
  simp only [List.size_toArray, List.length_ofFn, ↓reduceDIte]
  have : arrOfList (2 ^ κ) = 25 * 2 ^ κ + 34 := by simp only [arrOfList, Cost.Ram.A]
  dl_ops; dl_omega

/-- **An execution read**: `913` a number. -/
theorem readExecution_c0_le {prog : LeanIsaProgram} {t : Execution prog} {i : ℕ}
    (h : At A i (Cost.Machine.encode t)) (hA : A.size < 2 ^ 190) (hκ : t.logMemorySize < 64) :
    LeanVM.Ram.Lang.Flat.readExecution.c0.price prog A i ≤
      913 * (Cost.Machine.encode t).length + 1000 := by
  obtain ⟨κ, m, st⟩ := t
  have hs := at_le_size h
  change At A i ((κ :: Cost.Machine.encode m) ++ [st]) at h
  change i + ((κ :: Cost.Machine.encode m) ++ [st]).length ≤ A.size at hs
  change _ ≤ 913 * ((κ :: Cost.Machine.encode m) ++ [st]).length + 1000
  rw [At.append, At.cons] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  have hm := readMemory_c0_le h1 hA hκ
  simp only [List.length_cons, List.length_append, List.length_nil] at h2 hs ⊢
  have hlt : i < A.size := by omega
  have hlt2 : i + 1 + (Cost.Machine.encode m).length < A.size := by omega
  have hg := get_at (l := []) (show At A (i + 1 + (Cost.Machine.encode m).length) [st] by
    rw [show i + 1 + (Cost.Machine.encode m).length = i + ((Cost.Machine.encode m).length + 1) by omega]
    exact h2)
  rw [readExecution.c0.price_eq]
  simp only [hlt, ↓reduceIte, h0, readMemory_at h1, hlt2, hg]
  ops3
  kit_omega [read_atoms]

/-- **The decoder's input read**: `1100` a number, `25000` a `KECCAK` instruction of the program. -/
theorem readDecoderInputC_le (prog : LeanIsaProgram) (t : Execution prog)
    (hA : (CostMachine.encodeGuestWitnessDecoderInput prog t).length < 2 ^ 190)
    (hκ : t.logMemorySize < 64) :
    readDecoderInputC.price (CostMachine.encodeGuestWitnessDecoderInput prog t).toArray ≤
      1100 * (CostMachine.encodeGuestWitnessDecoderInput prog t).length +
        25000 * keccakCount (List.ofFn prog.instructions) + 2000 := by
  change (Cost.Machine.encode prog ++ Cost.Machine.encode t).length < 2 ^ 190 at hA
  change readDecoderInputC.price (Cost.Machine.encode prog ++ Cost.Machine.encode t).toArray ≤
    1100 * (Cost.Machine.encode prog ++ Cost.Machine.encode t).length + _ + _
  have h := at_whole (Cost.Machine.encode prog ++ Cost.Machine.encode t)
  have hA' : (Cost.Machine.encode prog ++ Cost.Machine.encode t).toArray.size < 2 ^ 190 := by
    simpa using hA
  rw [At.append, Nat.zero_add] at h
  have c1 := readProgram_price h.1 hA'
  have c2 := readExecution_c0_le h.2 hA' hκ
  rw [readDecoderInputC.price_eq]
  simp only [readProgram_at h.1, Nat.zero_add, readExecution_at h.2, List.length_append]
  kit_omega [read_atoms]

end

end LeanVM.Ram.Price.Dec

/-!
# The decoder compiled: its price

**`decoderPrice_le`**: on a valid execution of the guest of `S` steps and a memory of `2^κ`
words, its obligations holding, an input of `n` numbers and an output of `o`, the decoder's function
`0` costs at most

  `1100·n + 600·o + 217700·S + (698 + readersWord)·2^κ + decConst`:

the input read (`1100` a number, `25000` each of the guest's at most `140000` `KECCAK` instructions,
`keccakCount_guest_le`), the baby-step tables (`2^33`, once), the powers table, the lane table
(`698` a power, `2^max(κ, 19)` of them) and the pc table, the replay (`217700` a step, every bound
off the lane table), the sites' cells, the readers and the children's walks (`readers_le`, `60`
fallback logarithms of `dlB` each), the decoding flattened (`600` a number, `flatDecodingC_le`).
-/

namespace LeanVM.Ram.Price.Dec

open Cost.Ram Cost.Ram.Price
open Common.Parameters

open LeanVM.Ram Cost.Ram LeanVM.Ram.Price Cost.Ram.Price LeanVM.Ram.Price.Ext Cost.Ram.Price.Ext LeanVM.Ram.Decoder Cost.Ram.Auto
open _root_.LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.DecodeR
  LeanVM.Extraction.Fast
open Common.Parameters

@[expose] public section

/-- The decoder's constant price: the baby-step tables, the readers', the program's `KECCAK`
instructions read, the rest. -/
def decConst : ℕ := 2 ^ 33 + readersConst + 60 * dlB + 25000 * 140000 + 381600000

/-- **The decoder's price** on a valid execution of the guest, its obligations holding. -/
theorem decoderPrice_le (hD : End.DecoderObligations) {input : PublicInput}
    {t : Execution guestProgram} (hv : ValidExecution guestProgram input t) (hl : WithinLimits t) :
    LeanVM.Ram.End.decoderPrice (CostMachine.encodeGuestWitnessDecoderInput guestProgram t).toArray ≤
      1100 * (CostMachine.encodeGuestWitnessDecoderInput guestProgram t).length +
        600 * (Cost.Machine.encode (End.decode t.memory)).length + 217700 * t.stepCount +
        (698 + readersWord) * 2 ^ t.logMemorySize + decConst := by
  have hκ : t.logMemorySize ≤ 30 := hl.2
  have hS := hv.stepCount_lt
  have hℓ : guestProgram.logSize = 19 := guest_logSize
  have hm : max t.logMemorySize guestProgram.logSize < 64 := by omega
  have hn := LeanVM.Guest.End.decoderInput_length_le t
  have hp30 : 2 ^ t.logMemorySize ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hκ
  have c1 := readDecoderInputC_le guestProgram t (by omega) (by omega)
  have c0 : keccakCount (List.ofFn guestProgram.instructions) ≤ 140000 := keccakCount_guest_le
  have c2 := discreteLogTablesC_le
  have c3 := genPows_c0_le
  have c4 := tablesRC_le (d := Dict.empty) (fresh_empty tagEntries) hm
  have c5 := replayR_c0_le guestProgram (by omega) (by omega) t.memory
    (discreteLogWith discreteLogTables)
    (pdl₀ := fun x ↦ decoderFlatDC.lam0.price discreteLogTables x + capture 1) Fast.genPows
    t.stepCount Registers.initial hS
    (replayOK_tablesR (fresh_empty tagLanes) (fresh_empty tagEntries) hm)
  have c6 := cellTabs_c0_le
  have hR := readOK_replayDict hl pdl_le
  have c7 := readers_le hD hv hl _ pdl_le (n := 16 * 2 ^ guestProgram.logSize)
    (by rw [hℓ]; norm_num)
  have c8 := mw_le (hR t.memory) cellTabs_small.main (k := 6) (by omega)
  have c9 := gLogR_le (hR t.memory) (mw cellTabs (replayDict t) t.memory 6)
  have c11 := op_shl_one_le_word (k := guestProgram.logSize) (by omega)
  have c12 := Ext.op_le_word (o := .multiply) (a := 16) (b := 2 ^ guestProgram.logSize)
    (by norm_num) (by rw [hℓ]; norm_num)
  have hDec : (decodeSitesD Dict.empty (discreteLogWith discreteLogTables) guestProgram t.memory
      t.stepCount).2 = End.decode t.memory := by
    rw [decodeSitesD_snd]
    exact decodeSites_eq (fresh_empty tagLanes) (fresh_empty tagEntries)
      Fast.discreteLog_discreteLogSpec hv hl
  have ho := LeanVM.Guest.End.encode_decode_length_le hD hv hl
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
  rw [hr] at hDec
  simp only [] at hDec ⊢
  rw [hDec]
  unfold decConst readersConst readersWord at *
  link_norm
  omega

end

end LeanVM.Ram.Price.Dec
