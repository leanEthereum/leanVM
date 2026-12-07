module

import LeanVM.Ram.Price.Extractor.LinkAsmRunner
public import LeanVM.Ram.Decoder.CompiledTables
public import LeanVM.Ram.Price.Kit
import LeanVM.Ram.Price.Decoder.LinkLanes
import LeanVM.Ram.Price.Decoder.Replay
import LeanVM.Ram.Price.Decoder.LinkKit
import LeanVM.Ram.Price.Extractor.LinkKit

/-!
# The decoder compiled: the tables

* **the pc table's fill** (`fillPcs_c0_le`): `14900` a function, each function's word read at most
  `nFns` as filled so far (`PcsUpTo`: at most one function at a pc);
* **the tables** (`tablesRC_le`): the lane table of `2^max(κ, ℓ)` powers (`698` a power,
  `powTableD_price_le`) and the pc table;
* the powers table (`genPows_c0_le`): `34` squarings and `128` products.
-/

namespace LeanVM.Ram.Price.Dec

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Price.Ext LeanVM.Ram.Decoder LeanVM.Ram.Auto
open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR LeanVM.Guest.Located

@[expose] public section

theorem pow_max_le (a b : ℕ) : 2 ^ max a b ≤ 2 ^ a + 2 ^ b := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; exact Nat.le_add_left _ _
  · rw [max_eq_left h]; exact Nat.le_add_right _ _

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
    op .multiply (2 ^ 64) v ≤ LeanVM.Ram.Glue.wide := by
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
