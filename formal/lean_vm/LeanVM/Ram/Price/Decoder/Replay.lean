module

public import LeanVM.Ram.Price.Decoder.Key
public import LeanVM.Ram.Price.Decoder.Pre
public import LeanVM.Cost.Bounds.Decoder.PcTable
public import LeanVM.Cost.Bounds.Decoder.GuestTablesBounds

/-!
# The fast decoder's prices: the tables and the unchecked replay

The models of `Guest/DecodeR/Decode.lean`'s replay, the dictionary the RAM's (`Ram.Dict`):

* **the pc table**: at most one function at a pc (`pcTable_getD_length_le_one`: the guest's entry
  pcs increase), so a pc's word is at most `nFns` (`le_of_unpackFns`) and its read and unpacking
  cost `341` (`unpackFns.priceModel_le`); its fill (`fillPcs`) `13847` a function, the entry's
  power `g^e` by squaring;
* **a step** (`stepR`): the fetch, then a `JUMP`'s three reads or the next pc, `4913`;
* **a function filed** (`fileOne`): its key read and packed off the frame (`entryAddrR`,
  `141029`), the map's read, on a miss the precondition (`31669 + 8·Dl`) and the write:
  `174005 + 8·Dl` (`fileOne.priceModel_le`);
* **a state filed** (`fileR`): the pc table's read, at most one function: `175104 + 8·Dl`;
* **the replay of `n` steps** (`replayR`): `(180422 + 8·Dl)·n + 175311 + 8·Dl`
  (`replayR.priceModel_le`), on a dictionary holding the pc table (`PcsOK`).

`Dl` is the price of the fallback logarithm `dl₀` (`dlR`).
-/

namespace LeanVM.Guest.DecodeR

open LeanVM.Ram LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Located LeanVM.Extraction.Fast
open LeanVM.Machine (Op limbs)

@[expose] public section

/-! ## The pc table -/

set_option maxRecDepth 100000 in
/-- The guest's entry pcs are distinct: one function at most at a pc's code. -/
theorem countP_pcCode_le_one (k : ℕ) :
    (List.range nFns).countP (fun j ↦ decide (Cost.Bounds.pcCode j = k)) ≤ 1 := by
  have hlen : Cost.Decoder.guestEntriesList.length = nFns := rfl
  have hn : Cost.Decoder.guestEntriesList.Nodup :=
    (List.isChain_iff_pairwise.mp Cost.Bounds.guestEntriesList_chain).imp Nat.ne_of_lt
  by_cases h0 : ∃ j0 ∈ List.range nFns, Cost.Bounds.pcCode j0 = k
  · obtain ⟨j0, hj0, hk⟩ := h0
    have hmono : (List.range nFns).countP (fun j ↦ decide (Cost.Bounds.pcCode j = k)) ≤
        (List.range nFns).countP (fun j ↦ decide (Cost.Decoder.guestEntriesList.getD j 0 =
          Cost.Decoder.guestEntriesList.getD j0 0)) := by
      refine List.countP_mono_left fun j _ hj ↦ ?_
      rw [decide_eq_true_iff] at hj ⊢
      have hc : Cost.Bounds.pcCode j = Cost.Bounds.pcCode j0 := hj.trans hk.symm
      unfold Cost.Bounds.pcCode at hc
      have := gpow_injOn (show Cost.Decoder.guestEntries.getD j 0 ∈ Set.Iio (2 ^ 64 - 1) by
          have := Cost.Bounds.entry_lt j; simp only [Set.mem_Iio]; omega)
        (show Cost.Decoder.guestEntries.getD j0 0 ∈ Set.Iio (2 ^ 64 - 1) by
          have := Cost.Bounds.entry_lt j0; simp only [Set.mem_Iio]; omega)
        (laneCode_injective hc)
      rwa [Cost.Bounds.guestEntries_getD, Cost.Bounds.guestEntries_getD] at this
    have hcnt : (List.range nFns).countP (fun j ↦ decide (Cost.Decoder.guestEntriesList.getD j 0 =
        Cost.Decoder.guestEntriesList.getD j0 0)) =
        Cost.Decoder.guestEntriesList.count (Cost.Decoder.guestEntriesList.getD j0 0) := by
      rw [← hlen]; exact Cost.Bounds.range_countP_getD _ _
    have := List.nodup_iff_count_le_one.mp hn (Cost.Decoder.guestEntriesList.getD j0 0)
    omega
  · simp only [not_exists, not_and] at h0
    have : (List.range nFns).countP (fun j ↦ decide (Cost.Bounds.pcCode j = k)) = 0 :=
      List.countP_eq_zero.2 fun j hj ↦ by simpa using h0 j hj
    omega

/-- **The functions filed so far at a pc's code**: at most one, each below `j`. -/
theorem pcFold_getD_le {j : ℕ} (hj : j ≤ nFns) (k : ℕ) :
    (((List.range j).foldl Cost.Decoder.addEntry .empty).getD k []).length ≤ 1 ∧
      ∀ i ∈ ((List.range j).foldl Cost.Decoder.addEntry .empty).getD k [], i < j := by
  rw [Cost.Bounds.pcFold_getD, SortedMap.getD_empty, List.append_nil]
  refine ⟨?_, fun i hi ↦ ?_⟩
  · rw [List.length_reverse, ← List.countP_eq_length_filter]
    exact (List.range_sublist.2 hj).countP_le.trans (countP_pcCode_le_one k)
  · simp only [List.mem_reverse, List.mem_filter, List.mem_range] at hi
    exact hi.1

/-- **At most one function at a pc.** -/
theorem pcTable_getD_length_le_one (k : ℕ) : (pcTable.getD k []).length ≤ 1 := by
  rw [← Cost.Decoder.pcTableT_eq]
  exact (pcFold_getD_le le_rfl k).1

/-- A word unpacking to at most one function below `N` is at most `N`. -/
theorem le_of_unpackFns {v N : ℕ} (h1 : (unpackFns v).length ≤ 1)
    (h2 : ∀ j ∈ unpackFns v, j < N) : v ≤ N := by
  rw [unpackFns] at h1 h2
  split_ifs at h1 h2 with hv
  · omega
  · have hj := h2 _ List.mem_cons_self
    rw [List.length_cons] at h1
    have h0 : unpackFns (v / 2 ^ 64) = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [unpackFns] at h0
    split_ifs at h0 with hq
    · omega

/-- **`unpackFns v`**: the test, then the digit (`% 2^64`, `- 1`), the rest (`/ 2^64`) unpacked,
the cons. -/
def unpackFns.priceModel (v : ℕ) : ℕ :=
  if v = 0 then Glue.wide + Price.case + Price.ctor 0 + Price.body
  else Glue.wide + Price.case + 3 * Glue.wide + Price.call 1 +
    unpackFns.priceModel (v / 2 ^ 64) + Price.ctor 2 + Price.body
termination_by v
decreasing_by exact Nat.div_lt_self (by omega) (by norm_num)

/-- **A word below `2^64`: at most `341`.** -/
theorem unpackFns.priceModel_le {v : ℕ} (hv : v < 2 ^ 64) : unpackFns.priceModel v ≤ 341 := by
  rw [unpackFns.priceModel]
  split_ifs
  · simp only [Glue.values]; omega
  · rw [Nat.div_eq_of_lt hv, unpackFns.priceModel]
    simp only [↓reduceIte, Glue.values]; omega

/-- `pcKey l`: `tagKey 1` at a lane. -/
def pcKeyP : ℕ := Price.call 1 + Price.call 2 + 2 * Glue.wide + Price.body + Price.body

/-- **`fillPcs d j n`**: per function the test of `n` and its predecessor, its entry's power
`g^e` by squaring, its code's key, the read, the word with `j` pushed (`j + 1 + 2^64 · v`), the
write, the recursive call. -/
def fillPcs.priceModel : Dict → ℕ → ℕ → ℕ
  | _, _, 0 => Glue.caseNat 0 0 + Price.body
  | d, j, n + 1 =>
    let k := pcKey (laneCode (addressOfIndex (Cost.Decoder.guestEntries.getD j 0)))
    Glue.caseNat 0 (Price.arrGet + Price.call 1 +
      Cost.powSq.priceModel (Cost.Decoder.guestEntries.getD j 0) + Price.call 1 +
      laneCode.priceModel + pcKeyP + Price.letIn + Price.dictGet laneKeyMax + 3 * Glue.wide +
      Price.dictSet laneKeyMax + Glue.wide + Price.call 3 +
      fillPcs.priceModel (d.set k (j + 1 + 2 ^ 64 * d.get k)) (j + 1) n) + Price.body

/-- **The pc table's fill, `n` functions: `13847` a function.** (Its word read is at most
`nFns`, `le_of_unpackFns`, so its arithmetic is `Glue.wide`.) -/
theorem fillPcs.priceModel_le : ∀ (n j : ℕ) (d : Dict), fillPcs.priceModel d j n ≤ 13847 * n + 126
  | 0, _, _ => by simp only [fillPcs.priceModel, Glue.values]; omega
  | n + 1, j, d => by
    have h1 := Cost.powSq.priceModel_le 19 _ (Cost.Bounds.entry_lt j)
    have h2 := fillPcs.priceModel_le n (j + 1)
      (d.set (pcKey (laneCode (addressOfIndex (Cost.Decoder.guestEntries.getD j 0))))
        (j + 1 + 2 ^ 64 * d.get (pcKey (laneCode
          (addressOfIndex (Cost.Decoder.guestEntries.getD j 0))))))
    simp only [fillPcs.priceModel, powSq_values, laneCode.priceModel, pcKeyP, dict_laneKeyMax,
      Glue.values] at *
    omega

/-! ## The replay -/

/-- `r.next`: the pc's product by `g`, the record. -/
def _root_.LeanVM.Semantics.Registers.next.priceModel : ℕ :=
  2 * Price.field + Glue.kMul + Price.ctor 2 + Price.body

/-- **`stepR d prog L r`**: the fetch, then a `JUMP`'s three reads (the condition tested against
`0`, `d`'s and `f`'s limbs `0`, the registers) or the next pc, both paid. -/
def stepR.priceModel : ℕ :=
  Price.field + Price.call 3 + fetchR.priceModel + Price.letIn + 2 * Price.case +
    Price.fields 1 + Price.fields 3 +
    3 * (Price.field + Glue.kMul + Price.call 3 + rdR.priceModel + Glue.optGetD) + Glue.eEq +
    Price.case + 2 * Price.field + Price.ctor 2 + Price.call 1 + Registers.next.priceModel +
    Price.body

theorem stepR.priceModel_eq : stepR.priceModel = 4913 := by
  simp only [stepR.priceModel, Registers.next.priceModel, lanes_values, Glue.values]

/-- The entry map's key of function `j < nFns`, plus one: at most `139` limbs (`135` digits). -/
theorem limbs_entryAddrR_le (d : Dict) {κ : ℕ} (L : MemoryImage κ) (fp : K) {j : ℕ}
    (hj : j < nFns) : limbs (entryAddrR d L fp j + 1) ≤ 139 := by
  have ha := Cost.Bounds.argCount_le j
  have hr := Cost.Bounds.retCount_le j
  have hj' := nFns_lt
  unfold entryAddrR
  generalize Cost.Decoder.guestArgCounts.getD j 0 = na at *
  generalize Cost.Decoder.guestRetCounts.getD j 0 = nr at *
  have h0 : keyBase + j < keyBase ^ 2 := by
    have : keyBase * 2 ≤ keyBase * keyBase := Nat.mul_le_mul_left _ keyBase_pos
    rw [pow_two]; unfold keyBase at this ⊢; omega
  have hv1 := (packWordsR.priceModel_le d L na (fp * Parameters.g * Parameters.g)
    (keyBase + j) 2 h0 (by omega)).2
  generalize packWordsR d L (fp * Parameters.g * Parameters.g) na (keyBase + j) = p at *
  have hsep : p.1 * keyBase + keySep < keyBase ^ (2 + 2 * na + 1) :=
    push_lt (by unfold keySep keyBase; omega) hv1
  have hv2 := (packWordsR.priceModel_le d L nr p.2 (p.1 * keyBase + keySep)
    (2 + 2 * na + 1) hsep (by omega)).2
  have hP := keyBase_pow_le (show 2 + 2 * na + 1 + 2 * nr ≤ 192 by omega)
  have := mul256_lt (Nat.lt_of_lt_of_le hv2 hP)
  refine (Glue.limbs_le (m := 2 + 2 * na + 1 + 2 * nr + 3 + 1) (by omega) ?_).trans (by omega)
  dsimp only
  rw [tagKey_eq (by decide)]
  exact Nat.lt_of_le_of_lt (by unfold tagEntries; omega) this

theorem dict_entry_le (d : Dict) {κ : ℕ} (L : MemoryImage κ) (fp : K) {j : ℕ} (hj : j < nFns) :
    Price.dictGet (entryAddrR d L fp j) ≤ 436 ∧ Price.dictSet (entryAddrR d L fp j) ≤ 442 := by
  have := limbs_entryAddrR_le d L fp hj
  simp only [Price.dictGet, Price.dictSet, Price.dictCell, Glue.values, A]
  omega

/-- **`fileOne d dl₀ L Pw r j`**: the key, the read, its test (a word plus one, `Glue.wide`), on
a miss the precondition and the write of `laneCode fp + 1`, both paid. -/
noncomputable def fileOne.priceModel (Dl : ℕ) (d : Dict) {κ : ℕ} (L : MemoryImage κ)
    (r : Registers K) (j : ℕ) : ℕ :=
  Price.field + Price.call 4 + entryAddrR.priceModel d L r.fp j + Price.letIn +
    Price.dictGet (entryAddrR d L r.fp j) + Glue.wide + Price.case + Price.field + Price.call 6 +
    preR.priceModel Dl j + Price.case + Price.dictSet (entryAddrR d L r.fp j) + Price.field +
    Price.call 1 + laneCode.priceModel + Glue.wide + Price.body

/-- **A function filed: at most `174005 + 8·Dl`.** -/
theorem fileOne.priceModel_le (Dl : ℕ) (d : Dict) {κ : ℕ} (L : MemoryImage κ) (r : Registers K)
    {j : ℕ} (hj : j < nFns) : fileOne.priceModel Dl d L r j ≤ 174005 + 8 * Dl := by
  have h1 := entryAddrR.priceModel_le d L r.fp hj
  have h2 := dict_entry_le d L r.fp hj
  have h3 := preR.priceModel_le Dl j
  simp only [fileOne.priceModel, laneCode.priceModel, Glue.values]
  omega

/-- `fileFns`'s walk of the functions, the dictionary threaded. -/
noncomputable def fileFns.priceModel (Dl : ℕ) (dl₀ : K → Option ℕ) {κ : ℕ} (L : MemoryImage κ)
    (Pw : Array E) (r : Registers K) : List ℕ → Dict → ℕ
  | [], _ => Glue.listE
  | j :: js, d => Price.case + Price.fields 2 + Price.call 6 + fileOne.priceModel Dl d L r j +
      Price.call 6 + fileFns.priceModel Dl dl₀ L Pw r js (fileOne d dl₀ L Pw r j) + Price.body

/-- **`fileR d dl₀ L Pw r`**: `r.pc`'s code, its key in the pc table, the read, the functions
unpacked, filed. -/
noncomputable def fileR.priceModel (Dl : ℕ) (d : Dict) (dl₀ : K → Option ℕ) {κ : ℕ}
    (L : MemoryImage κ) (Pw : Array E) (r : Registers K) : ℕ :=
  Price.field + Price.call 1 + laneCode.priceModel + pcKeyP + Price.dictGet laneKeyMax +
    Price.call 1 + unpackFns.priceModel (d.get (pcKey (laneCode r.pc))) + Price.call 6 +
    fileFns.priceModel Dl dl₀ L Pw r (unpackFns (d.get (pcKey (laneCode r.pc)))) d + Price.body

/-- **A state filed, on a dictionary holding the pc table: at most `175104 + 8·Dl`.** -/
theorem fileR.priceModel_le (Dl : ℕ) {d : Dict} (hc : PcsOK d) (dl₀ : K → Option ℕ) {κ : ℕ}
    (L : MemoryImage κ) (Pw : Array E) (r : Registers K) :
    fileR.priceModel Dl d dl₀ L Pw r ≤ 175104 + 8 * Dl := by
  have hl : laneCode r.pc < 2 ^ 64 := UInt64.toNat_lt_size _
  have hu := hc _ hl
  have hlen := pcTable_getD_length_le_one (laneCode r.pc)
  have hlt : ∀ j ∈ pcTable.getD (laneCode r.pc) [], j < nFns := fun j hj ↦ (mem_pcTable.mp hj).1
  have hv := le_of_unpackFns (hu ▸ hlen) (hu ▸ hlt)
  have h1 := unpackFns.priceModel_le (show d.get (pcKey (laneCode r.pc)) < 2 ^ 64 by
    have := nFns_lt; omega)
  have hF : fileFns.priceModel Dl dl₀ L Pw r (pcTable.getD (laneCode r.pc) []) d ≤
      174323 + 8 * Dl := by
    generalize pcTable.getD (laneCode r.pc) [] = js at *
    rcases js with _ | ⟨a, _ | ⟨b, js⟩⟩
    · simp only [fileFns.priceModel, Glue.values]; omega
    · have := fileOne.priceModel_le Dl d L r (hlt a List.mem_cons_self)
      simp only [fileFns.priceModel, Glue.values]; omega
    · simp only [List.length_cons] at hlen; omega
  unfold fileR.priceModel
  rw [hu]
  simp only [laneCode.priceModel, pcKeyP, dict_laneKeyMax, Glue.values]
  omega

/-- **`replayR dl₀ prog L Pw n d r`**: per step the test of `n`, the state filed, the step, the
recursive call; the last state filed. -/
noncomputable def replayR.priceModel (Dl : ℕ) (dl₀ : K → Option ℕ) (prog : LeanIsaProgram)
    {κ : ℕ} (L : MemoryImage κ) (Pw : Array E) : ℕ → Dict → Registers K → ℕ
  | 0, d, r => Glue.caseNat (Price.call 5 + fileR.priceModel Dl d dl₀ L Pw r) 0 + Price.body
  | n + 1, d, r => Glue.caseNat 0 (Price.call 5 + fileR.priceModel Dl d dl₀ L Pw r +
      Price.letIn + Price.call 4 + stepR.priceModel + Price.call 7 +
      replayR.priceModel Dl dl₀ prog L Pw n (fileR d dl₀ L Pw r)
        (stepR (fileR d dl₀ L Pw r) prog L r)) + Price.body

/-- **The replay of `n` steps, on a dictionary holding the pc table: at most
`(180422 + 8·Dl)·n + 175311 + 8·Dl`.** -/
theorem replayR.priceModel_le (Dl : ℕ) (dl₀ : K → Option ℕ) (prog : LeanIsaProgram) {κ : ℕ}
    (L : MemoryImage κ) (Pw : Array E) : ∀ (n : ℕ) {d : Dict} (r : Registers K), PcsOK d →
      replayR.priceModel Dl dl₀ prog L Pw n d r ≤ (180422 + 8 * Dl) * n + (175311 + 8 * Dl)
  | 0, d, r, hc => by
    have := fileR.priceModel_le Dl hc dl₀ L Pw r
    simp only [replayR.priceModel, Glue.values]
    omega
  | n + 1, d, r, hc => by
    have := fileR.priceModel_le Dl hc dl₀ L Pw r
    have := replayR.priceModel_le Dl dl₀ prog L Pw n (stepR (fileR d dl₀ L Pw r) prog L r)
      (pcsOK_fileR dl₀ L Pw r hc)
    have : (180422 + 8 * Dl) * (n + 1) = (180422 + 8 * Dl) * n + (180422 + 8 * Dl) :=
      Nat.mul_add_one _ _
    simp only [replayR.priceModel, stepR.priceModel_eq, Glue.values]
    omega

end

end LeanVM.Guest.DecodeR
