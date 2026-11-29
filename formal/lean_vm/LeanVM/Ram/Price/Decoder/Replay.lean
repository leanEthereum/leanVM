module

public import LeanVM.Ram.Price.Decoder.Key
public import LeanVM.Ram.Price.Decoder.Pre
public import LeanVM.Ram.Price.Decoder.Search
public import LeanVM.Guest.DecodeR.Decode
public import LeanVM.Cost.Bounds.Decoder.EntryTable
public import LeanVM.Cost.Decoder.GuestTablesCheck

/-!
# The fast decoder's prices: the unchecked replay

The models of `Guest/DecodeR/Decode.lean`'s replay, with the dictionary the RAM's (`Ram.Dict`):

* **a step** (`stepR`): the fetch, then a `JUMP`'s three reads or the next pc, `5145`
  (`stepR.priceModel_eq`);
* **an entry's key** (`entryKey`, `Located/ReplayFast.lean`): function `j`'s at most `56`
  arguments and `10` returns read off the frame, each word `fp·g^o` with `g^o` by squaring, their
  key: `477094` (`entryKey.priceModel_le`);
* **a function filed** (`fileOne`, `fileR`'s step): its key, the map's read, on a miss the
  precondition and the write (`Pre.lean`, `Key.lean`): `771442 + 8·Dl`
  (`fileOne.priceModel_le`);
* **a state filed** (`fileR`): the pc table's lookup (`Search.lean`), at most two functions:
  `1678093 + 16·Dl` (`fileR.priceModel_le`);
* **the replay of `n` steps** (`replayR`): `(1683643 + 16·Dl)·n + 1678300 + 16·Dl`
  (`replayR.priceModel_le`).

`Dl` is the price of the fallback logarithm `dl₀` (`dlR`).
-/

namespace LeanVM.Guest.Located

open LeanVM.Ram LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core

@[expose] public section

/-- **`wordWith rd fp o`**, the reader applied at price `pr`: `g^o` by squaring, the product, the
read, the default. -/
def wordWith.priceModel (pr o : ℕ) : ℕ :=
  Price.call 2 + Cost.powSq.priceModel o + Glue.kMul + pr + Glue.optGetD + Price.body

/-- **`wordsWith rd fp o n`**: `List.range n`, then `wordWith` at each `o + i` (a closure of
`rd`, `fp`, `o`). -/
def wordsWith.priceModel (pr o n : ℕ) : ℕ :=
  Price.call 1 + rangeP n + Price.closure 3 + Price.call 2 +
    listP Glue.mapS Glue.listE (fun i ↦ Price.capture 3 + Glue.wide + Price.call 3 +
      wordWith.priceModel pr (o + i) + Price.body) (List.range n) + Price.body

/-- `wordCode x`: both limbs' lanes, the pair. -/
def wordCode.priceModel : ℕ :=
  2 * (Price.field + Price.call 1 + laneCode.priceModel) + Price.ctor 2 + Price.body

/-- **`callKey j args rets`**, of `na` arguments and `nr` returns: both lists' codes
(`List.map wordCode`), the triple. -/
def callKey.priceModel (na nr : ℕ) : ℕ :=
  (wordCode.priceModel + Glue.mapS) * (na + nr) + 2 * Glue.listE +
    2 * (Price.closure 0 + Price.call 2) + 2 * Price.ctor 2 + Price.body

/-- **`entryKey rd r j`**: function `j`'s counts (`glob.sig j`), its arguments' and returns'
words read off the frame, their key. -/
noncomputable def entryKey.priceModel (pr j : ℕ) : ℕ :=
  3 * Glue.tab + 2 * Price.field + Glue.wide + 2 * Price.call 4 +
    wordsWith.priceModel pr 2 (glob.sig j).nargs +
    wordsWith.priceModel pr (2 + (glob.sig j).nargs) (glob.sig j).nret + Price.call 3 +
    callKey.priceModel (glob.sig j).nargs (glob.sig j).nret + Price.body

theorem callKey.priceModel_eq (na nr : ℕ) : callKey.priceModel na nr = 437 * (na + nr) + 337 := by
  simp only [callKey.priceModel, wordCode.priceModel, laneCode.priceModel, Glue.values]

/-- **`n` words from offset `o`, `o + n ≤ 2^7`, at the reader `rdR d L`**: `6764` a word. -/
theorem wordsWith.priceModel_le {o n : ℕ} (h : o + n ≤ 2 ^ 7) :
    wordsWith.priceModel DecodeR.rdApp o n ≤ 6764 * n + 409 := by
  have hl := listP_le (s := Glue.mapS) (e := Glue.listE) (c := 6333) (l := List.range n)
    (pf := fun i ↦ Price.capture 3 + Glue.wide + Price.call 3 +
      wordWith.priceModel DecodeR.rdApp (o + i) + Price.body)
    fun i hi ↦ by
      have := Cost.powSq.priceModel_le_seven (n := o + i) (by rw [List.mem_range] at hi; omega)
      simp only [wordWith.priceModel, DecodeR.app_values, Glue.values]
      omega
  rw [List.length_range] at hl
  simp only [wordsWith.priceModel, rangeP_eq, Glue.values] at hl ⊢
  omega

/-- The guest's functions have at most `56` arguments and `10` return words. -/
theorem sig_counts_le {j : ℕ} (hj : j < nFns) :
    (glob.sig j).nargs ≤ 56 ∧ (glob.sig j).nret ≤ 10 := by
  rw [← Cost.Decoder.guestArgCounts_eq j hj, ← Cost.Decoder.guestRetCounts_eq j hj]
  exact ⟨Cost.Bounds.argCount_le j, Cost.Bounds.retCount_le j⟩

/-- **An entry's key, at the reader `rdR d L`: at most `477094`.** -/
theorem entryKey.priceModel_le {j : ℕ} (hj : j < nFns) :
    entryKey.priceModel DecodeR.rdApp j ≤ 477094 := by
  obtain ⟨ha, hr⟩ := sig_counts_le hj
  have h1 := wordsWith.priceModel_le (o := 2) (n := (glob.sig j).nargs) (by omega)
  have h2 := wordsWith.priceModel_le (o := 2 + (glob.sig j).nargs) (n := (glob.sig j).nret)
    (by omega)
  simp only [entryKey.priceModel, callKey.priceModel_eq, Glue.values]
  omega

/-- An entry's key has function `j`'s counts of words. -/
theorem entryKey_lengths (rd : Reader) (r : Registers K) (j : ℕ) :
    (entryKey rd r j).2.1.length = (glob.sig j).nargs ∧
      (entryKey rd r j).2.2.length = (glob.sig j).nret := by
  simp [entryKey, callKey, wordsWith]

end

end LeanVM.Guest.Located

namespace LeanVM.Semantics

open LeanVM.Ram

@[expose] public section

/-- `r.next`: the pc's product by `g`, the record. -/
def Registers.next.priceModel : ℕ := 2 * Price.field + Glue.kMul + Price.ctor 2 + Price.body

end

end LeanVM.Semantics

namespace LeanVM.Guest.DecodeR

open LeanVM.Ram LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Located

@[expose] public section

/-- **`stepR d prog L r`**: the fetch, then a `JUMP`'s three reads (the condition tested against
`0`, `d`'s and `f`'s limbs `0`, the registers) or the next pc, both paid. -/
def stepR.priceModel : ℕ :=
  Price.field + Price.call 3 + fetchR.priceModel + Price.letIn + 2 * Price.case +
    Price.fields 1 + Price.fields 3 +
    3 * (Price.field + Glue.kMul + Price.call 3 + rdR.priceModel + Glue.optGetD) + Glue.eEq +
    Price.case + 2 * Price.field + Price.ctor 2 + Price.call 1 + Registers.next.priceModel +
    Price.body

theorem stepR.priceModel_eq : stepR.priceModel = 5145 := by
  simp only [stepR.priceModel, Registers.next.priceModel, lanes_values, Glue.values]

/-- `fileR`'s step: function `j` filed at state `r`, on the dictionary `d`. -/
noncomputable def fileOne (dl₀ : K → Option ℕ) {κ : ℕ} (L : MemoryImage κ) (r : Registers K)
    (d : Dict) (j : ℕ) : Dict :=
  let k := entryKey (rdR d L) r j
  if (emGet d k).isSome then d else if preR dl₀ d L j r.fp then emSet d k r.fp else d

theorem fileR_eq (dl₀ : K → Option ℕ) {κ : ℕ} (L : MemoryImage κ) (d : Dict) (r : Registers K) :
    fileR dl₀ L d r = (pcTable.getD (laneCode r.pc) []).foldl (fileOne dl₀ L r) d := rfl

/-- **`fileR`'s step at `j`**: the key (the reader a closure), the map's read, `isSome`, on a
miss the precondition and the write, both paid. -/
noncomputable def fileOne.priceModel (Dl : ℕ) {κ : ℕ} (L : MemoryImage κ) (r : Registers K)
    (d : Dict) (j : ℕ) : ℕ :=
  Price.capture 3 + Price.closure 3 + Price.call 3 + entryKey.priceModel rdApp j + Price.letIn +
    Price.call 2 + emGet.priceModel (entryKey (rdR d L) r j) +
    (Price.call 1 + Price.case + Price.fields 1 + Price.body) + Price.case + Price.call 6 +
    Price.field + preR.priceModel Dl j + Price.case + Price.call 3 + Price.field +
    emSet.priceModel (entryKey (rdR d L) r j) + Price.body

/-- **A function filed: at most `771442 + 8·Dl`.** -/
theorem fileOne.priceModel_le (Dl : ℕ) {κ : ℕ} (L : MemoryImage κ) (r : Registers K) (d : Dict)
    {j : ℕ} (hj : j < nFns) : fileOne.priceModel Dl L r d j ≤ 771442 + 8 * Dl := by
  have hk := keyOk_callKey (hj.trans nFns_lt) (wordsWith (rdR d L) r.fp 2 (glob.sig j).nargs)
    (wordsWith (rdR d L) r.fp (2 + (glob.sig j).nargs) (glob.sig j).nret)
  have hk' : KeyOk (entryKey (rdR d L) r j) := hk
  obtain ⟨hla, hlr⟩ := entryKey_lengths (rdR d L) r j
  obtain ⟨ha, hr⟩ := sig_counts_le hj
  have hw : (entryKey (rdR d L) r j).2.1.length + (entryKey (rdR d L) r j).2.2.length ≤ 66 := by
    omega
  have h1 := emGet.priceModel_le hk' (by omega)
  have h2 := emSet.priceModel_le hk' (by omega)
  have h3 := entryKey.priceModel_le hj
  have h4 := preR.priceModel_le Dl j
  generalize (entryKey (rdR d L) r j).2.1.length + (entryKey (rdR d L) r j).2.2.length = w at *
  have hsq : w * w ≤ 66 * 66 := Nat.mul_le_mul hw hw
  simp only [fileOne.priceModel, Glue.values]
  omega

/-- `fileR`'s walk of the functions entered at `r.pc` (`List.foldl`), the dictionary
threaded. -/
noncomputable def fileR.foldP (Dl : ℕ) (dl₀ : K → Option ℕ) {κ : ℕ} (L : MemoryImage κ)
    (r : Registers K) : List ℕ → Dict → ℕ
  | [], _ => Glue.listE
  | j :: js, d =>
    fileOne.priceModel Dl L r d j + Glue.foldS + fileR.foldP Dl dl₀ L r js (fileOne dl₀ L r d j)

/-- **`fileR dl₀ L d r`**: the functions entered at `r.pc` (`pcTable`), each filed
(`List.foldl`, a closure of `dl₀`, `L`, `r`). -/
noncomputable def fileR.priceModel (Dl : ℕ) (dl₀ : K → Option ℕ) {κ : ℕ} (L : MemoryImage κ)
    (d : Dict) (r : Registers K) : ℕ :=
  Price.field + Price.call 1 + laneCode.priceModel + pcGet.priceModel + Price.closure 3 +
    Price.call 3 + fileR.foldP Dl dl₀ L r (pcTable.getD (laneCode r.pc) []) d + Price.body

/-- **A state filed: at most `1678093 + 16·Dl`.** -/
theorem fileR.priceModel_le (Dl : ℕ) (dl₀ : K → Option ℕ) {κ : ℕ} (L : MemoryImage κ)
    (d : Dict) (r : Registers K) : fileR.priceModel Dl dl₀ L d r ≤ 1678093 + 16 * Dl := by
  have hlen := pcTable_getD_length (laneCode r.pc)
  have hlt : ∀ j ∈ pcTable.getD (laneCode r.pc) [], j < nFns := fun j hj ↦ (mem_pcTable.mp hj).1
  have hP := pcGet.priceModel_le
  have hF : fileR.foldP Dl dl₀ L r (pcTable.getD (laneCode r.pc) []) d ≤ 1543358 + 16 * Dl := by
    generalize pcTable.getD (laneCode r.pc) [] = js at *
    rcases js with _ | ⟨a, _ | ⟨b, _ | ⟨c, js⟩⟩⟩
    · simp only [fileR.foldP, Glue.values]; omega
    · have := fileOne.priceModel_le Dl L r d (hlt a List.mem_cons_self)
      simp only [fileR.foldP, Glue.values]; omega
    · have := fileOne.priceModel_le Dl L r d (hlt a List.mem_cons_self)
      have := fileOne.priceModel_le Dl L r (fileOne dl₀ L r d a)
        (hlt b (List.mem_cons_of_mem _ List.mem_cons_self))
      simp only [fileR.foldP, Glue.values]; omega
    · simp only [List.length_cons] at hlen; omega
  simp only [fileR.priceModel, laneCode.priceModel, Glue.values]
  omega

/-- **`replayR dl₀ prog L n d r`**: per step the test of `n`, the state filed, the step, the
recursive call; the last state filed. -/
noncomputable def replayR.priceModel (Dl : ℕ) (dl₀ : K → Option ℕ) (prog : LeanIsaProgram)
    {κ : ℕ} (L : MemoryImage κ) : ℕ → Dict → Registers K → ℕ
  | 0, d, r => Glue.caseNat (Price.call 5 + fileR.priceModel Dl dl₀ L d r) 0 + Price.body
  | n + 1, d, r => Glue.caseNat 0 (Price.call 5 + fileR.priceModel Dl dl₀ L d r + Price.letIn +
      Price.call 5 + stepR.priceModel + Price.call 7 +
      replayR.priceModel Dl dl₀ prog L n (fileR dl₀ L d r) (stepR (fileR dl₀ L d r) prog L r)) +
      Price.body

/-- **The replay of `n` steps: at most `(1683643 + 16·Dl)·n + 1678300 + 16·Dl`.** -/
theorem replayR.priceModel_le (Dl : ℕ) (dl₀ : K → Option ℕ) (prog : LeanIsaProgram) {κ : ℕ}
    (L : MemoryImage κ) : ∀ (n : ℕ) (d : Dict) (r : Registers K),
      replayR.priceModel Dl dl₀ prog L n d r ≤
        (1683643 + 16 * Dl) * n + (1678300 + 16 * Dl)
  | 0, d, r => by
    have := fileR.priceModel_le Dl dl₀ L d r
    simp only [replayR.priceModel, Glue.values]
    omega
  | n + 1, d, r => by
    have := fileR.priceModel_le Dl dl₀ L d r
    have := replayR.priceModel_le Dl dl₀ prog L n (fileR dl₀ L d r)
      (stepR (fileR dl₀ L d r) prog L r)
    have : (1683643 + 16 * Dl) * (n + 1) = (1683643 + 16 * Dl) * n + (1683643 + 16 * Dl) :=
      Nat.mul_add_one _ _
    simp only [replayR.priceModel, stepR.priceModel_eq, Glue.values]
    omega

end

end LeanVM.Guest.DecodeR
