module

public import LeanVM.Ram.Price.Decoder.Lanes
public import LeanVM.Ram.Price.Decoder.PreShape
public import LeanVM.Guest.DecodeR.Decode

/-!
# The fast decoder's prices: the precondition's test

`preR d dl₀ L Pw fp j` (`Guest/DecodeR/Decode.lean`): function `j`'s entry of the preconditions'
table (`preTable`), its entry checks, bounds and memory bounds walked by recursion, each word read
at `fp · g^o` with `g^o` off the powers table `Pw` (`gpowAt`, `173` for `o < 128`), a bound's
logarithm off the lane table (`isPowBelowR`, `691 + Dl`, `Dl` the price of the fallback
logarithm `dl₀`).

With the deployed table's shape (`preTable_shape8`: at most one entry check, at most `8` bounds
and memory cells, offsets and exponents below `2^7`, logarithms' bounds at most `34`): an entry
check `2423`, a bound `2004 + Dl`, a memory bound `3335 + Dl`, the test **`31669 + 8·Dl`**
(`preR.priceModel_le`).
-/

namespace LeanVM.Guest.Fast

open LeanVM.Ram

@[expose] public section

/-- **`gpowAt Pw o`**: `o < 128`, then the table's entry at `34 + o` and its limb `0`, else `g^o`
by squaring. -/
def gpowAt.priceModel (o : ℕ) : ℕ :=
  Glue.wide + Price.case +
    (if o < smallPowBound then Glue.wide + Price.arrGet + Price.field
    else Cost.powSq.priceModel o) + Price.body

theorem gpowAt.priceModel_eq {o : ℕ} (ho : o < 128) : gpowAt.priceModel o = 173 := by
  simp only [gpowAt.priceModel, smallPowBound, ite_eq_left ho, Glue.values]

/-- **`symValAt Pw fp v`**: every arm paid, `g^e` read twice, `fp · g^e`, the words. -/
def symValAt.priceModel (v : Exec.Sym) : ℕ :=
  Price.case + Price.fields 1 + 2 * (Price.call 2 + gpowAt.priceModel (Cost.Bounds.symExp v)) +
    Glue.kMul + 3 * Price.ctor 2 + Price.body

/-- **`readIs o x`**: the `case`, the words compared. -/
def readIs.priceModel : ℕ := Price.case + Price.fields 1 + Glue.eEq + Price.body

end

end LeanVM.Guest.Fast

namespace LeanVM.Guest.DecodeR

open LeanVM.Ram LeanVM.Parameters LeanVM.Guest.Fast LeanVM.Cost.Bounds

@[expose] public section

/-- The lists function `j`'s precondition test walks: its entry of the table (`preTable`), none
when it has nothing to check. -/
noncomputable def preLists (j : ℕ) :
    List (ℕ × Exec.Sym) × List (ℕ × ℕ) × List (ℕ × ℕ × ℕ) :=
  match preTable.getD j none with
  | none => ([], [], [])
  | some t => (t.env, t.pre, t.mem)

/-- **The lists' shape** (`preTable_shape8`). -/
theorem preLists_shape (j : ℕ) :
    (preLists j).1.length ≤ 1 ∧ (preLists j).2.1.length + (preLists j).2.2.length ≤ 8 ∧
      (∀ p ∈ (preLists j).1, p.1 < 2 ^ 7 ∧ symExp p.2 < 2 ^ 7) ∧
      (∀ p ∈ (preLists j).2.1, p.1 < 2 ^ 7 ∧ p.2 ≤ 34) ∧
      (∀ m ∈ (preLists j).2.2, m.1 < 2 ^ 7 ∧ m.2.1 < 2 ^ 7 ∧ m.2.2 ≤ 34) := by
  unfold preLists
  split
  · simp
  · rename_i t ht
    have hmem : some t ∈ preTable.toList := by
      unfold Array.getD at ht
      split at ht
      · rw [← ht]; exact Array.getElem_mem_toList _
      · cases ht
    have hs := List.all_eq_true.mp preTable_shape8 (some t) hmem
    simp only [Option.all_some, preShape8, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true] at hs
    obtain ⟨⟨⟨⟨he, hpm⟩, hE⟩, hP⟩, hM⟩ := hs
    exact ⟨he, hpm, hE, hP, fun m hm ↦ ⟨(hM m hm).1.1, (hM m hm).1.2, (hM m hm).2⟩⟩

/-- **`isPowBelowR d dl₀ w n`**: `IsInK w`, the logarithm of its limb `0`, the comparison with a
bound below `2^127` (`Glue.wide`, whatever the logarithm). -/
def isPowBelowR.priceModel (Dl : ℕ) : ℕ :=
  Glue.isInK + Price.case + Price.field + Price.call 3 + dlR.priceModel Dl + Price.letIn +
    Price.case + Price.fields 1 + Glue.wide + Price.body

/-- An entry check `(o, v)`: the word at `fp · g^o` compared with `v`'s value. -/
def envOneP (p : ℕ × Exec.Sym) : ℕ :=
  2 * Price.field + Price.call 2 + gpowAt.priceModel p.1 + Glue.kMul + Price.call 3 +
    rdR.priceModel + Price.call 3 + symValAt.priceModel p.2 + Price.call 2 + readIs.priceModel

/-- A bound `(o, n)`: the word at `fp · g^o` a power below `g^n`. -/
def bndOneP (Dl : ℕ) (p : ℕ × ℕ) : ℕ :=
  2 * Price.field + Price.call 2 + gpowAt.priceModel p.1 + Glue.kMul + Price.call 3 +
    rdR.priceModel + Price.letIn + Price.case + Price.fields 1 + Price.call 4 +
    isPowBelowR.priceModel Dl

/-- A memory bound `(o, c, n)`: the address at `fp · g^o`, in `K`, then the word at its cell `c`
a power below `g^n`. -/
def memOneP (Dl : ℕ) (m : ℕ × ℕ × ℕ) : ℕ :=
  4 * Price.field + Price.call 2 + gpowAt.priceModel m.1 + Glue.kMul + Price.call 3 +
    rdR.priceModel + Price.letIn + Price.case + Price.fields 1 + Glue.isInK + Price.case +
    Price.field + Price.call 2 + gpowAt.priceModel m.2.1 + Glue.kMul + Price.call 3 +
    rdR.priceModel + Price.letIn + Price.case + Price.fields 1 + Price.call 4 +
    isPowBelowR.priceModel Dl

/-- **`preR d dl₀ L Pw fp j`**: `2 ≤ j`, `j < nFns`, the table's entry, then the three walks
(`envR`, `bndR`, `memR`), each element a step of the walk (`Glue.walk`). -/
noncomputable def preR.priceModel (Dl j : ℕ) : ℕ :=
  2 * Glue.wide + 2 * Price.case + Price.arrGet + Price.letIn + Price.case + Price.fields 1 +
    3 * Price.field + Price.call 5 + 2 * Price.call 6 +
    listP (Glue.walk 5) Glue.listE envOneP (preLists j).1 +
    listP (Glue.walk 6) Glue.listE (bndOneP Dl) (preLists j).2.1 +
    listP (Glue.walk 6) Glue.listE (memOneP Dl) (preLists j).2.2 + 2 * Price.case + Price.body

theorem isPowBelowR.priceModel_eq (Dl : ℕ) : isPowBelowR.priceModel Dl = 691 + Dl := by
  simp only [isPowBelowR.priceModel, lanes_values, Glue.values]; omega

/-- **The precondition's test: at most `31669 + 8·Dl`.** -/
theorem preR.priceModel_le (Dl j : ℕ) : preR.priceModel Dl j ≤ 31669 + 8 * Dl := by
  obtain ⟨he, hpm, hE, hP, hM⟩ := preLists_shape j
  have h1 := listP_le (s := Glue.walk 5) (e := Glue.listE) (pf := envOneP) (c := 2423)
    fun p hp ↦ by
      have := gpowAt.priceModel_eq (hE p hp).1
      have := gpowAt.priceModel_eq (hE p hp).2
      simp only [envOneP, symValAt.priceModel, readIs.priceModel, lanes_values, Glue.values]
      omega
  have h2 := listP_le (s := Glue.walk 6) (e := Glue.listE) (pf := bndOneP Dl) (c := 2004 + Dl)
    fun p hp ↦ by
      have := gpowAt.priceModel_eq (hP p hp).1
      simp only [bndOneP, isPowBelowR.priceModel_eq, lanes_values, Glue.values]
      omega
  have h3 := listP_le (s := Glue.walk 6) (e := Glue.listE) (pf := memOneP Dl) (c := 3335 + Dl)
    fun m hm ↦ by
      have := gpowAt.priceModel_eq (hM m hm).1
      have := gpowAt.priceModel_eq (hM m hm).2.1
      simp only [memOneP, isPowBelowR.priceModel_eq, lanes_values, Glue.values]
      omega
  generalize (preLists j).2.1.length = np at *
  generalize (preLists j).2.2.length = nm at *
  have h4 : (2004 + Dl + Glue.walk 6) * np ≤ (3335 + Dl + Glue.walk 6) * np :=
    Nat.mul_le_mul_right np (by omega)
  have h4' : (3335 + Dl + Glue.walk 6) * np + (3335 + Dl + Glue.walk 6) * nm ≤
      (3335 + Dl + Glue.walk 6) * 8 := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hpm
  have h5 : (2423 + Glue.walk 5) * (preLists j).1.length ≤ (2423 + Glue.walk 5) * 1 :=
    Nat.mul_le_mul_left _ he
  unfold preR.priceModel
  simp only [Glue.values] at *
  omega

end

end LeanVM.Guest.DecodeR
