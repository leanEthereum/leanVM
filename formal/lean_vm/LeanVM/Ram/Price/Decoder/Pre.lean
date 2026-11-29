module

public import LeanVM.Ram.Price.Decoder.Lanes
public import LeanVM.Ram.Price.Decoder.PreShape

/-!
# The fast decoder's prices: the precondition's test

`preR dl₀ d L j fp` is `preTestWith (dlR d dl₀) (rdR d L) j fp`, whose entry environment's test
walks a trie (`envTest`, `envOf`). It is priced here in its table form (`preTestWith_eq_preTable`,
`Fast/PreTest.lean`): function `j`'s entry of `preTable` (`preLists`), its entry checks, bounds
and memory bounds each through the reader `rdR d L` and the logarithm `dlR d dl₀`, the offsets'
powers `g^o` by squaring (as `wordWith`). The compiled `preR` is to take that form.

With the deployed table's shape (`preTable_shape8`: at most one entry check, at most `8` bounds
and memory cells, offsets and exponents below `2^7`): a read at `fp·g^o` `5997`
(`readAt.priceModel_le`), an entry check `11694`, a bound `6944 + Dl`, a memory bound
`13087 + Dl`, the test **`119445 + 8·Dl`** (`preR.priceModel_le`), `Dl` the price of the
fallback logarithm `dl₀`.
-/

namespace LeanVM.Guest.DecodeR

open LeanVM.Ram LeanVM.Parameters LeanVM.Guest.Fast LeanVM.Guest.Exec LeanVM.Cost.Bounds

@[expose] public section

/-- The lists function `j`'s precondition test walks: its entry of the table (`preTable`), none
when it has nothing to check. -/
noncomputable def preLists (j : ℕ) : List (ℕ × Sym) × List (ℕ × ℕ) × List (ℕ × ℕ × ℕ) :=
  match preTable.getD j none with
  | none => ([], [], [])
  | some t => (t.env, t.pre, t.mem)

/-- **The lists' shape** (`preTable_shape8`). -/
theorem preLists_shape (j : ℕ) :
    (preLists j).1.length ≤ 1 ∧ (preLists j).2.1.length + (preLists j).2.2.length ≤ 8 ∧
      (∀ p ∈ (preLists j).1, p.1 < 2 ^ 7 ∧ symExp p.2 < 2 ^ 7) ∧
      (∀ p ∈ (preLists j).2.1, p.1 < 2 ^ 7) ∧
      (∀ m ∈ (preLists j).2.2, m.1 < 2 ^ 7 ∧ m.2.1 < 2 ^ 7) := by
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
    exact ⟨he, hpm, hE, hP, hM⟩

/-- **The word at `fp · g^o` read**: the power `g^o` by squaring (`addressOfIndex`,
`pow_eq_powSq`), the product, the reader applied. -/
def readAt.priceModel (o : ℕ) : ℕ := Price.call 2 + Cost.powSq.priceModel o + Glue.kMul + rdApp

theorem readAt.priceModel_le {o : ℕ} (ho : o < 2 ^ 7) : readAt.priceModel o ≤ 5997 := by
  have := Cost.powSq.priceModel_le_seven ho
  simp only [readAt.priceModel, app_values, Glue.values]
  omega

/-- **`isPowBelow dl w n`**: `IsInK w`, the logarithm of its limb `0` applied, the
comparison. -/
def isPowBelowP (Dl : ℕ) : ℕ :=
  Glue.isInK + Price.case + Price.field + dlApp Dl + Price.case + Price.fields 1 + Glue.wide +
    Price.body

/-- A known word's value (`Sym.val`), each arm paid: `g^e` by squaring, `fp · g^e`, the
word. -/
def symValP (v : Sym) : ℕ :=
  Price.case + Price.fields 1 + Price.call 2 + Cost.powSq.priceModel (symExp v) + Glue.kMul +
    Price.ctor 2 + Price.body

/-- An entry check `(o, v)`: the word at `fp · g^o` compared with `v`'s value (`envOne`). -/
def envOneP (p : ℕ × Sym) : ℕ :=
  Price.capture 3 + 2 * Price.field + readAt.priceModel p.1 + Price.call 2 + symValP p.2 +
    Price.case + Price.fields 1 + Glue.eEq + Price.body

/-- A bound `(o, n)`: the word at `fp · g^o` a power below `g^n` (`bndOne`). -/
def bndOneP (Dl : ℕ) (p : ℕ × ℕ) : ℕ :=
  Price.capture 4 + 2 * Price.field + readAt.priceModel p.1 + Price.case + Price.fields 1 +
    isPowBelowP Dl + Price.body

/-- A memory bound `(o, c, n)`: the address at `fp · g^o`, in `K`, then the word at its cell `c`
a power below `g^n` (`memOne`). -/
def memOneP (Dl : ℕ) (m : ℕ × ℕ × ℕ) : ℕ :=
  Price.capture 4 + 3 * Price.field + readAt.priceModel m.1 + Price.case + Price.fields 1 +
    Glue.isInK + Price.case + Price.field + readAt.priceModel m.2.1 + Price.case +
    Price.fields 1 + isPowBelowP Dl + Price.body

/-- **`preR dl₀ d L j fp`**, in its table form: the two closures, `2 ≤ j`, `j < nFns`, the
table's entry, then the three walks (`List.all`), each through a closure of the reader, the
frame and the logarithm. -/
noncomputable def preR.priceModel (Dl j : ℕ) : ℕ :=
  Price.closure 2 + Price.closure 3 + Price.call 4 + 2 * Glue.wide + 2 * Price.case + Glue.tab +
    Price.case + Price.fields 1 + 3 * (Price.field + Price.closure 4 + Price.call 2) +
    2 * Price.case + listP Glue.allS Glue.listE envOneP (preLists j).1 +
    listP Glue.allS Glue.listE (bndOneP Dl) (preLists j).2.1 +
    listP Glue.allS Glue.listE (memOneP Dl) (preLists j).2.2 + 2 * Price.body

/-- **The precondition's test: at most `119445 + 8·Dl`.** -/
theorem preR.priceModel_le (Dl j : ℕ) : preR.priceModel Dl j ≤ 119445 + 8 * Dl := by
  obtain ⟨he, hpm, hE, hP, hM⟩ := preLists_shape j
  have hpw : powSqEnd = 84 := powSq_values.2
  have h1 := listP_le (s := Glue.allS) (e := Glue.listE) (pf := envOneP) (c := 11694)
    fun p hp ↦ by
      have := readAt.priceModel_le (hE p hp).1
      have := Cost.powSq.priceModel_le_seven (hE p hp).2
      simp only [envOneP, symValP, Glue.values]
      omega
  have h2 := listP_le (s := Glue.allS) (e := Glue.listE) (pf := bndOneP Dl) (c := 6944 + Dl)
    fun p hp ↦ by
      have := readAt.priceModel_le (hP p hp)
      simp only [bndOneP, isPowBelowP, app_values, Glue.values]
      omega
  have h3 := listP_le (s := Glue.allS) (e := Glue.listE) (pf := memOneP Dl) (c := 13087 + Dl)
    fun m hm ↦ by
      have := readAt.priceModel_le (hM m hm).1
      have := readAt.priceModel_le (hM m hm).2
      simp only [memOneP, isPowBelowP, app_values, Glue.values]
      omega
  generalize (preLists j).2.1.length = np at *
  generalize (preLists j).2.2.length = nm at *
  have h4 : (6944 + Dl + Glue.allS) * np ≤ (13087 + Dl + Glue.allS) * np :=
    Nat.mul_le_mul_right np (by omega)
  have h4' : (13087 + Dl + Glue.allS) * np + (13087 + Dl + Glue.allS) * nm ≤
      (13087 + Dl + Glue.allS) * 8 := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hpm
  have h5 : (11694 + Glue.allS) * (preLists j).1.length ≤ (11694 + Glue.allS) * 1 :=
    Nat.mul_le_mul_left _ he
  unfold preR.priceModel
  simp only [Glue.values] at *
  omega

end

end LeanVM.Guest.DecodeR
