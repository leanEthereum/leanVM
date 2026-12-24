module

public import ProverAsm.Contract.Bus.Equiv
public import ProverAsm.Witness.Commit

/-!
# The bus's statements mean what they say

- `leavesOf_exists`: three trees of depth `4`, nine leaves stored and the rest a run of the identity, meet the
  conditions that `gkr::prove_products_with`'s contract (`ProverAsm.Statement.Bus.X64.ProductsPre`) takes of the
  leaves together: `LeavesOf`, the first tree `log2Ceil` deep.
- `tables_exist`: six tables, one of height `2^4` with two columns and a product of them, meet the conditions that
  `table_sumcheck::prove`'s contract (`TablePre`) takes of the tables together, and their setup holds the model's
  facts (`setupOf_ok`), so the contract's transcript is the model's (`prove_spec`).
- `productsInto_pre`: one memory and one entry state on which `products_into`'s precondition
  (`ProductsIntoPre`) holds, a level of four scalars, `memcpy`'s GOT slot, its constants at their labels (`ProverAsm.Witness.Commit`'s
  labels put the runtime's functions at `0x401000` and every other Kraken.label! but a few at `0`; both of
  `products_into`'s constants hold the same bytes).

`ProverAsm.Witness.BusEntry` has entry states for `ProductsPre` and `TablePre` on these leaves and tables.
-/

@[expose] public section

namespace ProverAsm.Witness.Bus

open NativeRustcX64 LeanVM.Parameters LeanVM.Prover ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Contract.Bus
open ProverAsm.Witness.Commit XmssAsm.Witness

/-! ## Leaves -/

theorem mulPairsA_ones (n : Nat) : mulPairsA (Array.replicate n (1 : E)) = Array.replicate (n / 2) 1 := by
  apply Array.ext (by simp [mulPairsA])
  intro i h1 h2
  simp [mulPairsA]

/-- The sixteen leaves, all the identity. -/
def P16 : Array E := Array.replicate 16 1

theorem treeLayers_P16_two : (treeLayers 4 P16).getD 2 #[] = Array.replicate 4 1 := by
  simp [treeLayers, P16, mulPairsA_ones]

theorem treeLayers_P16_four : (treeLayers 4 P16).getD 4 #[] = Array.replicate 1 1 := by
  simp [treeLayers, P16, mulPairsA_ones]

theorem storesLevel_ones (k n : Nat) (h0 : 0 < k) (hk : k ≤ n) :
    StoresLevel (List.replicate k 1) (Array.replicate n 1) := by
  refine ⟨by simpa using h0, by simpa using hk, fun i hi ↦ ?_⟩
  simp only [Array.size_replicate] at hi
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, hi, List.getElem?_replicate]
  split <;> rfl

/-- Nine leaves stored of sixteen, the rest a run of the identity. -/
def leaves9 : LeafVecs := ⟨List.replicate 9 1, List.replicate 3 1, [1], [(9, 16)]⟩

/-- Nine leaves stored of the sixteen identities, the rest a run. -/
theorem leavesOf_P16 : LeavesOf P16 4 leaves9 := by
  refine ⟨by simp [P16], storesLevel_ones 9 16 (by decide) (by decide), fun _ ↦ ?_, fun _ ↦ ?_, by simp [leaves9],
    fun r hr ↦ ?_⟩
  · rw [treeLayers_P16_two]; exact storesLevel_ones 3 4 (by decide) (by decide)
  · rw [treeLayers_P16_four]; exact storesLevel_ones 1 1 (by decide) (by decide)
  · simp only [leaves9, List.mem_singleton] at hr
    subst hr
    refine ⟨by decide, fun p _ _ ↦ ?_⟩
    by_cases hp : p < 16 <;> simp [P16, Array.getD_eq_getD_getElem?, hp]

/-- **Three trees' leaves meet `prove_products_with`'s conditions together.** -/
theorem leavesOf_exists : ∃ (D : Nat) (P : Fin 3 → Array E) (l : Fin 3 → LeafVecs),
    (∀ t, LeavesOf (P t) D (l t)) ∧ D = LeanVM.log2Ceil (l 0).values.length :=
  ⟨4, fun _ ↦ P16, fun _ ↦ leaves9, fun _ ↦ leavesOf_P16, by decide⟩

/-! ## Tables -/

/-- A table of sixteen rows, two columns of zeros, summand `col₀ + col₁ + col₀·col₁`. -/
def tall : TableInputData := ⟨4, [List.replicate 16 0, List.replicate 16 0], [1, 1], [(0, 1, 1)], 0⟩

/-- A table of one row, one column of zeros, summand its column. -/
def oneRow : TableInputData := ⟨0, [[0]], [1], [], 0⟩

/-- The six tables. -/
def six : List TableInputData := tall :: List.replicate 5 oneRow

/-- The six tables' shapes, as `TablePre` takes them. -/
theorem six_shape : ∀ t ∈ six, t.tau ≤ 61 ∧ t.coeffs.length = t.cols.length ∧
    (∀ c ∈ t.cols, c.length = 2 ^ t.tau) ∧ ∀ p ∈ t.prods, p.1 < t.coeffs.length ∧ p.2.1 < t.coeffs.length := by
  intro t ht
  simp only [six, List.mem_cons, List.mem_replicate] at ht
  rcases ht with rfl | ⟨-, rfl⟩
  · refine ⟨by decide, rfl, ?_, ?_⟩ <;> simp [tall]
  · refine ⟨by decide, rfl, ?_, ?_⟩ <;> simp [oneRow]

/-- A point of four coordinates. -/
def zeta4 : List E := List.replicate 4 0

theorem six_n : (six.map (·.tau)).foldl max 0 ≤ zeta4.length := by
  simp [six, tall, oneRow, zeta4]

/-- **Six tables meet `table_sumcheck::prove`'s conditions together**, and their setup at a point of four
coordinates holds the model's facts. -/
theorem tables_exist : ∃ (ts : List TableInputData) (zeta : List E), ts.length = 6 ∧
    (∀ t ∈ ts, t.tau ≤ 61 ∧ t.coeffs.length = t.cols.length ∧ (∀ c ∈ t.cols, c.length = 2 ^ t.tau) ∧
      ∀ p ∈ t.prods, p.1 < t.coeffs.length ∧ p.2.1 < t.coeffs.length) ∧
    (ts.map (·.tau)).foldl max 0 ≤ zeta.length ∧ (setupOf zeta ts).Ok :=
  ⟨six, zeta4, rfl, six_shape, six_n,
    (setupOf_ok _ six rfl (fun t ht ↦ ⟨(six_shape t ht).2.2.1, (six_shape t ht).2.2.2⟩) six_n).1⟩

/-! ## `products_into` -/

/-- A level of four scalars. -/
def cur4 : List E := List.replicate 4 0

/-- The constant at `0` (its label's address), `memcpy`'s GOT slot at `40` (the labels' slot of the sixth of
`runtimeSyms`) holding its label, the level at `0x2000`, the output at `0x3000`, the stack's return address at
`0x10000`. -/
def entsPi : List Ent := [
  (0, 32, reduceNibbles ++ reduceNibbles),
  (40, 8, Int.toBytes 8 (Kraken.label! "memcpy").toBitVec.toInt),
  (0x2000, 96, cur4.flatMap E.toBytes),
  (0x3000, 24, List.replicate 24 0),
  (0x10000, 8, List.replicate 8 0)]

theorem entsPi_len : ∀ e ∈ entsPi, e.2.2.length = e.2.1 := by decide

theorem entsPi_lay : LayOk (entsPi.map fun e ↦ (e.1, e.2.1)) := by decide

/-- The memory. -/
def dmPi : DataMem := storeAll {} entsPi

theorem holdPi (i : Nat) (h : i < entsPi.length) : HoldsAt dmPi entsPi[i].1 entsPi[i].2.2 :=
  holdsAt_storeAll entsPi {} entsPi_len entsPi_lay _ (List.getElem_mem h)

/-- The entry state. -/
def sPi : MachineData :=
  { regs := { rsp := 0x10000, rdi := 0x2000, rsi := 4, rdx := 0x3000, rcx := 1 }, dmem := dmPi }

theorem gotPi : gotAddr "memcpy" = 40#64 := by decide

/-- **`products_into`'s precondition holds** on a level of four scalars, `memcpy`'s GOT slot apart from it. -/
theorem productsInto_pre : ProductsIntoPre 0 cur4 sPi := by
  refine ⟨rfl, ⟨Nat.zero_le _, by decide, ?_⟩, ⟨fun t ht ↦ ?_, ?_⟩, rfl,
    ⟨by unfold NoWrap; decide, holdPi 2 (by decide)⟩, rfl, mapped_of (holdPi 3 (by decide)) 24 (by decide),
    by unfold OffStack NoWrap Apart; decide, by unfold OffStack NoWrap Apart; decide, by unfold Apart; decide,
    ⟨fun l hl ↦ ?_, List.pairwise_singleton _ _⟩, by decide⟩
  · exact mapped_of (holdPi 4 (by decide)) 8 (by decide)
  · simp only [productsIntoRodata, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;>
      exact ⟨⟨holdPi 0 (by decide), by decide⟩, mapped_of (holdPi 0 (by decide)) _ (by decide),
        by unfold NoWrap; decide, by unfold Apart; decide⟩
  · exact regionsApart_of _ _ (by decide)
  · simp only [List.mem_singleton] at hl
    subst hl
    rw [gotPi]
    exact ⟨holdPi 1 (by decide), by unfold NoWrap; decide, by unfold Apart; decide,
      fun a ha ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl <;>
        (unfold Apart; decide)⟩

end ProverAsm.Witness.Bus

end
