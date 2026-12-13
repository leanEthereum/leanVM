/-
  Zkvm.Piop.Keccak.SlotWeights

  The opening's slot rows in closed form: entry `z` of `keccakSlotRow` and of
  `keccakInputSliceWeights` is the sum over the slots of the slot table times a weight per slot
  and slice.
-/

module

public import Zkvm.Piop.Keccak.Multilinear
public import Isa.Semantics.Lemmas
public import Theory.Pcs.Scheme
public import Zkvm.EndToEnd.Claims
public import Zkvm.FiatShamir.RunWithHash
public import Zkvm.Piop.Keccak.Words
import Iop.ToMathlib.Finset

/-!
# The slot weights

The opening's weights on the `64` slices at the slot point are linear in the slot table `slots`
(the slot point's equality table):

* `keccakSlotRow logSteps claim first count slots` puts on slice `z` the sum over the slots `o` of
  `slots[o]` times `slotW … o z`, the weight of segment `o / 25 - first` at position
  `64·(o mod 25) + z` on the slots `25·first ≤ o < 25·(first + count)`, `0` elsewhere
  (`slotRow_getD`); `sum_slotW` reads a table of slices through those weights segment by segment.
* `keccakInputSliceWeights rho slots` puts on slice `z` the sum over the slots of `slots[o]` times
  `inW rho o z`, the weight its input-word windows give bit `z` of slot `o`
  (`inputSliceWeights_getD`).
-/

namespace LeanVM.Protocol.KeccakGkr

open LeanVM.Parameters LeanVM.Protocol.Verifier Iop LeanVM.Protocol.Compile Finset Common.Parameters

@[expose] public section

theorem qkeccakSlotBits_eq : qkeccakSlotBits = 6 := by decide

theorem mapRange_getD {α : Type} (f : ℕ → α) (d : α) {n i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]; rfl

/-- A finite sum commutes with a list's sum. -/
theorem sum_listSum_comm {α : Type} (s : Finset ℕ) (L : List α) (g : ℕ → α → E) :
    ∑ o ∈ s, (L.map (g o)).sum = (L.map fun a ↦ ∑ o ∈ s, g o a).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

/-! ## The claims' slot rows -/

/-- The weight a claim puts at slot `o`, slice `z`: segment `m` holds lane `ℓ` at slot
`25·(first + m) + ℓ`, for the first `count` segments. -/
def slotW (segments w : List E) (first count o z : ℕ) : E :=
  if 25 * first ≤ o ∧ o < 25 * (first + count) ∧ z < 64 then
    segments.getD (o / 25 - first) 0 * w.getD (64 * (o % 25) + z) 0 else 0

/-- A sum over the slots of a table zero off the segments' slots, segment by segment. -/
theorem sum_slots (first count : ℕ) (hfc : first + count ≤ 2) (f : ℕ → E)
    (hf : ∀ o, ¬ (25 * first ≤ o ∧ o < 25 * (first + count)) → f o = 0) :
    ∑ o ∈ range 64, f o = ∑ s ∈ range count, ∑ l ∈ range 25, f (25 * (first + s) + l) := by
  have e : range 64 = range (25 * first + (count * 25 + (64 - 25 * first - 25 * count))) := by
    congr 1; omega
  rw [e, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_mul count 25,
    Finset.sum_eq_zero (s := range (25 * first)) fun o ho ↦ hf _ (by
      have := Finset.mem_range.1 ho; omega),
    Finset.sum_eq_zero (s := range (64 - 25 * first - 25 * count)) fun o _ ↦ hf _ (by omega),
    zero_add, add_zero]
  exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun l _ ↦ by congr 1; ring

/-- **Reading through the slot weights**: a sum over the slots and slices weighed by `slotW` is a
sum over the segments and their lanes. -/
theorem sum_slotW (segments w : List E) (first count : ℕ) (hfc : first + count ≤ 2)
    (B : ℕ → ℕ → E) :
    ∑ o ∈ range 64, ∑ z ∈ range 64, slotW segments w first count o z * B o z =
      ∑ s ∈ range count, segments.getD s 0 * ∑ l ∈ range 25, ∑ z ∈ range 64,
        w.getD (64 * l + z) 0 * B (25 * (first + s) + l) z := by
  rw [sum_slots first count hfc _ fun o ho ↦ Finset.sum_eq_zero fun z _ ↦ by
    rw [slotW, ite_eq_right (fun h ↦ ho ⟨h.1, h.2.1⟩), zero_mul]]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs' := Finset.mem_range.1 hs
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl' := Finset.mem_range.1 hl
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hz' := Finset.mem_range.1 hz
  rw [slotW, ite_eq_left (by omega), show (25 * (first + s) + l) / 25 - first = s by omega,
    show (25 * (first + s) + l) % 25 = l by omega]
  ring

theorem sumE_flatMap_range (count : ℕ) (f : ℕ → ℕ → E) :
    sumE ((List.range count).flatMap fun s ↦ (List.range 25).map fun l ↦ f s l) =
      ∑ s ∈ range count, ∑ l ∈ range 25, f s l := by
  rw [sumE_eq_sum, List.flatMap_def, List.sum_flatten, List.map_map, ← sum_map_range]
  exact congrArg List.sum (List.map_congr_left fun s _ ↦ sum_map_range _ _)

/-- **`keccakSlotRow` in closed form**: entry `z` is the slot table weighed by `slotW`. -/
theorem slotRow_getD (logSteps : ℕ) (claim : KeccakClaim) (first count : ℕ)
    (hfc : first + count ≤ 2) (slots : List E) {z : ℕ} (hz : z < 64) :
    (keccakSlotRow logSteps claim first count slots).getD z 0 =
      ∑ o ∈ range 64, slots.getD o 0 *
        slotW (eqKernel (claim.point.drop (logSteps - 4))) claim.weights first count o z := by
  rw [keccakSlotRow, mapRange_getD _ _ hz, sumE_flatMap_range]
  have e := sum_slotW (eqKernel (claim.point.drop (logSteps - 4))) claim.weights first count hfc
    fun o z' ↦ if z' = z then slots.getD o 0 else 0
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_range, hz, ite_true] at e
  rw [Finset.sum_congr rfl fun o _ ↦ mul_comm _ _, e]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [array_getD_toArray]
  ring

/-! ## The input words' slot rows -/

/-- Every input word's window reads inside one slot of `q_keccak` and writes inside one word. -/
theorem inputWindows_fit : ∀ v < keccakInputWords, ∀ win ∈ inputWordWindows v,
    WinFits win ∧ win.slot < 64 := by
  decide +kernel

/-- The weight the input words, combined by `rho`, give bit `z` of slot `o`: bit `fromBit + t` of
a window on slot `o` weighs `rho_v·x^(toBit + t)`. -/
def inW (rho : List E) (o z : ℕ) : E :=
  ∑ v ∈ range keccakInputWords, ((inputWordWindows v).map fun win ↦
    if win.slot = o then ∑ t ∈ range win.len,
      (if win.fromBit + t = z then rho.getD v 0 * eOfNat (2 ^ (win.toBit + t)) else 0)
    else 0).sum

/-- `keccakInputSliceWeights` as its fold, stated of the function (the kernel then compares the
two bodies as terms, where an equation at an argument would evaluate the fold). -/
theorem keccakInputSliceWeights_eq : keccakInputSliceWeights = fun rho slots ↦
    ((List.range keccakInputWords).foldl (fun (acc : Array E) v ↦
      (inputWordWindows v).foldl (fun acc win ↦
        (List.range win.len).foldl (fun acc z ↦
          acc.modify (win.fromBit + z)
            (· + rho.getD v 0 * slots.getD win.slot 0 * eOfNat (2 ^ (win.toBit + z)))) acc) acc)
      (Array.replicate 64 0)).toList := rfl

/-- **The input words' slice weights against any table** `b` of the slices: each window's bits
read `b` at their slice. -/
theorem sum_inputSliceWeights (rho slots : List E) (b : ℕ → E) :
    ∑ j ∈ range 64, (keccakInputSliceWeights rho slots).getD j 0 * b j =
      ∑ v ∈ range keccakInputWords, ((inputWordWindows v).map fun win ↦
        ∑ t ∈ range win.len, rho.getD v 0 * slots.getD win.slot 0 *
          eOfNat (2 ^ (win.toBit + t)) * b (win.fromBit + t)).sum := by
  rw [keccakInputSliceWeights_eq, sum_toList_getD]
  refine (foldl_sum 64 b _ (fun v ↦ ((inputWordWindows v).map fun win ↦
    ∑ t ∈ range win.len, rho.getD v 0 * slots.getD win.slot 0 *
      eOfNat (2 ^ (win.toBit + t)) * b (win.fromBit + t)).sum) _ _ (by simp) ?_).2.trans ?_
  · intro v hv acc hs
    have hfit := inputWindows_fit v (List.mem_range.1 hv)
    exact foldl_sum 64 b _ _ _ _ hs fun win hwin acc hs ↦ by
      obtain ⟨⟨-, -, hfl, -⟩, -⟩ := hfit win hwin
      exact sum_run_fold _ acc hs _ _ hfl _
  · rw [Finset.sum_eq_zero fun j hj ↦ by simp [Array.getD_eq_getD_getElem?, Finset.mem_range.1 hj],
      zero_add, sum_map_range]

/-- **`keccakInputSliceWeights` in closed form**: entry `z` is the slot table weighed by `inW`. -/
theorem inputSliceWeights_getD (rho slots : List E) {z : ℕ} (hz : z < 64) :
    (keccakInputSliceWeights rho slots).getD z 0 =
      ∑ o ∈ range 64, slots.getD o 0 * inW rho o z := by
  have e := sum_inputSliceWeights rho slots fun j ↦ if j = z then 1 else 0
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_range, hz, ite_true] at e
  rw [e]
  simp only [inW, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hfit := inputWindows_fit v (Finset.mem_range.1 hv)
  simp only [← List.sum_map_mul_left]
  rw [sum_listSum_comm]
  refine congrArg List.sum (List.map_congr_left fun win hwin ↦ ?_)
  rw [Finset.sum_eq_single win.slot (fun o _ ho ↦ by rw [ite_eq_right (Ne.symm ho), mul_zero])
    (fun h ↦ absurd (Finset.mem_range.2 (hfit win hwin).2) h), ite_eq_left rfl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  split_ifs <;> ring

/-- **Reading through the input words' weights**: a sum over the slots and slices weighed by `inW`
is a sum over the input words' windows, bit `t` of a window reading its slot's slice
`fromBit + t`. -/
theorem sum_inW (rho : List E) (B : ℕ → ℕ → E) :
    ∑ o ∈ range 64, ∑ z ∈ range 64, inW rho o z * B o z =
      ∑ v ∈ range keccakInputWords, ((inputWordWindows v).map fun win ↦
        ∑ t ∈ range win.len, rho.getD v 0 * eOfNat (2 ^ (win.toBit + t)) *
          B win.slot (win.fromBit + t)).sum := by
  simp only [inW, Finset.sum_mul, ← List.sum_map_mul_right]
  rw [Finset.sum_congr rfl fun o _ ↦ Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hfit := inputWindows_fit v (Finset.mem_range.1 hv)
  rw [Finset.sum_congr rfl fun o _ ↦ sum_listSum_comm _ _ _, sum_listSum_comm]
  refine congrArg List.sum (List.map_congr_left fun win hwin ↦ ?_)
  obtain ⟨⟨-, -, hfl, -⟩, hsl⟩ := hfit win hwin
  rw [Finset.sum_eq_single win.slot (fun o _ ho ↦ Finset.sum_eq_zero fun z _ ↦ by
      rw [ite_eq_right (Ne.symm ho), zero_mul])
    (fun h ↦ absurd (Finset.mem_range.2 hsl) h)]
  simp only [ite_true, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht' := Finset.mem_range.1 ht
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_range,
    show win.fromBit + t < 64 by omega, ite_true]

end
end LeanVM.Protocol.KeccakGkr
