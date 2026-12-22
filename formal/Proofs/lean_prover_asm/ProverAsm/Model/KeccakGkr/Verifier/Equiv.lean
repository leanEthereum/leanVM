module

public import ProverAsm.Model.KeccakGkr.Verifier.Model
import ProverAsm.Heavy
import ProverAsm.Model.KeccakGkr.Open.StepSums
import Mathlib.Tactic.Ring
public meta import Spec.Verifier.Keccak
public meta import ProverAsm.Model.KeccakGkr.Verifier.Model

/-!
# The verifier crate's Keccak helpers are the statement's

* `along_eq`: `along` is `keccakAlong`;
* `layerPoint_eq`: `layer_point` is `keccakLayerPoint`;
* `outputWeights_eq`: `output_weights` is `keccakOutputWeights`;
* `inputSliceWeights_eq`: `input_slice_weights` is `keccakInputSliceWeights`, through
  `input_weights`'s equation `inputWeights_spec`.
-/

namespace ProverAsm.Model.KeccakGkr.Verifier

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr
open ProverAsm.Model.KeccakGkr ProverAsm.Model.KeccakGkr.Stage

@[expose] public section

/-- **`along` is `keccakAlong`.** -/
theorem along_eq (j k : Nat) : along j k = keccakAlong j k := rfl

theorem constants_eq : pointOffset = keccakPointOffset ∧ yInvR = yInv := by heavy_decide

/-- **`layer_point` is `keccakLayerPoint`.** -/
theorem layerPoint_eq (t : E) : layerPoint t = keccakLayerPoint t := by
  rw [layerPoint, keccakLayerPoint, constants_eq.1, constants_eq.2]

/-! ## Loops -/

theorem foldl_congr_mem {α β : Type} {f g : α → β → α} :
    ∀ (l : List β) (a : α), (∀ b ∈ l, ∀ x, f x b = g x b) → l.foldl f a = l.foldl g a
  | [], _, _ => rfl
  | b :: l, a, h => by
    rw [List.foldl_cons, List.foldl_cons, h b List.mem_cons_self a]
    exact foldl_congr_mem l _ fun b' hb' ↦ h b' (List.mem_cons_of_mem _ hb')

/-- A loop whose steps past `m` do nothing stops at `m`. -/
theorem foldl_range_stop {α : Type} (f : α → Nat → α) (a : α) {m : Nat}
    {N : Nat} (h : ∀ w, m ≤ w → w < N → ∀ x, f x w = x) (hN : m ≤ N) :
    (List.range N).foldl f a = (List.range m).foldl f a := by
  induction N with
  | zero => rw [show m = 0 by omega]
  | succ N ih =>
    rcases Nat.eq_or_lt_of_le hN with h' | h'
    · rw [h']
    · rw [List.range_succ, List.foldl_append, ih (fun w h1 h2 ↦ h w h1 (by omega)) (by omega),
        List.foldl_cons, List.foldl_nil, h N (by omega) (by omega)]

theorem foldl_keep {α β : Type} (l : List β) (a : α) : l.foldl (fun acc _ ↦ acc) a = a := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => exact ih a

theorem modify_add_zero (acc : Array E) (i : Nat) : acc.modify i (· + 0) = acc := by
  apply Array.ext
  · simp
  · intro n h1 h2
    simp only [Array.getElem_modify]
    split <;> simp_all

/-! ## `output_weights` -/

theorem outputWordWindows_bounds :
    (List.range keccakOutputWords).all (fun w ↦ (outputWordWindows w).all fun win ↦
      decide (win.toBit + win.len ≤ 64)) = true := by
  heavy_decide

theorem output_window_bound {w : Nat} (hw : w < keccakOutputWords) {win : Window}
    (h : win ∈ outputWordWindows w) : win.toBit + win.len ≤ 64 := by
  have hb := outputWordWindows_bounds
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hb
  exact hb w hw win h

/-- `keccakOutputWeights`'s loop, its word count `N` and length `L` as parameters. -/
def outputWeightsLoop (N L : Nat) (words : List E) : List E :=
  let weights := (List.range N).foldl (fun (acc : Array E) w ↦
    (outputWordWindows w).foldl (fun acc win ↦
      (List.range win.len).foldl (fun acc z ↦
        acc.modify (64 * win.slot + win.fromBit + z)
          (· + words.getD w 0 * eOfNat (2 ^ (win.toBit + z)))) acc) acc)
    (Array.replicate L 0)
  weights.toList

/-- `keccakOutputWeights` is its loop (by `rfl`: unfolding it in a goal makes the kernel recurse
through its `1600` entries). -/
theorem keccakOutputWeights_loop (words : List E) :
    keccakOutputWeights words = outputWeightsLoop keccakOutputWords keccakBits words := rfl

/-- `weights_of` over the first `N` words is the loop, the words' windows within a word. -/
theorem weightsOf_take (N L : Nat) (words : List E)
    (hN : ∀ w < N, ∀ win ∈ outputWordWindows w, win.toBit + win.len ≤ 64) :
    (weightsOf outputWordWindows (words.take N) L).toList = outputWeightsLoop N L words := by
  unfold weightsOf outputWeightsLoop
  refine congrArg Array.toList ?_
  rw [List.length_take]
  symm
  -- The loop's steps past the words add zero.
  rw [foldl_range_stop _ _ (m := min N words.length) ?_ (Nat.min_le_left _ _)]
  · refine foldl_congr_mem _ _ fun w hw acc ↦ ?_
    have hw := List.mem_range.1 hw
    refine foldl_congr_mem _ _ fun win hwin acc ↦ foldl_congr_mem _ _ fun z hz acc ↦ ?_
    have hb := hN w (by omega) win hwin
    have hz := List.mem_range.1 hz
    have ht : (List.take N words).getD w 0 = words.getD w 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_take, if_pos' (show w < N by omega),
        ← List.getD_eq_getElem?_getD]
    rw [shift_eq (show win.toBit + z < 64 by omega), ht]
  · intro w h1 h2 acc
    have hl : words.length ≤ w := by omega
    have h0 : words.getD w 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hl, Option.getD_none]
    simp only [h0, zero_mul, modify_add_zero, foldl_keep]

/-- **`output_weights` is `keccakOutputWeights`.** -/
theorem outputWeights_eq (words : List E) :
    (outputWeights words).toList = keccakOutputWeights words := by
  rw [keccakOutputWeights_loop, outputWeights]
  exact weightsOf_take _ _ words fun w hw win h ↦ output_window_bound hw h

/-! ## `input_slice_weights` -/

/-- `keccakInputSliceWeights`'s loop, its length `L` a parameter. -/
def inputSliceLoop (L : Nat) (rho slots : List E) : List E :=
  let row := (List.range keccakInputWords).foldl (fun (acc : Array E) v ↦
    (inputWordWindows v).foldl (fun acc win ↦
      let scale := rho.getD v 0 * slots.getD win.slot 0
      (List.range win.len).foldl (fun acc z ↦
        acc.modify (win.fromBit + z) (· + scale * eOfNat (2 ^ (win.toBit + z)))) acc) acc)
    (Array.replicate L 0)
  row.toList

theorem keccakInputSliceWeights_loop (rho slots : List E) :
    keccakInputSliceWeights rho slots = inputSliceLoop 64 rho slots := rfl

/-- What word `v` adds at slice `z`. -/
def sliceTerm (rho slots : List E) (v z : Nat) : E :=
  ((inputWordWindows v).map fun win ↦ ((List.range win.len).map fun z' ↦
    if z = win.fromBit + z' then
      rho.getD v 0 * slots.getD win.slot 0 * eOfNat (2 ^ (win.toBit + z'))
    else 0).sum).sum

theorem inputSliceLoop_getD (rho slots : List E) {z : Nat} (hz : z < 64) :
    (inputSliceLoop 64 rho slots).getD z 0 =
      ((List.range keccakInputWords).map fun v ↦ sliceTerm rho slots v z).sum := by
  unfold inputSliceLoop
  dsimp only
  rw [List.getD_eq_getElem?_getD, Array.getElem?_toList, ← Array.getD_eq_getD_getElem?,
    adds_foldl_getD (g := fun v z ↦ sliceTerm rho slots v z) ?_
    (by simpa using hz)]
  · simp [Array.getD_eq_getD_getElem?, hz]
  · intro v
    unfold sliceTerm
    refine adds_foldl fun win ↦ ?_
    exact adds_foldl fun z' ↦ adds_modify _ _

theorem sum_map_mul_left' {α : Type} (a : E) (f : α → E) :
    ∀ l : List α, (l.map fun x ↦ a * f x).sum = a * (l.map f).sum
  | [] => by simp
  | x :: l => by rw [List.map_cons, List.sum_cons, sum_map_mul_left' a f l, List.map_cons,
      List.sum_cons, mul_add]

theorem sum_map_add' {α : Type} (f g : α → E) :
    ∀ l : List α, (l.map fun x ↦ f x + g x).sum = (l.map f).sum + (l.map g).sum
  | [] => by simp
  | x :: l => by
    simp only [List.map_cons, List.sum_cons, sum_map_add' f g l]
    ring

theorem sum_swap {α β : Type} (l2 : List β) (f : α → β → E) :
    ∀ l1 : List α, (l1.map fun a ↦ (l2.map (f a)).sum).sum = (l2.map fun b ↦ (l1.map (f · b)).sum).sum
  | [] => by simp only [List.map_nil, List.sum_nil]; exact (sum_map_eq_zero fun _ _ ↦ rfl).symm
  | a :: l1 => by
    rw [List.map_cons, List.sum_cons, sum_swap l2 f l1, ← sum_map_add']
    simp only [List.map_cons, List.sum_cons]

/-- The sum over the slots below `M` picks the window's slot. -/
theorem sum_slots_pick (slots : List E) (M s : Nat) (hM : min 64 slots.length = M) (hs : s < 64)
    (c : E) (p : Prop) [Decidable p] :
    ((List.range M).map fun o ↦ slots.getD o 0 * (if o = s ∧ p then c else 0)).sum =
      if p then slots.getD s 0 * c else 0 := by
  rw [sum_range_list]
  by_cases hp : p
  · rw [ite_eq_left hp]
    by_cases hsM : s < M
    · rw [Finset.sum_eq_single s (fun o _ ho ↦ by simp [ho]) (fun h ↦ absurd (Finset.mem_range.2 hsM) h)]
      simp [hp]
    · rw [Finset.sum_eq_zero fun o ho ↦ by
        have : o ≠ s := by have := Finset.mem_range.1 ho; omega
        simp [this]]
      have : slots.length ≤ s := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none this, Option.getD_none, zero_mul]
  · rw [ite_eq_right hp]
    exact Finset.sum_eq_zero fun o _ ↦ by simp [hp]

theorem slotTerm_slices (rho slots : List E) {v : Nat} (hv : v < keccakInputWords) {z : Nat}
    (M : Nat) (hM : min 64 slots.length = M) :
    ((List.range M).map fun o ↦ slots.getD o 0 * slotTerm rho v o z).sum =
      sliceTerm rho slots v z := by
  unfold slotTerm sliceTerm
  simp only [← sum_map_mul_left']
  rw [sum_swap]
  refine congrArg List.sum (List.map_congr_left fun win hwin ↦ ?_)
  obtain ⟨hs, -, -⟩ := window_bounds hv hwin
  rw [sum_swap]
  refine congrArg List.sum (List.map_congr_left fun z' _ ↦ ?_)
  rw [sum_slots_pick slots M win.slot hM hs]
  split <;> ring

theorem length_inputSliceWeights (rho slots : List E) :
    (inputSliceWeights rho slots).toList.length = 64 := by
  rw [Array.length_toList, inputSliceWeights, sliceSums, Array.size_ofFn]

theorem sliceSums_get (w : Array E) (slots : List E) {z : Nat} (hz : z < 64) :
    (sliceSums w slots).toList[z]'(by simp [sliceSums, hz]) =
      ((List.range (min 64 slots.length)).map fun o ↦ slots.getD o 0 * w.getD (64 * o + z) 0).sum := by
  simp only [Array.getElem_toList, sliceSums, Array.getElem_ofFn, sumE_eq, qkeccak_slots]

theorem inputSliceWeights_get (rho slots : List E) {z : Nat} (hz : z < 64) :
    (inputSliceWeights rho slots).toList[z]'(by rw [length_inputSliceWeights]; exact hz) =
      ((List.range (min 64 slots.length)).map fun o ↦
        slots.getD o 0 * (inputWeights rho).getD (64 * o + z) 0).sum :=
  sliceSums_get (inputWeights rho) slots hz

/-- **`input_slice_weights` is `keccakInputSliceWeights`.** -/
theorem inputSliceWeights_eq (rho slots : List E) :
    (inputSliceWeights rho slots).toList = keccakInputSliceWeights rho slots := by
  rw [keccakInputSliceWeights_loop]
  have hsize : (inputSliceLoop 64 rho slots).length = 64 := by
    unfold inputSliceLoop
    simp only [Array.length_toList]
    rw [size_adds_foldl (fun v ↦ adds_foldl fun win ↦ adds_foldl fun z' ↦ adds_modify _ _)]
    simp
  have hsize' := length_inputSliceWeights rho slots
  apply List.ext_getElem (by rw [hsize, hsize'])
  intro z hz1 _
  rw [hsize'] at hz1
  have h1 := inputSliceLoop_getD rho slots hz1
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hsize]; exact hz1),
    Option.getD_some] at h1
  rw [h1, inputSliceWeights_get rho slots hz1]
  -- each slot's weight is its words' terms
  have hterm : ((List.range (min 64 slots.length)).map fun o ↦
      slots.getD o 0 * (inputWeights rho).getD (64 * o + z) 0) =
      (List.range (min 64 slots.length)).map fun o ↦
        ((List.range keccakInputWords).map fun v ↦ slots.getD o 0 * slotTerm rho v o z).sum := by
    refine List.map_congr_left fun o ho ↦ ?_
    have ho := List.mem_range.1 ho
    rw [inputWeights_getD rho (by omega) hz1, inputSlotWeights_getD rho (by omega) hz1,
      sum_map_mul_left']
  rw [hterm, sum_swap]
  exact congrArg List.sum (List.map_congr_left fun v hv ↦
    slotTerm_slices rho slots (List.mem_range.1 hv) _ rfl)

end

end ProverAsm.Model.KeccakGkr.Verifier
