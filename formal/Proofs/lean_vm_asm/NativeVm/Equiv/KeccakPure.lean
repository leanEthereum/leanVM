module

public import NativeVm.Equiv.KeccakRmfe
public import NativeVm.Equiv.Field
public import NativeVm.Equiv.LayoutSpec

/-!
# The pure steps of `KECCAK`'s validity: the model's words as the statement's values

The functions of `NativeVm/Model/KeccakGkr.lean` that read no transcript, each equal to the
statement's of the same name through `EW.toE` (an array of words read as the list of its elements'
values). This covers the linear transpose, the instance weights, the slot and word windows, the
first claim, and the layer's `projected` and `iota` sums. `KeccakClaimW.toSpec` reads a claim.

Every proof maps `EW.toE` through the loops (`List.foldl_hom`, `List.map_map`, the arrays' `toList`
lemmas) and never unfolds a loop bound: nothing here evaluates the constants `1600`, `25`, `64`.
-/

public section

namespace NativeVm.Equiv.Keccak

open NativeVm.Model LeanVM.Parameters LeanVM.Protocol

/-- A claim as the statement's `KeccakClaim`. -/
@[expose] def _root_.NativeVm.Model.KeccakClaimW.toSpec (c : KeccakClaimW) : Verifier.KeccakClaim :=
  ⟨c.value.toE, c.mu.toList.map EW.toE, c.point.toList.map EW.toE, c.weights.toList.map EW.toE⟩

/-! ## Arrays of words -/

theorem toE_getD (a : Array EW) (i : ℕ) : (a.getD i 0).toE = (a.toList.map EW.toE).getD i 0 := by
  simp only [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, List.getElem?_map,
    Array.getElem?_toList]
  cases a[i]? <;> simp [EW.toE_zero]

theorem getD_map_toE (a : Array EW) (i : ℕ) : (a.map EW.toE).getD i 0 = (a.getD i 0).toE := by
  rw [toE_getD]
  simp only [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_map,
    List.getElem?_map, Array.getElem?_toList]

theorem toList_extract_size {α : Type} (a : Array α) (i : ℕ) :
    (a.extract i a.size).toList = a.toList.drop i := by
  rw [Array.toList_extract, List.extract_eq_take_drop, List.take_of_length_le]
  simp

theorem toList_extract_zero {α : Type} (a : Array α) (n : ℕ) :
    (a.extract 0 n).toList = a.toList.take n := by
  rw [Array.toList_extract, List.extract_eq_take_drop]
  simp

theorem getD_toArray {α : Type} (l : List α) (i : ℕ) (d : α) : l.toArray.getD i d = l.getD i d := by
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

/-! ## `keccakLinearTranspose` -/

theorem keccakRhoW_getD (lane : ℕ) : keccakRhoW.getD lane 0 = keccakRho.getD lane 0 :=
  getD_toArray _ _ _

theorem keccakLinearTranspose_eq (w : Array EW) :
    (Model.keccakLinearTranspose w).toList.map EW.toE =
      Verifier.keccakLinearTranspose (w.toList.map EW.toE) := by
  unfold Model.keccakLinearTranspose Verifier.keccakLinearTranspose
  dsimp only
  -- `g`: the statement's is the model's, read.
  have hw : (w.toList.map EW.toE).toArray = w.map EW.toE := by
    rw [← Array.toList_inj]; simp
  rw [hw]
  generalize hgW : (List.range 25).foldl (fun g lane ↦ (List.range 64).foldl (fun g z ↦
    g.setIfInBounds (64 * lane + z)
      (w.getD (64 * keccakPi lane + (z + keccakRhoW.getD lane 0) % 64) 0)) g)
    (Array.replicate Verifier.keccakBits 0) = gW
  have hinit : Array.replicate Verifier.keccakBits (0 : E) =
      (Array.replicate Verifier.keccakBits (0 : EW)).map EW.toE := by
    rw [Array.map_replicate, EW.toE_zero]
  have hg : (List.range 25).foldl (fun g lane ↦ (List.range 64).foldl (fun g z ↦
      g.setIfInBounds (64 * lane + z)
        ((w.map EW.toE).getD (64 * keccakPi lane + (z + keccakRho.getD lane 0) % 64) 0)) g)
      (Array.replicate Verifier.keccakBits (0 : E)) = gW.map EW.toE := by
    rw [hinit, ← hgW]
    refine List.foldl_hom (fun g : Array EW ↦ g.map EW.toE) fun g lane ↦
      List.foldl_hom (fun g : Array EW ↦ g.map EW.toE) fun g z ↦ ?_
    rw [Array.map_setIfInBounds, getD_map_toE, keccakRhoW_getD]
  rw [hg]
  generalize hcW : ((Array.range 5).flatMap fun x ↦ (Array.range 64).map fun z ↦
    sumE ((Array.range 5).map fun y ↦ gW.getD (64 * (x + 5 * y) + z) 0)) = cW
  have hc : ((List.range 5).flatMap fun x ↦ (List.range 64).map fun z ↦
      Verifier.sumE ((List.range 5).map fun y ↦
        (gW.map EW.toE).getD (64 * (x + 5 * y) + z) 0)).toArray = cW.map EW.toE := by
    rw [← hcW, ← Array.toList_inj]
    simp only [Array.toList_map, Array.toList_flatMap, Array.toList_range,
      List.map_flatMap, List.map_map, Function.comp_def, toE_sumE, getD_map_toE]
  rw [hc]
  simp only [Array.toList_map, Array.toList_flatMap, Array.toList_range, List.map_flatMap,
    List.map_map, Function.comp_def, EW.toE_add, getD_map_toE]

/-! ## `keccakInstanceWeights` -/

theorem keccakInstanceWeights_eq (s : EW) :
    (Model.keccakInstanceWeights s).toList.map EW.toE = Verifier.keccakInstanceWeights s.toE := by
  unfold Model.keccakInstanceWeights Verifier.keccakInstanceWeights rmfeEmbedW
  simp only [Array.toList_map, List.map_map]
  refine List.map_congr_left fun e _ ↦ ?_
  simp only [Function.comp_apply, toE_sumE, Array.toList_filterMap, Array.toList_range,
    List.map_filterMap]
  congr 1
  refine List.filterMap_congr fun b hb ↦ ?_
  have hb : b < 64 := by
    have := List.mem_range.1 hb; simp only [Verifier.embedBits] at this; omega
  rw [testBitW_toUInt64 _ hb]
  split
  · rw [Option.map_some, toE_getD, toList_map_powers]
  · rfl

/-! ## Opening weights -/

private theorem map_modify_toE (a : Array EW) (i : ℕ) (f : EW → EW) (g : E → E)
    (h : ∀ x, (f x).toE = g x.toE) :
    (a.modify i f).map EW.toE = (a.map EW.toE).modify i g := by
  apply Array.ext
  · simp
  · intro j h1 h2
    simp only [Array.getElem_map, Array.getElem_modify]
    split <;> simp [h]

theorem eqKernel_drop (point : Array EW) (n : ℕ) :
    Verifier.eqKernel ((point.toList.map EW.toE).drop n) =
      (Model.eqKernel (point.extract n point.size)).toList.map EW.toE := by
  rw [toList_map_eqKernel, toList_extract_size, List.map_drop]

theorem toArray_map_toE (a : Array EW) : (a.toList.map EW.toE).toArray = a.map EW.toE := by
  rw [← Array.toList_inj]; simp

theorem keccakSlotRow_eq (logSteps : ℕ) (claim : KeccakClaimW) (first count : ℕ)
    (slots : Array EW) :
    (Model.keccakSlotRow logSteps claim first count slots).toList.map EW.toE =
      Verifier.keccakSlotRow logSteps claim.toSpec first count (slots.toList.map EW.toE) := by
  unfold Model.keccakSlotRow Verifier.keccakSlotRow KeccakClaimW.toSpec
  dsimp only
  rw [eqKernel_drop, toArray_map_toE]
  simp only [Array.toList_map, Array.toList_range, List.map_map, Function.comp_def, toE_sumE,
    Array.toList_flatMap, List.map_flatMap, EW.toE_mul, toE_getD, getD_map_toE]

private theorem keccakWindowWeights_eq (words bits : ℕ) (windows : ℕ → List Verifier.Window)
    (base : Verifier.Window → ℕ) (scale : ℕ → Verifier.Window → EW)
    (scale' : ℕ → Verifier.Window → E) (hscale : ∀ w win, (scale w win).toE = scale' w win) :
    (Model.wordsPrefix (Array.replicate bits 0) words windows base scale).toList.map EW.toE =
      ((List.range words).foldl (fun (acc : Array E) w ↦
        (windows w).foldl (fun acc win ↦
          (List.range win.len).foldl (fun acc z ↦
            acc.modify (base win + z)
              (· + scale' w win * Verifier.eOfNat (2 ^ (win.toBit + z)))) acc) acc)
        (Array.replicate bits 0)).toList := by
  unfold Model.wordsPrefix Model.addWindows Model.windowPrefix
  rw [← Array.toList_map, Array.toList_inj]
  have hinit : Array.replicate bits (0 : E) =
      (Array.replicate bits (0 : EW)).map EW.toE := by
    rw [Array.map_replicate, EW.toE_zero]
  rw [hinit]
  symm
  refine List.foldl_hom (Array.map EW.toE) fun acc w ↦
    List.foldl_hom (Array.map EW.toE) fun acc win ↦
      List.foldl_hom (Array.map EW.toE) fun acc z ↦ ?_
  symm
  apply map_modify_toE
  intro x
  simp only [EW.toE_add, EW.toE_mul, EW.toE_ofNat, hscale]

-- State the unfolding as a function equality so the kernel does not evaluate the fold.
private theorem outputWeights_fold : Verifier.keccakOutputWeights = fun words ↦
    ((List.range Verifier.keccakOutputWords).foldl (fun (acc : Array E) w ↦
      (Verifier.outputWordWindows w).foldl (fun acc win ↦
        (List.range win.len).foldl (fun acc z ↦
          acc.modify (64 * win.slot + win.fromBit + z)
            (· + words.getD w 0 * Verifier.eOfNat (2 ^ (win.toBit + z)))) acc) acc)
      (Array.replicate Verifier.keccakBits 0)).toList := rfl

theorem keccakOutputWeights_eq (words : Array EW) :
    (Model.keccakOutputWeights words).toList.map EW.toE =
      Verifier.keccakOutputWeights (words.toList.map EW.toE) := by
  have h := keccakWindowWeights_eq Verifier.keccakOutputWords Verifier.keccakBits
    Verifier.outputWordWindows (fun win ↦ 64 * win.slot + win.fromBit)
    (fun w _ ↦ words.getD w 0) (fun w _ ↦ (words.toList.map EW.toE).getD w 0)
    (fun w _ ↦ toE_getD words w)
  exact h.trans (congrFun outputWeights_fold _).symm

-- State the unfolding as a function equality so the kernel does not evaluate the fold.
private theorem inputWeights_fold : Verifier.keccakInputSliceWeights = fun rho slots ↦
    ((List.range Verifier.keccakInputWords).foldl (fun (acc : Array E) v ↦
      (Verifier.inputWordWindows v).foldl (fun acc win ↦
        (List.range win.len).foldl (fun acc z ↦
          acc.modify (win.fromBit + z)
            (· + rho.getD v 0 * slots.getD win.slot 0 * Verifier.eOfNat (2 ^ (win.toBit + z)))) acc) acc)
      (Array.replicate 64 0)).toList := rfl

theorem keccakInputSliceWeights_eq (rho slots : Array EW) :
    (Model.keccakInputSliceWeights rho slots).toList.map EW.toE =
      Verifier.keccakInputSliceWeights (rho.toList.map EW.toE) (slots.toList.map EW.toE) := by
  have h := keccakWindowWeights_eq Verifier.keccakInputWords 64 Verifier.inputWordWindows
    (·.fromBit) (fun v win ↦ rho.getD v 0 * slots.getD win.slot 0)
    (fun v win ↦ (rho.toList.map EW.toE).getD v 0 * (slots.toList.map EW.toE).getD win.slot 0)
    (fun v win ↦ by rw [EW.toE_mul, toE_getD, toE_getD])
  exact h.trans (congrFun (congrFun inputWeights_fold _) _).symm

/-! ## `keccakFirstClaim` -/

theorem keccakFirstClaim_eq (inst segment : Array EW) (output : Array EW × EW)
    (committed : EW) :
    (Model.keccakFirstClaim inst segment output committed).toSpec =
      Verifier.keccakFirstClaim (inst.toList.map EW.toE) (segment.toList.map EW.toE)
        (output.1.toList.map EW.toE, output.2.toE) committed.toE := by
  unfold Model.keccakFirstClaim Verifier.keccakFirstClaim KeccakClaimW.toSpec
  simp only [EW.toE_add, EW.toE_mul, toE_getD, toList_map_eqKernel, toList_extract_zero,
    List.map_take, Array.toList_append, List.map_append, toList_extract_size, List.map_drop]

/-! ## The layer's sums -/

/-- The layer's `projected`, its pattern-matching lambdas read through the pair's projections (as
`dsimp` leaves them). -/
theorem projected_eq (mu product : Array EW) :
    (sumE ((Array.range Verifier.productBits).map fun c ↦
      sumE ((mu.zip rmfeProjectW).filterMap fun x ↦
        if testBitW x.2 c then some x.1 else none) * product.getD c 0)).toE =
    Verifier.sumE ((List.range Verifier.productBits).map fun c ↦
      Verifier.sumE ((List.zip (mu.toList.map EW.toE) Verifier.rmfeProject).filterMap
        fun x ↦ if x.2.testBit c then some x.1 else none) *
          (product.toList.map EW.toE).getD c 0) := by
  rw [toE_sumE, Array.toList_map, Array.toList_range, List.map_map]
  congr 1
  refine List.map_congr_left fun c hc ↦ ?_
  have hc : c < 64 := by
    have := List.mem_range.1 hc; simp only [Verifier.productBits, Verifier.embedBits] at this
    omega
  rw [Function.comp_apply, EW.toE_mul, toE_getD, toE_sumE, Array.toList_filterMap,
    Array.toList_zip, rmfeProjectW, Array.toList_map, List.zip_map_right, List.zip_map_left,
    List.map_filterMap, List.filterMap_map, List.filterMap_map]
  congr 2
  refine List.filterMap_congr fun ⟨m, mask⟩ _ ↦ ?_
  simp only [Function.comp_apply, Prod.map, id, testBitW_toUInt64 _ hc]
  split <;> rfl

theorem iota_eq (step : ℕ) (segments weights : Array EW) :
    (sumE ((Array.range Verifier.keccakSegments).map fun segment ↦
      segments.getD segment 0 * sumE ((Array.range 64).filterMap fun z ↦
        if testBitW (keccakRCW.getD (Verifier.keccakDepth * (segment + 1) - step - 1) 0) z then
          some (weights.getD z 0) else none))).toE =
    Verifier.sumE ((List.range Verifier.keccakSegments).map fun segment ↦
      (segments.toList.map EW.toE).getD segment 0 *
        Verifier.sumE ((List.range 64).filterMap fun z ↦
          if (keccakRC.getD (Verifier.keccakDepth * (segment + 1) - step - 1) 0).toNat.testBit z
          then some ((weights.toList.map EW.toE).getD z 0) else none)) := by
  rw [toE_sumE, Array.toList_map, Array.toList_range, List.map_map]
  congr 1
  refine List.map_congr_left fun segment _ ↦ ?_
  rw [Function.comp_apply, EW.toE_mul, toE_getD, toE_sumE, Array.toList_filterMap,
    Array.toList_range, List.map_filterMap, keccakRCW, getD_toArray]
  congr 2
  refine List.filterMap_congr fun z hz ↦ ?_
  rw [testBitW_eq _ (List.mem_range.1 hz)]
  split
  · rw [Option.map_some, toE_getD]
  · rfl

end NativeVm.Equiv.Keccak
