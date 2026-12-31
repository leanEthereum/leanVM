module

public import NativeVm.Math.Layout
public import NativeRustcVm.Rodata
public import NativeRustcVm.Layout.Values

/-!
# `placements_of`'s model facts

- The stacked columns `blockList` (`106` of them), those below `c` (`below c`).
- `KECCAK_SLOT` and `KECCAK_VIRTUAL`'s bytes at column `c` (`slot_get`, `virtual_get`): `255` for no
  slot (`slotF`), `1` for a virtual column (`virtualF`).
- The offsets `stack_offsets` gives the stacked columns' sizes (`ow_getD`, `ow_snd`) and their
  bounds (`sumF_le`, `fit`).
- The sizes of the first `j` stacked columns (`psum`), all of them the stack's (`psum_all`), and the
  committed lanes, from them (`placementsOf_lanes`).
-/

namespace NativeRustcVm.Layout.PlacementsOf

open NativeVm.Model NativeVm.Math.Layout LeanVM LeanVM.Protocol.Verifier NativeRustcVm.Layout

public section

/-! ## The stacked columns -/

theorem blockList_nodup : blockList.Nodup := List.nodup_range.filter _

theorem blockList_qkeccak : blockList[5]'(by rw [blockList_length]; omega) = qkeccak := by decide +kernel

/-- The stacked columns below `c`. -/
@[expose] def below (c : Nat) : List Nat := (List.range c).filter isBlockF

theorem below_succ (c : Nat) :
    below (c + 1) = below c ++ (if isBlockF c then [c] else []) := by
  unfold below
  rw [List.range_succ, List.filter_append]
  cases h : isBlockF c <;> simp [h]

theorem below_all : below 208 = blockList := rfl

theorem below_length_le {c : Nat} (hc : c ≤ 208) : (below c).length ≤ 106 := by
  rw [← blockList_length, ← below_all]
  exact ((List.range_sublist.mpr hc).filter _).length_le

/-- A stacked column has a free slot after the previously gathered columns. -/
theorem below_length_lt {c : Nat} (hc : c < 208) (hb : isBlockF c = true) :
    (below c).length < 106 := by
  have h := below_length_le (c := c + 1) (by omega)
  simp only [below_succ, hb, ↓reduceIte, List.length_append, List.length_singleton] at h
  omega

/-! ## The bytes -/

theorem length_slot : (NativeRustcVm.Data.Item.bytes .keccakSlot).length = 208 := by
  simp [NativeRustcVm.Data.Item.bytes, NativeRustcVm.Data.keccakSlot, NativeVm.Math.Layout.columnCount_eq]

theorem length_virtual : (NativeRustcVm.Data.Item.bytes .keccakVirtual).length = 208 := by
  simp [NativeRustcVm.Data.Item.bytes, NativeRustcVm.Data.keccakVirtual, NativeVm.Math.Layout.columnCount_eq]

theorem slot_get {c : Nat} (hc : c < 208) :
    (NativeRustcVm.Data.Item.bytes .keccakSlot)[c]'(by rw [length_slot]; exact hc) =
      NativeRustcVm.Data.slotByte (slotF c) := by
  change NativeRustcVm.Data.keccakSlot[c]'(by
    simp [NativeRustcVm.Data.keccakSlot, NativeVm.Math.Layout.columnCount_eq, hc]) = _
  simp only [NativeRustcVm.Data.keccakSlot, List.getElem_map, List.getElem_range]
  rw [keccakSlot_eq c hc]

theorem virtual_get {c : Nat} (hc : c < 208) :
    (NativeRustcVm.Data.Item.bytes .keccakVirtual)[c]'(by rw [length_virtual]; exact hc) =
      if virtualF c then 1 else 0 := by
  change (NativeRustcVm.Data.keccakVirtual.map fun b ↦ if b then (1 : UInt8) else 0)[c]'(by
    simp [NativeRustcVm.Data.keccakVirtual, NativeVm.Math.Layout.columnCount_eq, hc]) = _
  simp only [NativeRustcVm.Data.keccakVirtual, List.getElem_map, List.getElem_range]
  rw [keccakVirtual_eq c hc]

theorem slotF_lt {c s : Nat} (h : slotF c = some s) : s < 64 := by
  unfold slotF at h; split_ifs at h <;> simp at h <;> omega

theorem slotByte_none {c : Nat} : NativeRustcVm.Data.slotByte (slotF c) = 255 ↔ slotF c = none := by
  constructor
  · intro h
    cases hs : slotF c with
    | none => rfl
    | some s =>
      rw [hs] at h
      have := slotF_lt hs
      simp only [NativeRustcVm.Data.slotByte] at h
      have := congrArg UInt8.toNat h
      simp [Nat.toUInt8, UInt8.toNat_ofNat] at this
      omega
  · intro h; rw [h]; rfl

theorem slotByte_255 {c : Nat} :
    (NativeRustcVm.Data.slotByte (slotF c)).toNat = 255 ↔ slotF c = none := by
  rw [← slotByte_none]
  constructor
  · intro h; apply UInt8.toNat.inj; rw [h]; rfl
  · intro h; rw [h]; rfl

theorem slotByte_toNat {c s : Nat} (h : slotF c = some s) :
    (NativeRustcVm.Data.slotByte (slotF c)).toNat = s := by
  rw [h]
  have := slotF_lt h
  simp [NativeRustcVm.Data.slotByte, Nat.toUInt8]
  omega

/-! ## The offsets -/

/-- The stacked columns' sizes. -/
@[expose] def sizesOf (κ : Nat → Nat) : Array Nat := (blockList.map κ).toArray

theorem sizesOf_size (κ : Nat → Nat) : (sizesOf κ).size = blockList.length := by simp [sizesOf]

theorem sizesOf_getD (κ : Nat → Nat) {q : Nat} (hq : q < blockList.length) :
    (sizesOf κ).getD q 0 = κ (blockList.getD q 0) := by
  simp [sizesOf, Array.getD, hq, List.getD_eq_getElem?_getD]

/-- **The offset of stacked column `q`.** -/
theorem ow_getD (κ : Nat → Nat) {q : Nat} (hq : q < blockList.length) :
    (stackOffsets (sizesOf κ)).1.getD q 0 = sumF κ (keyF κ (blockList.getD q 0)) := by
  rw [(stackOffsets_spec _).2.2 q (by rw [sizesOf_size]; exact hq)]
  exact sum_before κ _ (sizesOf_size κ) (fun q hq ↦ sizesOf_getD κ hq) hq

theorem ow_snd (κ : Nat → Nat) : (stackOffsets (sizesOf κ)).2 = log2Ceil (sumF κ 0) := by
  rw [(stackOffsets_spec _).1, sum_all κ _ (sizesOf_size κ) (fun q hq ↦ sizesOf_getD κ hq)]

theorem ow_size (κ : Nat → Nat) : (stackOffsets (sizesOf κ)).1.size = blockList.length := by
  rw [(stackOffsets_spec _).2.1, sizesOf_size]

theorem foldl_sumStep_le (κ : Nat → Nat) (kr : Nat) (hk : ∀ c < 208, κ c ≤ 36) :
    ∀ (l : List Nat) (a : Nat), (∀ c ∈ l, c < 208) →
      l.foldl (sumStep κ kr) a ≤ a + l.length * 2 ^ 36
  | [], a, _ => by simp
  | c :: l, a, h => by
    simp only [List.foldl_cons, List.length_cons]
    have ih := foldl_sumStep_le κ kr hk l (sumStep κ kr a c) fun x hx ↦ h x (by simp [hx])
    have hs : sumStep κ kr a c ≤ a + 2 ^ 36 := by
      unfold sumStep
      split
      · have := Nat.pow_le_pow_right (by decide : 0 < 2) (hk c (h c (by simp)))
        omega
      · omega
    have := Nat.succ_mul l.length (2 ^ 36)
    omega

/-- The sizes of stacked columns at most `2 ^ 36` each. -/
theorem sumF_le (κ : Nat → Nat) (kr : Nat) (hk : ∀ c < 208, κ c ≤ 36) :
    sumF κ kr ≤ 208 * 2 ^ 36 := by
  have := foldl_sumStep_le κ kr hk (List.range 208) 0 (fun c hc ↦ List.mem_range.mp hc)
  simpa [sumF] using this

/-- **The stacked columns fit a `u64`.** -/
theorem fit (κ : Nat → Nat) (hk : ∀ c < 208, κ c ≤ 36) : OffsetsFit (sizesOf κ) := by
  refine ⟨fun s hs ↦ ?_, ?_⟩
  · simp only [sizesOf, List.mem_toArray, List.mem_map] at hs
    obtain ⟨c, hc, rfl⟩ := hs
    have := hk c (lt_of_mem_blockList hc)
    omega
  · have h := sum_all κ _ (sizesOf_size κ) (fun q hq ↦ sizesOf_getD κ hq)
    have hb := sumF_le κ 0 hk
    have e : ((sizesOf κ).toList.map (2 ^ ·)).sum =
        ((List.range (sizesOf κ).size).map (2 ^ (sizesOf κ).getD · 0)).sum := by
      congr 1
    rw [e, h]
    omega

/-! ## The committed lanes -/

/-- A sum of powers of two, by a fold. -/
theorem foldl_pow_eq (w : Nat → Nat) (l : List Nat) (a : Nat) :
    l.foldl (fun p k ↦ p + 2 ^ w k) a = a + (l.map fun c ↦ 2 ^ w c).sum := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => rw [List.foldl_cons, ih]; simp; omega

/-- The stacked columns' sizes. -/
theorem placed_eq (κ : Nat → Nat) :
    (blockList.map fun c ↦ 2 ^ κ c).sum = sumF κ 0 := by
  rw [sumF_eq, ← blockList, List.filter_eq_self.mpr fun c hc ↦ by
    have := lt_of_mem_blockList hc; simp [keyF]; omega]

/-- The sizes `2^κ` of the first `j` stacked columns. -/
@[expose] def psum (κ : Nat → Nat) (j : Nat) : Nat := ((blockList.take j).map fun c ↦ 2 ^ κ c).sum

theorem psum_succ (κ : Nat → Nat) {j : Nat} (hj : j < 106) :
    psum κ (j + 1) = psum κ j + 2 ^ κ (blockList[j]'(by rw [blockList_length]; exact hj)) := by
  unfold psum
  rw [List.take_add_one, List.getElem?_eq_getElem (by rw [blockList_length]; exact hj)]
  simp only [Option.toList_some, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.add_zero]

theorem psum_all (κ : Nat → Nat) : psum κ 106 = sumF κ 0 := by
  rw [← placed_eq]
  unfold psum
  rw [show 106 = blockList.length from blockList_length.symm, List.take_length]

theorem psum_le (κ : Nat → Nat) (j : Nat) : psum κ j ≤ sumF κ 0 := by
  rw [← psum_all]
  unfold psum
  have h := congrArg (fun l ↦ (l.map fun c ↦ 2 ^ κ c).sum) (List.take_append_drop j blockList)
  simp only [List.map_append, List.sum_append] at h
  rw [show blockList.take 106 = blockList from by
    rw [show 106 = blockList.length from blockList_length.symm, List.take_length]]
  omega

/-- **The committed lanes**: the stacked columns' sizes, rounded up to a lane of `2^(stackLog - 6)`
words. -/
theorem placementsOf_lanes (kappas : Array Nat) (hk : kappas.size = 208) :
    (NativeVm.Model.placementsOf kappas).2.2 =
      (sumF (kappas.getD · 0) 0 + 2 ^ ((NativeVm.Model.placementsOf kappas).2.1 - 6) - 1) >>>
        ((NativeVm.Model.placementsOf kappas).2.1 - 6) := by
  have hb := blockCols_toList kappas.size hk
  unfold NativeVm.Model.placementsOf
  simp only []
  generalize Array.filter (fun c ↦ (keccakSlotTable[c]?.getD none).isNone &&
        !isVirtualColumn c) (Array.range kappas.size) = bw at hb ⊢
  rw [← Array.foldl_toList, Array.toList_map, hb, List.foldl_map, foldl_pow_eq, Nat.zero_add,
    placed_eq]
  rfl

end

end NativeRustcVm.Layout.PlacementsOf
