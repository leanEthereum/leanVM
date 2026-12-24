module

public import ProverAsm.Contract.Bus.BalanceCallees
public import ProverAsm.Runtime.Bytes
public import ProverAsm.Model.Bus.Leaves.Filled

/-!
# `build_leaves`' job: its effect, byte by byte

The job's task `t` (`leavesTask`) writes the slots the model's `runTask` writes into the side's
level buffers (`lvWrite`, nine buffers of `F192` slots). Here, what each byte becomes:

- `slotByte base xs p`: the byte the slots `xs` from `base` put at `p` (a written slot's byte, none
  elsewhere); `get?_slotsWrite`: `slotsWrite` puts it, every other byte as it was;
- `get?_lvWrite_in`, `get?_lvWrite_out`: with the nine buffers apart, a byte of buffer `(l, s)` is
  that buffer's `slotByte`, a byte of none is as it was;
- `slotByte_writeAt`: a slot buffer with a run of written slots copied in at `pos`.
-/

namespace ProverX64V3Clmul.Pool.Leaves

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Model.Bus.Leaves
open ProverAsm.Contract.Bus.BalanceCallees

@[expose] public section

/-- Byte `j` of a slot holding `v`. -/
def eByte (v : E) (j : Nat) : UInt8 := v.toBytes.getD j 0

/-- The byte the slots `xs` from `base` put at `p`: byte `o % 24` of slot `o / 24` (`o` the
offset of `p`) when that slot is written, none past the slots or in an unwritten one. -/
def slotByte (base : BitVec 64) (xs : Array (Option E)) (p : BitVec 64) : Option UInt8 :=
  if (p - base).toNat < 24 * xs.size then
    (xs.toList.getD ((p - base).toNat / 24) none).map fun v ↦ eByte v ((p - base).toNat % 24)
  else none

/-- The slots of the levels `lv` written into the buffers `bases`, as `leavesTask` writes them. -/
def lvWrite (bases : Nat → Nat → BitVec 64) (lv : Levels) (d : DataMem) : DataMem :=
  (List.range 3).foldl (fun d s ↦ slotsWrite (bases 2 s) (lv.sixteens s)
    (slotsWrite (bases 1 s) (lv.fours s) (slotsWrite (bases 0 s) (lv.values s) d))) d

/-- The nine buffers' bytes at `p`, the last written first. -/
def lvSlots (bases : Nat → Nat → BitVec 64) (lv : Levels) (p : BitVec 64) : List (Option UInt8) :=
  [slotByte (bases 2 2) (lv.sixteens 2) p, slotByte (bases 1 2) (lv.fours 2) p,
    slotByte (bases 0 2) (lv.values 2) p, slotByte (bases 2 1) (lv.sixteens 1) p,
    slotByte (bases 1 1) (lv.fours 1) p, slotByte (bases 0 1) (lv.values 1) p,
    slotByte (bases 2 0) (lv.sixteens 0) p, slotByte (bases 1 0) (lv.fours 0) p,
    slotByte (bases 0 0) (lv.values 0) p]

/-- Task `t`'s levels. -/
def taskLv (y : LeavesJob) (t : Nat) : Levels :=
  runTask (y.cols.map List.toArray).toArray y.groups (noLevels y.lens) (y.tasks.getD t (0, 0, 0))

theorem leavesTask_eq (y : LeavesJob) (t : Nat) (d : DataMem) :
    leavesTask y t d = lvWrite y.bases (taskLv y t) d :=
  rfl

end

public section

/-! ## The slots' bytes -/

/-- **The bytes of a run of slots**, the run's first slot `k`: the fold `slotsWrite` makes over
them. -/
theorem get?_slots (base p : BitVec 64) (F : DataMem → Option E × Nat → DataMem)
    (hsome : ∀ d v i, F d (some v, i) =
      writeBytes d (base + BitVec.ofNat 64 (24 * i)) (fun j ↦ v.toBytes.getD j 0) 24)
    (hnone : ∀ d i, F d (none, i) = d) :
    ∀ (L : List (Option E)) (k : Nat) (d : DataMem), 24 * (k + L.length) ≤ 2 ^ 64 →
      ((L.zipIdx k).foldl F d).get? p =
        (if 24 * k ≤ (p - base).toNat ∧ (p - base).toNat < 24 * (k + L.length) then
          (L.getD ((p - base).toNat / 24 - k) none).map fun v ↦ eByte v ((p - base).toNat % 24)
        else none).or (d.get? p)
  | [], k, d, _ => by simp
  | x :: L, k, d, hL => by
    rw [List.zipIdx_cons, List.foldl_cons, get?_slots base p F hsome hnone L (k + 1) _
      (by simp only [List.length_cons] at hL; omega)]
    have hp := (p - base).isLt
    set o := (p - base).toNat with ho
    -- the head slot's bytes
    have hhead : (F d (x, k)).get? p =
        (if 24 * k ≤ o ∧ o < 24 * k + 24 then x.map fun v ↦ eByte v (o % 24) else none).or (d.get? p) := by
      cases x with
      | none => rw [hnone]; simp
      | some v =>
        rw [hsome, get?_writeBytes _ _ _ _ 24 (by decide)]
        have hk : 24 * k + 24 ≤ 2 ^ 64 := by simp only [List.length_cons] at hL; omega
        have hsub : (p - (base + BitVec.ofNat 64 (24 * k))).toNat =
            (o + (2 ^ 64 - 24 * k)) % 2 ^ 64 := by
          rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 24 * k < 2 ^ 64), ho,
            BitVec.toNat_sub]
          have := base.isLt; have := p.isLt
          omega
        rw [hsub]
        by_cases hin : 24 * k ≤ o ∧ o < 24 * k + 24
        · have hc : (o + (2 ^ 64 - 24 * k)) % 2 ^ 64 = o - 24 * k := by omega
          rw [hc, ite_t (by omega : o - 24 * k < 24), ite_t hin]
          simp only [Option.map_some, Option.some_or, eByte]
          congr 2
          omega
        · have hc : ¬ (o + (2 ^ 64 - 24 * k)) % 2 ^ 64 < 24 := by omega
          rw [ite_f hc, ite_f hin]
          simp
    rw [hhead]
    simp only [List.length_cons] at hL ⊢
    by_cases h1 : 24 * k ≤ o ∧ o < 24 * k + 24
    · have h2 : ¬ (24 * (k + 1) ≤ o ∧ o < 24 * (k + 1 + L.length)) := by omega
      have h3 : 24 * k ≤ o ∧ o < 24 * (k + (L.length + 1)) := by omega
      rw [ite_f h2, ite_t h1, ite_t h3, show o / 24 - k = 0 by omega]
      simp
    · rw [ite_f h1, Option.none_or]
      by_cases h2 : 24 * (k + 1) ≤ o ∧ o < 24 * (k + 1 + L.length)
      · have h3 : 24 * k ≤ o ∧ o < 24 * (k + (L.length + 1)) := by omega
        rw [ite_t h2, ite_t h3, show o / 24 - k = (o / 24 - (k + 1)) + 1 by omega,
          List.getD_cons_succ]
      · have h3 : ¬ (24 * k ≤ o ∧ o < 24 * (k + (L.length + 1))) := by omega
        rw [ite_f h2, ite_f h3]

/-- **What `slotsWrite` puts at a byte**: the slots' byte, or the byte as it was. -/
theorem get?_slotsWrite (base : BitVec 64) (xs : Array (Option E)) (d : DataMem) (p : BitVec 64)
    (hs : 24 * xs.size ≤ 2 ^ 64) :
    (slotsWrite base xs d).get? p = (slotByte base xs p).or (d.get? p) := by
  unfold slotsWrite
  rw [get?_slots base p _ (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl) xs.toList 0 d
    (by rw [Array.length_toList]; omega)]
  unfold slotByte
  simp only [Nat.zero_add, Nat.mul_zero, Nat.zero_le, true_and, Nat.sub_zero, Array.length_toList]

/-- A byte past the slots is none of theirs. -/
theorem slotByte_out {base p : BitVec 64} {xs : Array (Option E)}
    (h : ¬ (p - base).toNat < 24 * xs.size) : slotByte base xs p = none := by
  unfold slotByte; rw [ite_f h]

/-- No slot written, no byte. -/
theorem slotByte_none {base p : BitVec 64} {n : Nat} :
    slotByte base (Array.replicate n none) p = none := by
  unfold slotByte
  split
  · simp only [Array.toList_replicate, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl
  · rfl

/-! ## The nine buffers -/

theorem slotByte_some {base p : BitVec 64} {xs : Array (Option E)} {x : UInt8}
    (h : slotByte base xs p = some x) :
    (p - base).toNat < 24 * xs.size ∧ ∃ v, xs[(p - base).toNat / 24]? = some (some v) := by
  unfold slotByte at h
  split at h
  · rename_i hlt
    refine ⟨hlt, ?_⟩
    cases hx : xs.toList.getD ((p - base).toNat / 24) none with
    | none => rw [hx] at h; cases h
    | some v =>
      refine ⟨v, ?_⟩
      rw [List.getD_eq_getElem?_getD, Array.getElem?_toList] at hx
      have hl : (p - base).toNat / 24 < xs.size := by omega
      rw [Array.getElem?_eq_getElem hl] at hx ⊢
      simpa using hx
  · cases h

theorem foldr_or_none {α : Type} {x : Option α} :
    ∀ {L : List (Option α)}, (∀ a ∈ L, a = none) → L.foldr Option.or x = x
  | [], _ => rfl
  | a :: L, h => by
    rw [List.foldr_cons, h a List.mem_cons_self, Option.none_or]
    exact foldr_or_none fun b hb ↦ h b (List.mem_cons_of_mem _ hb)

theorem foldr_or_indep {α : Type} (x x' : Option α) :
    ∀ {L : List (Option α)}, (∃ a ∈ L, a ≠ none) → L.foldr Option.or x = L.foldr Option.or x'
  | [], ⟨_, h, _⟩ => absurd h List.not_mem_nil
  | a :: L, ⟨b, hb, hne⟩ => by
    rw [List.foldr_cons, List.foldr_cons]
    cases a with
    | some _ => rfl
    | none =>
      rw [Option.none_or, Option.none_or]
      rcases List.mem_cons.mp hb with rfl | hb
      · exact absurd rfl hne
      · exact foldr_or_indep x x' ⟨b, hb, hne⟩

theorem mem_lvSlots {bases : Nat → Nat → BitVec 64} {lv : Levels} {p : BitVec 64} {a : Option UInt8} :
    a ∈ lvSlots bases lv p ↔ ∃ l < 3, ∃ s < 3, a = slotByte (bases l s) (lv.get l s) p := by
  constructor
  · intro h
    simp only [lvSlots, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h | h | h | h
    · exact ⟨2, by decide, 2, by decide, h⟩
    · exact ⟨1, by decide, 2, by decide, h⟩
    · exact ⟨0, by decide, 2, by decide, h⟩
    · exact ⟨2, by decide, 1, by decide, h⟩
    · exact ⟨1, by decide, 1, by decide, h⟩
    · exact ⟨0, by decide, 1, by decide, h⟩
    · exact ⟨2, by decide, 0, by decide, h⟩
    · exact ⟨1, by decide, 0, by decide, h⟩
    · exact ⟨0, by decide, 0, by decide, h⟩
  · rintro ⟨l, hl, s, hs, rfl⟩
    obtain rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 := by omega
    all_goals obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    all_goals simp [lvSlots, Levels.get]

/-- **The levels' bytes**: the first written of the nine buffers' bytes, or as it was. -/
theorem get?_lvWrite (bases : Nat → Nat → BitVec 64) (lv : Levels) (d : DataMem) (p : BitVec 64)
    (hs : ∀ l < 3, ∀ s < 3, 24 * (lv.get l s).size ≤ 2 ^ 64) :
    (lvWrite bases lv d).get? p = (lvSlots bases lv p).foldr Option.or (d.get? p) := by
  have z := fun l (hl : l < 3) s (hs' : s < 3) ↦ hs l hl s hs'
  have h00 : 24 * (lv.values 0).size ≤ 2 ^ 64 := z 0 (by decide) 0 (by decide)
  have h10 : 24 * (lv.fours 0).size ≤ 2 ^ 64 := z 1 (by decide) 0 (by decide)
  have h20 : 24 * (lv.sixteens 0).size ≤ 2 ^ 64 := z 2 (by decide) 0 (by decide)
  have h01 : 24 * (lv.values 1).size ≤ 2 ^ 64 := z 0 (by decide) 1 (by decide)
  have h11 : 24 * (lv.fours 1).size ≤ 2 ^ 64 := z 1 (by decide) 1 (by decide)
  have h21 : 24 * (lv.sixteens 1).size ≤ 2 ^ 64 := z 2 (by decide) 1 (by decide)
  have h02 : 24 * (lv.values 2).size ≤ 2 ^ 64 := z 0 (by decide) 2 (by decide)
  have h12 : 24 * (lv.fours 2).size ≤ 2 ^ 64 := z 1 (by decide) 2 (by decide)
  have h22 : 24 * (lv.sixteens 2).size ≤ 2 ^ 64 := z 2 (by decide) 2 (by decide)
  simp only [lvWrite, lvSlots, List.range_succ, List.range_zero, List.nil_append, List.foldl_cons,
    List.foldl_nil, List.foldl_append, List.foldr_cons, List.foldr_nil]
  rw [get?_slotsWrite _ _ _ _ h22, get?_slotsWrite _ _ _ _ h12, get?_slotsWrite _ _ _ _ h02,
    get?_slotsWrite _ _ _ _ h21, get?_slotsWrite _ _ _ _ h11, get?_slotsWrite _ _ _ _ h01,
    get?_slotsWrite _ _ _ _ h20, get?_slotsWrite _ _ _ _ h10, get?_slotsWrite _ _ _ _ h00]

/-! ## A task's levels keep their sizes -/

theorem size_chunkBlock (cols : Array (Array K)) (z0 len : Nat) (st : Levels × Stages) (blk : LeafBlock)
    (l s : Nat) : ((chunkBlock cols z0 len st blk).1.get l s).size = (st.1.get l s).size := by
  rw [chunkBlock_eq_parts]
  obtain rfl | rfl | ⟨l, rfl⟩ : l = 0 ∨ l = 1 ∨ ∃ l', l = l' + 2 := by
    rcases l with _ | _ | l <;> simp
  all_goals simp only [Levels.get]; split <;> rename_i h <;> simp only [size_writeAt, h]

theorem size_group (cols : Array (Array K)) (z0 len l s : Nat) :
    ∀ (grp : List LeafBlock) (st : Levels × Stages),
      ((grp.foldl (chunkBlock cols z0 len) st).1.get l s).size = (st.1.get l s).size
  | [], _ => rfl
  | b :: bs, st => by
    rw [List.foldl_cons, size_group cols z0 len l s bs, size_chunkBlock]

theorem size_chunks (cols : Array (Array K)) (grp : List LeafBlock) (len l s : Nat) :
    ∀ (zs : List Nat) (st : Levels × Stages),
      ((zs.foldl (fun st z0 ↦ grp.foldl (chunkBlock cols z0 len) st) st).1.get l s).size =
        (st.1.get l s).size
  | [], _ => rfl
  | z :: zs, st => by
    rw [List.foldl_cons, size_chunks cols grp len l s zs, size_group]

/-- **A task keeps the levels' sizes.** -/
theorem size_runTask (cols : Array (Array K)) (groups : List (List LeafBlock)) (lv : Levels)
    (task : Nat × Nat × Nat) (l s : Nat) : ((runTask cols groups lv task).get l s).size = (lv.get l s).size := by
  obtain ⟨g, a, b⟩ := task
  exact size_chunks cols _ _ l s _ _

theorem size_noLevels (lens : Nat → Nat) {l : Nat} (hl : l < 3) (s : Nat) :
    ((noLevels lens).get l s).size = lens s / 4 ^ l := by
  obtain rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 := by omega
  all_goals simp [noLevels, Levels.get]

theorem size_taskLv (y : LeavesJob) (t : Nat) {l : Nat} (hl : l < 3) (s : Nat) :
    ((taskLv y t).get l s).size = y.levelLen l s := by
  rw [taskLv, size_runTask, size_noLevels _ hl]; rfl

/-- A task past the tasks writes nothing: its range is empty. -/
theorem taskLv_out (y : LeavesJob) {t : Nat} (ht : y.tasks.length ≤ t) : taskLv y t = noLevels y.lens := by
  rw [taskLv, List.getD_eq_getElem?_getD, List.getElem?_eq_none ht]
  rfl

/-- No slot of fresh levels is written. -/
theorem slotByte_noLevels (lens : Nat → Nat) {l : Nat} (hl : l < 3) (s : Nat) (base p : BitVec 64) :
    slotByte base ((noLevels lens).get l s) p = none := by
  unfold slotByte
  split
  · obtain rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 := by omega
    all_goals simp [noLevels, Levels.get, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    all_goals split <;> rfl
  · rfl


end

end ProverX64V3Clmul.Pool.Leaves
