module

public import X86.Pilot.ToBytesPh0
public import X86.Pilot.ToBytesKit
public import X86.Pilot.ToBytesWalksA
public import X86.Sym
public import X86.Pilot.MallocKit
public import X86.Pilot.RustAlloc

/-!
# `write_phase`: the steps' kit

`shr1`, `shlN`: shifts of numbers. `Buf.slot`: a slice of an owned block, data memory, not wrapping, not data memory
at the entry (so apart from read-only bytes, `Buf.apart`). `dl_lt`: a distinct path is a path of the phase. `ugt`:
`cmp` above as a comparison of numbers.
-/

namespace X86.Pilot.ToBytes

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Cfg X86.Pilot.ToBytesSort

@[expose] public section

theorem shr1 {s : Nat} (hs : s < 2 ^ 64) :
    BinOp.apply .shr .W64 (BitVec.ofNat 64 s) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (s / 2) := by
  have h : shiftCount .W64 (BitVec.ofNat 64 1) = 1 := by decide
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, h]
  rw [show ∀ (y : BitVec 64) (n : Nat), y.ushiftRight n = y >>> n from fun _ _ => rfl, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hs]
  simp only [Nat.reducePow]
  omega

theorem shlN {s n : Nat} (hn : n < 64) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 s) (BitVec.ofNat 64 n) = BitVec.ofNat 64 (s * 2 ^ n) := by
  have h : shiftCount .W64 (BitVec.ofNat 64 n) = n := by rw [shiftCount_lit]; omega
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, h, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  rw [Nat.mod_mul_mod]

/-- `cmp a, b` then "above", as numbers. -/
theorem ugt (a b : BitVec 64) :
    (!CmpOp.apply .ult .W64 a b && !CmpOp.apply .eq .W64 a b) = decide (b.toNat < a.toNat) := by
  simp only [CmpOp.apply, low_W64, BitVec.ult]
  by_cases h : b.toNat < a.toNat
  · have h1 : ¬a.toNat < b.toNat := by omega
    have h2 : a ≠ b := fun e => by rw [e] at h; omega
    simp [h, h1, h2]
  · by_cases h' : a = b
    · simp [h']
    · have : a.toNat < b.toNat := by
        have : a.toNat ≠ b.toNat := fun e => h' (BitVec.eq_of_toNat_eq e)
        omega
      simp [h, this]

section
variable [AllocModel]

/-- A slice of an owned block. -/
theorem Buf.slot {m : MachineData} {d : DataMem} {q : BitVec 64} {n : Nat} (hb : Buf m d q n) {o l : Nat}
    (h : o + l ≤ n) (hl : 0 < l) :
    Mapped d (q + BitVec.ofNat 64 o) l ∧ NoWrap (q + BitVec.ofNat 64 o) l ∧
      ∀ i < l, m.dmem.get? (q + BitVec.ofNat 64 o + BitVec.ofNat 64 i) = none := by
  refine ⟨hb.map.shift h, hb.nw.shift h hl, fun i hi => ?_⟩
  rw [← add_ofNat_add]
  exact hb.fresh _ (by omega)

/-- A slice of an owned block apart from bytes data memory at the entry. -/
theorem Buf.apart {m : MachineData} {d : DataMem} {q : BitVec 64} {n : Nat} (hb : Buf m d q n) {o l : Nat}
    (h : o + l ≤ n) (hl : 0 < l) {a : BitVec 64} {k : Nat} (hm : Mapped m.dmem a k) (hk : 0 < k) :
    Apart (q + BitVec.ofNat 64 o) l a k :=
  let ⟨_, hnw, hf⟩ := hb.slot h hl
  fresh_apart hf hnw hm hl hk

omit [AllocModel] in
/-- A distinct path is one of the first `i` paths. -/
theorem dl_lt {m : MachineData} {p i j : Nat} (hj : j ∈ dlI m p i) : j < i :=
  (((ins_spec (key := pkey m p) i).2 j).mp hj).1

omit [AllocModel] in
theorem getD_mem {l : List Nat} {t : Nat} (ht : t < l.length) : l.getD t 0 ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]
  exact List.getElem_mem ht

omit [AllocModel] in
theorem getD_get {l : List Nat} {t : Nat} (ht : t < l.length) : l.getD t 0 = l[t] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]
  rfl

omit [AllocModel] in
theorem getD_bang (l : List Nat) (t : Nat) : l.getD t 0 = l[t]! := by
  rw [List.getD_eq_getElem?_getD, getElem!_def]
  cases l[t]? <;> rfl

omit [AllocModel] in
/-- The insertion's keys strictly increase. -/
theorem strict_dl (m : MachineData) (p i : Nat) :
    ToBytesSearch.StrictBelow (kAt m p (dlI m p i)) (dlI m p i).length := by
  intro a b hab hb
  have hinc := (ins_spec (key := pkey m p) i).1
  unfold kAt
  rw [getD_get (Nat.lt_trans hab hb), getD_get hb]
  exact List.pairwise_iff_getElem.mp hinc a b (Nat.lt_trans hab hb) hb hab

omit [AllocModel] in
/-- A path whose key is present leaves `distinct` as it was. -/
theorem dl_found {m : MachineData} {p i : Nat}
    (h : ∃ t < (dlI m p i).length, kAt m p (dlI m p i) t = pkey m p i) : dlI m p (i + 1) = dlI m p i := by
  obtain ⟨t, ht, he⟩ := h
  have hany : ((dlI m p i).any fun x => pkey m p x == pkey m p i) = true :=
    List.any_eq_true.mpr ⟨(dlI m p i).getD t 0, getD_mem ht, by rw [beq_iff_eq]; exact he⟩
  show distinctOf (pkey m p) (i + 1) = _
  rw [distinctOf_succ]
  unfold insOne
  simp only [hany, ↓reduceIte]

omit [AllocModel] in
/-- A path whose key is absent: no distinct path has it. -/
theorem dl_new {m : MachineData} {p i : Nat}
    (h : ¬∃ t < (dlI m p i).length, kAt m p (dlI m p i) t = pkey m p i) :
    ∀ x ∈ dlI m p i, pkey m p x ≠ pkey m p i := by
  intro x hx he
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hx
  exact h ⟨t, ht, by unfold kAt; rw [getD_get ht]; exact he⟩

omit [AllocModel] in
/-- Two cut points below `n` splitting the same indices are equal. -/
theorem eq_of_split {P : Nat → Prop} {n a b : Nat} (ha : ∀ t < n, t < a ↔ P t) (hb : ∀ t < n, t < b ↔ P t)
    (han : a ≤ n) (hbn : b ≤ n) : a = b := by
  refine Nat.le_antisymm (Classical.byContradiction fun h => ?_) (Classical.byContradiction fun h => ?_)
  · have := (hb b (by omega)).mpr ((ha b (by omega)).mp (by omega))
    omega
  · have := (ha a (by omega)).mpr ((hb a (by omega)).mp (by omega))
    omega

omit [AllocModel] in
theorem pA_succ (m : MachineData) (p i : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 56) (pA m p i) = pA m p (i + 1) := by
  simp only [BinOp.apply, low_W64, ext_W64, pA]
  rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2

omit [AllocModel] in
theorem ceq (a b : BitVec 64) : CmpOp.apply .eq .W64 a b = true ↔ a = b := by
  simp only [CmpOp.apply, low_W64, beq_iff_eq]

omit [AllocModel] in
theorem cult (a b : BitVec 64) : CmpOp.apply .ult .W64 a b = decide (a.toNat < b.toNat) := by
  simp only [CmpOp.apply, low_W64, BitVec.ult]

end

end

end X86.Pilot.ToBytes
