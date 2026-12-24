module

public import ProverAsm.Bus.X64.Products.Defs
public import ProverAsm.Runtime.Bytes

/-!
# A slot job's claim: what it writes

A `drain_into_slots` job (`SlotJobSpec`) runs a claim `c` as `y.slotEff val c (loopEff out c d)`
(`slotJobEff`): each task `i` of the claim writes its outputs (`out i`), then the worker's slot
takes the sum of its values and the tasks' values. Each task's outputs lie in its bytes `outW i` and
do not depend on memory (`OutLocal`): `fold_and_message_scalar`'s rows, `vertical::fold`'s groups,
nothing for the message jobs.

A claim writes its worker's slot, the `8 + 24·k` bytes the trampoline puts back (`SlotB`), and its
tasks' outputs (`slotW`, `slotJobEff_same`); the slot's bytes it writes read the slot alone
(`slotBytes_congr`), the outputs' nothing (`loopEff_agree`).
-/

namespace ProverAsm.Bus.X64.Products

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit LeanVM.Parameters

@[expose] public section

/-- The outputs of the tasks: task `i` changes only its bytes `outW i`, writes there what does not
depend on memory, and keeps mapped memory mapped. -/
structure OutLocal (out : Nat → DataMem → DataMem) (outW : Nat → BitVec 64 → Prop) : Prop where
  same : ∀ i d p, ¬ outW i p → (out i d).get? p = d.get? p
  fixed : ∀ i d d' p, outW i p → (out i d).get? p = (out i d').get? p
  kept : ∀ i d, Kept d (out i d)

namespace SlotView

/-- The bytes of slot `w` that the trampoline reads and writes: the tag word and `k` `F192`s. -/
def SlotB (y : SlotView) (w : Nat) (p : BitVec 64) : Prop := InRange (y.slot w) (8 + 24 * y.k) p

/-- The bytes the claim puts in its slot: the tag `1`, then the slot's values plus the tasks'. -/
def slotBytes (y : SlotView) (val : Nat → List E) (c : Claim) (d : DataMem) : List UInt8 :=
  LeanVM.Protocol.KeccakHash.wordBytes (1 : UInt64) ++
    ((List.range' c.start (c.stop - c.start)).foldl (fun acc i ↦ List.zipWith (· + ·) acc (val i))
      (y.vals d (y.slot c.worker))).flatMap E.toBytes

end SlotView

/-- A claim's effect in a `drain_into_slots` job. -/
def slotJobEff (y : SlotView) (val : Nat → List E) (out : Nat → DataMem → DataMem) (c : Claim)
    (d : DataMem) : DataMem :=
  y.slotEff val c (loopEff out c d)

/-- The bytes a claim writes: its worker's slot and its tasks' outputs. -/
def slotW (y : SlotView) (outW : Nat → BitVec 64 → Prop) (c : Claim) (p : BitVec 64) : Prop :=
  y.SlotB c.worker p ∨ ∃ i, c.start ≤ i ∧ i < c.stop ∧ outW i p

end

public section

theorem off_add (a : BitVec 64) (i j : Nat) : off a i + BitVec.ofNat 64 j = off a (i + j) := by
  rw [off, off, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem inRange_off_self {a : BitVec 64} {n i : Nat} (hi : i < n) : InRange a n (off a i) := by
  unfold InRange off
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi

/-! ## Bytes written -/

theorem get?_putBytes (d : DataMem) (a p : BitVec 64) (bs : List UInt8) (h : bs.length ≤ 2 ^ 64) :
    (putBytes d a bs).get? p =
      if (p - a).toNat < bs.length then some (bs.getD (p - a).toNat 0) else d.get? p :=
  get?_writeBytes d a p _ _ h

theorem kept_putBytes (d : DataMem) (a : BitVec 64) (bs : List UInt8) : Kept d (putBytes d a bs) :=
  kept_writeBytes _ _ _ _

/-! ## The loop over a claim's tasks -/

section
variable {out : Nat → DataMem → DataMem} {outW : Nat → BitVec 64 → Prop}

theorem foldl_agree (h : OutLocal out outW) (p : BitVec 64) :
    ∀ (l : List Nat) (d d' : DataMem), d.get? p = d'.get? p →
      (l.foldl (fun d i ↦ out i d) d).get? p = (l.foldl (fun d i ↦ out i d) d').get? p
  | [], _, _, hp => hp
  | i :: l, d, d', hp => by
    refine foldl_agree h p l _ _ ?_
    by_cases hw : outW i p
    · exact h.fixed i d d' p hw
    · rw [h.same i d p hw, h.same i d' p hw, hp]

theorem foldl_same (h : OutLocal out outW) (p : BitVec 64) :
    ∀ (l : List Nat) (d : DataMem), (∀ i ∈ l, ¬ outW i p) →
      (l.foldl (fun d i ↦ out i d) d).get? p = d.get? p
  | [], _, _ => rfl
  | i :: l, d, hl => by
    rw [List.foldl_cons, foldl_same h p l _ fun j hj ↦ hl j (List.mem_cons_of_mem _ hj),
      h.same i d p (hl i List.mem_cons_self)]

theorem foldl_kept (h : OutLocal out outW) :
    ∀ (l : List Nat) (d : DataMem), Kept d (l.foldl (fun d i ↦ out i d) d)
  | [], _ => fun _ hp ↦ hp
  | i :: l, d => fun p hp ↦ foldl_kept h l _ p (h.kept i d p hp)

/-- The loop's bytes agree where the memories agree. -/
theorem loopEff_agree (h : OutLocal out outW) (c : Claim) {d d' : DataMem} {p : BitVec 64}
    (hp : d.get? p = d'.get? p) : (loopEff out c d).get? p = (loopEff out c d').get? p :=
  foldl_agree h p _ d d' hp

/-- The loop changes only its tasks' outputs. -/
theorem loopEff_same (h : OutLocal out outW) (c : Claim) (d : DataMem) {p : BitVec 64}
    (hp : ¬ ∃ i, c.start ≤ i ∧ i < c.stop ∧ outW i p) : (loopEff out c d).get? p = d.get? p :=
  foldl_same h p _ d fun i hi hw ↦ by
    rw [List.mem_range'_1] at hi
    exact hp ⟨i, hi.1, by omega, hw⟩

theorem loopEff_kept (h : OutLocal out outW) (c : Claim) (d : DataMem) : Kept d (loopEff out c d) :=
  foldl_kept h _ d

end

/-! ## The slot -/

namespace SlotView

variable {y : SlotView}

/-- A slot's values read its `8 + 24·k` bytes. -/
theorem vals_congr {d d' : DataMem} {a : BitVec 64}
    (h : ∀ p, InRange a (8 + 24 * y.k) p → d.get? p = d'.get? p) : y.vals d a = y.vals d' a := by
  have hb : ∀ o, o + 8 ≤ 8 + 24 * y.k → wordOf d (off a o) 8 = wordOf d' (off a o) 8 := fun o ho ↦
    wordOf_congr fun i hi ↦ by rw [off_add]; exact h _ (inRange_off_self (by omega))
  have h8 : wordOf d a 8 = wordOf d' a 8 := by
    have := hb 0 (by omega)
    rwa [off, BitVec.add_zero] at this
  have he : ∀ j < y.k, eOf d (off a (8 + 24 * j)) = eOf d' (off a (8 + 24 * j)) := fun j hj ↦ by
    have h0 := hb (8 + 24 * j) (by omega)
    have h1 := hb (8 + 24 * j + 8) (by omega)
    have h2 := hb (8 + 24 * j + 16) (by omega)
    have e1 : off (off a (8 + 24 * j)) 8 = off a (8 + 24 * j + 8) := by
      rw [off, off_add]
    have e2 : off (off a (8 + 24 * j)) 16 = off a (8 + 24 * j + 16) := by
      rw [off, off_add]
    simp only [eOf, h0, e1, e2, h1, h2]
  unfold vals
  rw [h8]
  split
  · exact List.map_congr_left fun j hj ↦ he j (List.mem_range.mp hj)
  · rfl

theorem length_vals (d : DataMem) (a : BitVec 64) : (y.vals d a).length = y.k := by
  unfold vals; split <;> simp

theorem length_foldl_zipWith (val : Nat → List E) :
    ∀ (l : List Nat) (acc : List E),
      (l.foldl (fun acc i ↦ List.zipWith (· + ·) acc (val i)) acc).length ≤ acc.length
  | [], _ => le_refl _
  | i :: l, acc => by
    rw [List.foldl_cons]
    exact (length_foldl_zipWith val l _).trans (by rw [List.length_zipWith]; omega)

theorem length_flatMap_toBytes : ∀ l : List E, (l.flatMap E.toBytes).length = 24 * l.length
  | [] => rfl
  | x :: l => by
    rw [List.flatMap_cons, List.length_append, length_flatMap_toBytes l, List.length_cons]
    simp [E.toBytes, K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]
    omega

theorem length_slotBytes (val : Nat → List E) (c : Claim) (d : DataMem) :
    (y.slotBytes val c d).length ≤ 8 + 24 * y.k := by
  have h := length_foldl_zipWith val (List.range' c.start (c.stop - c.start)) (y.vals d (y.slot c.worker))
  rw [length_vals] at h
  unfold slotBytes
  rw [List.length_append, length_flatMap_toBytes]
  simp [LeanVM.Protocol.KeccakHash.wordBytes]
  omega

theorem slotEff_eq (val : Nat → List E) (c : Claim) (d : DataMem) :
    y.slotEff val c d = putBytes d (y.slot c.worker) (y.slotBytes val c d) := rfl

/-- **The claim's slot write**: its slot's bytes, the rest as before. -/
theorem get?_slotEff (hk : 8 + 24 * y.k < 2 ^ 64) (val : Nat → List E) (c : Claim) (d : DataMem)
    (p : BitVec 64) :
    (y.slotEff val c d).get? p =
      if (p - y.slot c.worker).toNat < (y.slotBytes val c d).length then
        some ((y.slotBytes val c d).getD (p - y.slot c.worker).toNat 0)
      else d.get? p := by
  rw [slotEff_eq, get?_putBytes _ _ _ _ (by have := length_slotBytes (y := y) val c d; omega)]

theorem slotEff_same (hk : 8 + 24 * y.k < 2 ^ 64) (val : Nat → List E) (c : Claim) (d : DataMem)
    {p : BitVec 64} (hp : ¬ y.SlotB c.worker p) : (y.slotEff val c d).get? p = d.get? p := by
  rw [get?_slotEff hk, ite_eq_right fun h ↦ hp (by
    have := length_slotBytes (y := y) val c d
    unfold SlotB InRange; omega)]

/-- The slot's bytes read only the slot. -/
theorem slotBytes_congr (val : Nat → List E) (c : Claim) {d d' : DataMem}
    (h : ∀ p, y.SlotB c.worker p → d.get? p = d'.get? p) : y.slotBytes val c d = y.slotBytes val c d' := by
  unfold slotBytes
  rw [vals_congr h]

end SlotView

section
variable {y : SlotView} {val : Nat → List E} {out : Nat → DataMem → DataMem}
  {outW : Nat → BitVec 64 → Prop}

/-- A claim writes only its slot and its tasks' outputs. -/
theorem slotJobEff_same (hk : 8 + 24 * y.k < 2 ^ 64) (h : OutLocal out outW) (c : Claim) (d : DataMem)
    {p : BitVec 64} (hp : ¬ slotW y outW c p) : (slotJobEff y val out c d).get? p = d.get? p := by
  unfold slotJobEff
  rw [SlotView.slotEff_same hk _ _ _ fun h ↦ hp (.inl h), loopEff_same h c d fun h ↦ hp (.inr h)]

theorem slotJobEff_kept (h : OutLocal out outW) (c : Claim) (d : DataMem) :
    Kept d (slotJobEff y val out c d) :=
  fun p hp ↦ kept_putBytes _ _ _ p (loopEff_kept h c d p hp)

/-- What a claim writes depends on its slot alone, when no task writes the slot. -/
theorem slotJobEff_agree (hk : 8 + 24 * y.k < 2 ^ 64) (h : OutLocal out outW)
    (c : Claim) (hsl : ∀ i p, outW i p → ¬ y.SlotB c.worker p) {d d' : DataMem}
    (hdd : ∀ p, slotW y outW c p → d.get? p = d'.get? p) {p : BitVec 64} (hp : slotW y outW c p) :
    (slotJobEff y val out c d).get? p = (slotJobEff y val out c d').get? p := by
  unfold slotJobEff
  have hsb : ∀ q, y.SlotB c.worker q → (loopEff out c d).get? q = (loopEff out c d').get? q :=
    fun q hq ↦ by
      rw [loopEff_same h c d fun ⟨i, _, _, hw⟩ ↦ hsl i q hw hq,
        loopEff_same h c d' fun ⟨i, _, _, hw⟩ ↦ hsl i q hw hq]
      exact hdd q (.inl hq)
  rw [SlotView.get?_slotEff hk, SlotView.get?_slotEff hk, SlotView.slotBytes_congr val c hsb]
  split
  · rfl
  · by_cases hs : y.SlotB c.worker p
    · exact hsb p hs
    · exact loopEff_agree h c (hdd p hp)

end

end

end ProverAsm.Bus.X64.Products
