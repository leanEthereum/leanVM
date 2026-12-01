module

public import X86.Pilot.NC3Kit

/-!
# `product::polynomial`'s pool task (`New_call_3`): the prologue and the exit

From the entry through the pushes and the frame's alignment (`wE`), the page probes, the closure's words and the
broadcast constant (`wP`) to the first item's head, or the exit for an empty range; the exit (`wX`). An item's output
kept by writes missing it (`oo_keep`).
-/

namespace X86.Pilot.NC3Entry

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_b312df2e X86.Pilot.NC3Walks X86.Pilot.NC3Model
open X86.Pilot.NC3Kit

@[expose] public section

variable [AllocModel]

omit [AllocModel] in
/-- A word's bytes of a range that does not wrap. -/
theorem in_word {a : BitVec 64} {n o j : Nat} (ha : NoWrap a n) (ho : o + 8 ≤ n) (hj : j < 8) :
    InRange a n (a + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
  unfold NoWrap at ha
  rw [inRange_iff ha, toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
    toNat_add_ofNat _ _ (by omega)]
  omega

/-- A fresh block, through a change that keeps data memory. -/
theorem nb_kept {d0 d d' : DataMem} {p : BitVec 64} {n : Nat} (h : NB d0 d p n) (hk : Kept d d') : NB d0 d' p n :=
  ⟨h.ne, h.nw, h.map.of_kept hk, h.rg, h.fresh⟩

/-- **An item's output**, through writes missing its slot and its blocks. -/
theorem oo_keep {c : Cf} {m : MachineData} {i : Nat} {d d' : DataMem} (h : OutOk c m i d)
    (hsn : NoWrap (slotA m i) 48) {X : BitVec 64 → Prop} (hf : SameOutside d d' X) (hk : Kept d d')
    (hX : ∀ q, X q → ¬InRange (slotA m i) 48 q ∧
      (word d (slotA m i) = 38400 → ¬InRange (word d (slotA m i + BitVec.ofNat 64 8)) 307200 q) ∧
      ¬InRange (word d (slotA m i + BitVec.ofNat 64 32)) 49152 q) : OutOk c m i d' := by
  have hs : ∀ o, o + 8 ≤ 48 → word d' (slotA m i + BitVec.ofNat 64 o) = word d (slotA m i + BitVec.ofNat 64 o) :=
    fun o ho => hf.word fun j hj hq => (hX _ hq).1 (in_word hsn ho hj)
  have hs0 : word d' (slotA m i) = word d (slotA m i) := by
    have := hs 0 (by decide)
    rwa [BitVec.add_zero] at this
  have hsp := h.sums
  have hsv : ∀ w < 6144, word d' (word d (slotA m i + BitVec.ofNat 64 32) + BitVec.ofNat 64 (8 * w)) =
      word d (word d (slotA m i + BitVec.ofNat 64 32) + BitVec.ofNat 64 (8 * w)) := fun w hw =>
    hf.word fun j hj hq => (hX _ hq).2.2 (in_word hsp.nw (by omega) hj)
  refine ⟨(hs 24 (by decide)).trans h.w24, (hs 40 (by decide)).trans h.w40, by rw [hs 16 (by decide), hs0]; exact h.len,
    ?_, by rw [hs 32 (by decide)]; exact nb_kept hsp hk, by rw [hs 32 (by decide)]; exact h.sal,
    fun w hw => by rw [hs 32 (by decide), hsv w hw]; exact h.sv w hw⟩
  rw [hs0, hs 8 (by decide)]
  exact h.bits.imp id fun ⟨a, b, c⟩ => ⟨a, b, nb_kept c hk⟩

section
variable [XHostV]

/-- The stack region's first `KN` bytes. -/
theorem inT0 {m : MachineData} (hpre : Pre m) {p : BitVec 64}
    (h : (T0 m).toNat ≤ p.toNat ∧ p.toNat < (T0 m).toNat + stack + 43856) : InRange (T0 m) KN p := by
  obtain ⟨-, -, -, -, -, h5⟩ := gp hpre
  unfold KN
  have h6 : (T0 m).toNat + stack + 43856 ≤ 2 ^ 64 := Nat.le_trans (Nat.add_le_add_left (by decide) _) h5
  exact (inRange_iff (n := stack + 43856) (by rw [← Nat.add_assoc]; exact h6)).mpr
    ⟨h.1, by rw [← Nat.add_assoc]; exact h.2⟩

/-! ## The prologue -/

omit [AllocModel] in
omit [AllocModel] [XHostV] in
theorem rsp_prologue (m : MachineData) :
    BinOp.apply .sub .W64 (BinOp.apply .and .W64 (SA m) (BitVec.ofNat 64 18446744073709551584))
      (BitVec.ofNat 64 32) = F m + BitVec.ofNat 64 35552 := by
  simp only [BinOp.apply, low_W64, ext_W64]
  unfold F
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits]
  generalize (SA m &&& BitVec.ofNat 64 18446744073709551584).toNat = a
  omega

/-! ## The exit -/

end

end

end X86.Pilot.NC3Entry
