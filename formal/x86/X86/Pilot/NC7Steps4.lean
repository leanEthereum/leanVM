module

public import X86.Pilot.NC7Steps3
public import X86.Sym.ByteChain

/-!
# `New_call_7`: the precondition the steps use, and what keeps the slots done

`PreA`: `Pre` with the closure's three targets apart (distinct references; a walk's regions are disjoint). A slot
done stays done through a step whose writes miss the slots and their blocks (`Done.keep`): bytes of the frame and
windows, the registry, or bytes not data memory (`Out`).
-/

namespace X86.Pilot.NC7Steps4

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.NC7Inv1 X86.Pilot.NC7Steps3

@[expose] public section

variable [XHostV] [AllocModel]

/-- The precondition, with `&depth`, `&inputs`, `&keep` apart. -/
structure PreA (m : MachineData) : Prop extends Pre m where
  dI : Apart (depthP m) 8 (inpP m) 32
  dK : Apart (depthP m) 8 (keepP m) 1
  iK : Apart (inpP m) 32 (keepP m) 1

omit [XHostV] [AllocModel] in
/-- A word of zero bytes is zero. -/
theorem word_zero {d : DataMem} {a : BitVec 64} (hm : Mapped d a 8)
    (hz : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some 0) : word d a = 0 := by
  rw [word_eq hm, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  simp only [List.map_cons, List.map_nil, hz 0 (by decide), hz 1 (by decide), hz 2 (by decide), hz 3 (by decide),
    hz 4 (by decide), hz 5 (by decide), hz 6 (by decide), hz 7 (by decide), Option.getD_some]
  rfl

omit [XHostV] [AllocModel] in
/-- A byte's one-byte load, as a byte. -/
theorem byte1 {d : DataMem} {a : BitVec 64} (hm : Mapped d a 1) : byteOf (wordN d a 1) 0 = (d.get? a).getD 0 := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hm 0 (by decide))
  rw [BitVec.add_zero] at hb
  have h := loadInt_of_get? d a 1 (fun _ => b) fun i hi => by
    obtain rfl : i = 0 := by omega
    rw [BitVec.add_zero, hb]
  unfold byteOf wordN
  rw [h, hb]
  simp only [List.range_one, List.map_cons, List.map_nil, Int.ofBytes, List.foldr_cons, List.foldr_nil, Int.zero_mul,
    Int.zero_add, Option.getD_some, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
  have := b.toNat_lt
  rw [Nat.mod_eq_of_lt (by omega), Nat.mul_zero, Nat.pow_zero, Nat.div_one, UInt8.ofNat_toNat]

omit [XHostV] [AllocModel] in
/-- A byte of a mapped range is data memory. -/
theorem mapped_in {d : DataMem} {a q : BitVec 64} {n : Nat} (hm : Mapped d a n) (h : InRange a n q) :
    (d.get? q).isSome := by
  have := hm _ h
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this

omit [XHostV] [AllocModel] in
/-- Slot `g'`'s bytes from the range's first slot. -/
theorem slot_add {m : MachineData} {g' : Nat} (hs : sOf m ≤ g') (o : Nat) :
    slot m g' + BitVec.ofNat 64 o = slot m (sOf m) + BitVec.ofNat 64 (24 * (g' - sOf m) + o) := by
  unfold slot
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  congr 2
  omega

/-- Where a step may write without touching a done slot: the frame and windows, the registry, bytes not data
memory. -/
def Out (m : MachineData) (d : DataMem) (q : BitVec 64) : Prop :=
  InRange (WB m) (WIN + 41712) q ∨ InRange base size q ∨ d.get? q = none

/-- The slots' bytes are not `Out`. -/
theorem slot_out {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) {i : Nat}
    (hi : i < 24 * (eOf m - sOf m)) : ¬Out m d (slot m (sOf m) + BitVec.ofNat 64 i) := by
  rintro (h | h | h)
  · exact not_inRange_of_apart hpre.fO.symm hpre.oNw hpre.fNw hi (h.mono (by omega))
  · exact not_inRange_of_apart hpre.oR hpre.oNw base_nw hi h
  · have := hk _ (hpre.oMap i hi)
    rw [h] at this
    exact absurd this (by decide)

/-- A block's bytes are not `Out`. -/
theorem blk_out {m : MachineData} (hpre : Pre m) {d : DataMem} {p : BitVec 64} {n : Nat} (hb : Blk m d p n) {i : Nat}
    (hi : i < n) : ¬Out m d (p + BitVec.ofNat 64 i) := by
  rintro (h | h | h)
  · have := mapped_in hpre.fMap (h.mono (by omega))
    rw [hb.fresh i hi] at this
    exact absurd this (by decide)
  · exact not_inRange_of_apart hb.rg hb.nw base_nw hi h
  · have := hb.map i hi
    rw [h] at this
    exact absurd this (by decide)

/-- **A slot done stays done** through a change at `Out` bytes that keeps its block's registry entry. -/
theorem Done.keep {m : MachineData} (hpre : Pre m) {d d' : DataMem} (hkm : Kept m.dmem d) {g' : Nat}
    (hD : Done m g' d) (h1 : sOf m ≤ g') (h2 : g' < eOf m) {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ q, X q → Out m d q) (hk : Kept d d')
    (hl : live d' (word d (slot m g' + BitVec.ofNat 64 8)) = live d (word d (slot m g' + BitVec.ofNat 64 8))) :
    Done m g' d' := by
  have hs : ∀ o, o < 24 → ¬X (slot m g' + BitVec.ofNat 64 o) := fun o ho h => by
    rw [slot_add h1] at h
    exact slot_out hpre hkm (by
      have : 24 * (g' - sOf m) + 24 ≤ 24 * (eOf m - sOf m) := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
      omega) (hX _ h)
  have hw : ∀ o, o + 8 ≤ 24 → word d' (slot m g' + BitVec.ofNat 64 o) = word d (slot m g' + BitVec.ofNat 64 o) :=
    fun o ho => hf.word fun i hi h => hs (o + i) (by omega)
      (by rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h; exact h)
  have hc := hw 0 (by decide)
  rw [BitVec.add_zero] at hc
  have hp := hw 8 (by decide)
  have hb := hD.blk
  refine ⟨hc.trans hD.cap, (hw 16 (by decide)).trans hD.len, ?_, fun j hj => ?_⟩
  · rw [hp]
    exact ⟨hb.ne, hb.nw, hb.map.of_kept hk, hb.rg, hb.fresh, hl.trans hb.lv⟩
  · rw [hp, ← hD.val j hj]
    exact hf.word fun i hi h => blk_out hpre hb (i := 8 * j + i) (by omega)
      (hX _ (by rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h; exact h))

end

end X86.Pilot.NC7Steps4
