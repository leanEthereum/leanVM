module

public import X86.Pilot.TfBCuts
public import X86.Pilot.SpecExtendTail

/-!
# `transform_block`: numbers and frames

The stack's numbers (`Geo`), a range inside the window (`Pre.win`), the read-only ranges kept (`Ap.notFr`,
`Ap.word`), the hasher's digests kept (`leafH_congr`).
-/

namespace X86.Pilot.TfB

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.TransformCache X86.Pilot.LeafHash

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- The stack's numbers. -/
structure Geo (m : MachineData) : Prop where
  sp : wsz m ≤ (rspOf m).toNat
  top : (rspOf m).toNat + 40 ≤ 2 ^ 64
  w : (W m).toNat = (rspOf m).toNat - wsz m
  b : (Bm m).toNat = (rspOf m).toNat - 176
  ws : 176 * rOf m + stack + 8192 = wsz m

theorem Pre.geo {m : MachineData} (h : Pre m) : Geo m := by
  have h0 := h.sp
  have h1 := h.wNw
  unfold NoWrap wN at h1
  have e1 : (W m).toNat = (rspOf m).toNat - wsz m := toNat_below h0
  have h2 : 176 ≤ wsz m := by unfold wsz; omega
  refine ⟨h0, by omega, e1, ?_, rfl⟩
  exact toNat_below (c := 176) (by omega)

/-- A range within the window: data memory, not wrapping, apart from the registry, the block and `out`. -/
theorem Pre.win {m : MachineData} (h : Pre m) {b : BitVec 64} {k : Nat} (h1 : (W m).toNat ≤ b.toNat)
    (h2 : b.toNat + k ≤ (W m).toNat + wN m) :
    Mapped m.dmem b k ∧ NoWrap b k ∧ Apart b k base size ∧ Apart b k (blkOf m) (8 * lenOf m) ∧
      Apart b k (outOf m) (oN m) :=
  ⟨mapped_sub h.wMap h.wNw h1 h2, SpecExtend.nw_in h.wNw h2, SpecExtend.apart_in h.wG h1 h2,
    SpecExtend.apart_in h.bW.symm h1 h2, SpecExtend.apart_in h.oW.symm h1 h2⟩

/-- A read-only range's bytes are outside `Fr`. -/
theorem Ap.notFr {m : MachineData} (hp : Pre m) {a : BitVec 64} {n : Nat} (h : Ap m a n) {i : Nat} (hi : i < n) :
    ¬Fr m (a + BitVec.ofNat 64 i) := by
  rintro (h1 | h1 | h1 | h1 | h1)
  · exact not_inRange_of_apart h.b h.nw hp.bNw hi h1
  · exact not_inRange_of_apart h.o h.nw hp.oNw hi h1
  · have hw : wsz m ≤ wN m := by unfold wN; omega
    exact not_inRange_of_apart (h.w.mono (Nat.le_refl _) hw) h.nw (hp.wNw.mono hw) hi h1
  · exact not_inRange_of_apart h.g h.nw base_nw hi h1
  · have := h.map i hi
    rw [h1] at this
    exact absurd this (by decide)

/-- A read-only word kept. -/
theorem Ap.word {m : MachineData} (hp : Pre m) {a : BitVec 64} {n : Nat} (h : Ap m a n) {d : DataMem}
    (hf : SameOutside m.dmem d (Fr m)) {o : Nat} (ho : o + 8 ≤ n) :
    X86.word d (a + BitVec.ofNat 64 o) = X86.word m.dmem (a + BitVec.ofNat 64 o) :=
  hf.word fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h.notFr hp (by omega)

/-- A read-only range's bytes kept. -/
theorem Ap.bytes {m : MachineData} (hp : Pre m) {a : BitVec 64} {n : Nat} (h : Ap m a n) {d : DataMem}
    (hf : SameOutside m.dmem d (Fr m)) :
    ∀ i < n, d.get? (a + BitVec.ofNat 64 i) = m.dmem.get? (a + BitVec.ofNat 64 i) :=
  fun _ hi => hf _ (h.notFr hp hi)

omit [XHostV] in
/-- A read-only range is still data memory. -/
theorem Ap.mapped {m : MachineData} {a : BitVec 64} {n : Nat} (h : Ap m a n) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d a n := h.map.of_kept hk

end

/-! ## The digests -/

/-- A digest depends on the hasher's 216 bytes and its row's bytes only. -/
theorem leafH_congr {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X) {s r : BitVec 64} {i : Nat}
    (hs : ∀ o < 216, ¬X (s + BitVec.ofNat 64 o))
    (hr : ∀ o < rbOf d s, ¬X (r + BitVec.ofNat 64 (rbOf d s * i) + BitVec.ofNat 64 o)) :
    leafH d' s r i = leafH d s r i := by
  have hw : ∀ o, o + 8 ≤ 216 → X86.word d' (s + BitVec.ofNat 64 o) = X86.word d (s + BitVec.ofNat 64 o) :=
    fun o ho => hf.word fun t ht => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hs _ (by omega)
  have hrb : rbOf d' s = rbOf d s := by unfold rbOf; rw [hw 200 (by omega)]
  have him : imOf d' s = imOf d s := by unfold imOf; rw [hw 208 (by omega)]
  have hl : X86.Pilot.KeccakF.lanesAt d' s = X86.Pilot.KeccakF.lanesAt d s :=
    congrArg Vector.ofFn (funext fun j => congrArg UInt64.ofBitVec (hw _ (by have := j.isLt; omega)))
  unfold leafH leafL
  rw [hl, hrb, him, SameOutside.bytesOf hf hr]

end

end X86.Pilot.TfB
