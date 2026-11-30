module

public import X86.Pilot.ToBytesPhKit

/-!
# `write_phase`'s levels: the kit

`LFr m d d'`: `d'` differs from `d` only at bytes that were data memory at the entry, off the output vector's header
and the registry (a walk's frame writes, `lfr`). Owned blocks, `distinct` and `nodes` survive it (`Buf.lkeep`,
`DV.lkeep`, `NB.lkeep`).
-/

namespace X86.Pilot.ToBytes

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Cfg X86.Pilot.ToBytesSort

@[expose] public section

theorem lofNat_eq {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b :=
  ⟨fun h => by
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at this
    rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this, fun h => by rw [h]⟩

theorem ladd40 (nb : BitVec 64) (x : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 40) (nb + BitVec.ofNat 64 x) = nb + BitVec.ofNat 64 (x + 40) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]

section
variable [AllocModel]

/-- A change at bytes data memory at the entry, off the vector's header and the registry. -/
def LFr (m : MachineData) (d d' : DataMem) : Prop :=
  ∃ X : BitVec 64 → Prop, SameOutside d d' X ∧
    ∀ x, X x → (m.dmem.get? x).isSome ∧ ¬InRange (V G m) 24 x ∧ ¬InRange base size x

omit [AllocModel] in
theorem lin_self {a : BitVec 64} {n i : Nat} (hnw : NoWrap a n) (hi : i < n) :
    InRange a n (a + BitVec.ofNat 64 i) := by
  unfold NoWrap at hnw
  rw [inRange_iff hnw, toNat_add_ofNat _ _ (by omega)]
  omega

/-- **A walk's frame writes** are such a change. -/
theorem lfr [Labels] {m d : MachineData} (h : Win G m) {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} {st : MachineState} (hm : Match (Env.ofMachine d R vars ret) S st.data)
    (hwf : (Env.ofMachine d R vars ret).WF) {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true)
    (hr : R[0]? = some (B G m, 288)) (hl : limOk lim = true) : LFr m d.dmem st.data.dmem := by
  have hf := frR hm hwf hw (r := 0) hr (List.all_eq_true.mpr fun p hp => by
    simp only [beq_iff_eq]
    exact (limOk_mem hl hp).1)
  refine ⟨_, hf, fun q ⟨p, hp, h1, h2⟩ => ?_⟩
  obtain ⟨-, l1, l2, l3⟩ := limOk_mem hl hp
  have := inWinT h (q := q) (by omega) (by omega) (by omega)
  exact ⟨this.2.1, this.2.2.1, this.2.2.2⟩

theorem LFr.trans {m : MachineData} {d1 d2 d3 : DataMem} (h1 : LFr m d1 d2) (h2 : LFr m d2 d3) : LFr m d1 d3 := by
  obtain ⟨X1, f1, g1⟩ := h1
  obtain ⟨X2, f2, g2⟩ := h2
  exact ⟨fun x => X1 x ∨ X2 x, f1.trans f2, fun x hx => hx.elim (g1 x) (g2 x)⟩

/-- The header's 24 bytes do not wrap. -/
theorem lvNw {m : MachineData} (h : Win G m) : NoWrap (V G m) 24 := by
  obtain ⟨hB, -, hE, -, hV⟩ := gT h
  unfold NoWrap
  omega

/-- **An owned block through such a change.** -/
theorem Buf.lkeep {m : MachineData} (h : Win G m) {d d' : DataMem} {q : BitVec 64} {n : Nat} (hb : Buf m d q n)
    (hc : LFr m d d') : Buf m d' q n := by
  obtain ⟨X, hf, hX⟩ := hc
  have hq : ∀ i < n, ¬X (q + BitVec.ofNat 64 i) := fun i hi hx => by
    have := (hX _ hx).1
    rw [hb.fresh i hi] at this
    exact absurd this (by decide)
  have hV : ∀ o, o + 8 ≤ 24 → word d' (V G m + BitVec.ofNat 64 o) = word d (V G m + BitVec.ofNat 64 o) :=
    fun o ho => hf.word fun j hj hx => (hX _ hx).2.1 (by rw [← add_ofNat_add]; exact lin_self (lvNw h) (by omega))
  have hc0 : capW d' (V G m) = capW d (V G m) := by
    have := hV 0 (by decide)
    rw [BitVec.add_zero] at this
    unfold capW
    rw [this]
  have hp0 : ptrW d' (V G m) = ptrW d (V G m) := hV 8 (by decide)
  refine ⟨hb.nz, ?_, fun i hi => by rw [hf _ (hq i hi)]; exact hb.map i hi, hb.nw, hb.reg, hb.fresh, ?_⟩
  · rw [live_congr (d := d) (d' := d') fun i hi => hf _ fun hx => (hX _ hx).2.2 (lin_self base_nw hi)]
    exact hb.lv
  · rw [hc0, hp0]
    exact hb.out

theorem LFr.word {m : MachineData} {d d' : DataMem} (hc : LFr m d d') {a : BitVec 64}
    (ha : ∀ i < 8, m.dmem.get? (a + BitVec.ofNat 64 i) = none) : word d' a = word d a := by
  obtain ⟨X, hf, hX⟩ := hc
  exact hf.word fun i hi hx => by have := (hX _ hx).1; rw [ha i hi] at this; exact absurd this (by decide)

theorem LFr.bytes {m : MachineData} {d d' : DataMem} (hc : LFr m d d') {a : BitVec 64} {n : Nat}
    (ha : ∀ i < n, m.dmem.get? (a + BitVec.ofNat 64 i) = none) : bytesOf d' a n = bytesOf d a n := by
  obtain ⟨X, hf, hX⟩ := hc
  exact bytesOf_congr hf fun i hi hx => by have := (hX _ hx).1; rw [ha i hi] at this; exact absurd this (by decide)

/-- **`distinct` through such a change.** -/
theorem DV.lkeep {m : MachineData} (h : Win G m) {p : Nat} {c q : BitVec 64} {dl : List Nat} {d d' : DataMem}
    (hv : DV m p c q dl d) (hc : LFr m d d') : DV m p c q dl d' := by
  refine ⟨hv.le, hv.cap, fun h0 => (hv.buf h0).lkeep h hc, fun j hj => ?_⟩
  have hb := hv.buf (by have := hv.le; omega)
  have hl := hv.le
  rw [hc.word fun i hi => by rw [← add_ofNat_add]; exact hb.fresh _ (by omega)]
  exact hv.el j hj

/-- A node of `nodes` through such a change. -/
theorem NodeAt.lkeep {m : MachineData} {d d' : DataMem} {a : BitVec 64} {v : Nat × List UInt8} (hn : NodeAt d a v)
    (hc : LFr m d d') (ha : ∀ i < 40, m.dmem.get? (a + BitVec.ofNat 64 i) = none) : NodeAt d' a v :=
  ⟨by rw [hc.word fun i hi => ha i (by omega)]; exact hn.key,
    by rw [hc.bytes fun i hi => by rw [← add_ofNat_add]; exact ha _ (by omega)]; exact hn.sib⟩

/-- **`nodes` through such a change.** -/
theorem NB.lkeep {m : MachineData} (h : Win G m) {nb : BitVec 64} {n : Nat} {es : List (Nat × List UInt8)} {r : Nat}
    {rest : List (Nat × List UInt8)} {d d' : DataMem} (hn : NB m nb n es r rest d) (hc : LFr m d d') :
    NB m nb n es r rest d' := by
  have hb := hn.buf
  have hfr : ∀ t < n, ∀ i < 40, m.dmem.get? (nb + BitVec.ofNat 64 (40 * t) + BitVec.ofNat 64 i) = none :=
    fun t ht i hi => by rw [← add_ofNat_add]; exact hb.fresh _ (by omega)
  have hle := hn.le
  have hrn := hn.rn
  exact ⟨hb.lkeep h hc, hle, hrn, fun t ht => (hn.el t ht).lkeep hc (hfr t (by omega)),
    fun t h1 h2 => (hn.tl t h1 h2).lkeep hc (hfr t h2)⟩

end

end

end X86.Pilot.ToBytes
