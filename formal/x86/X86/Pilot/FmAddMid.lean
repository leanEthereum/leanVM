module

public import X86.Pilot.FmAddKit

/-!
# `leaf::Formula::add`: the vector through a push

`Mid` (the vector and the constant against the entry) through the three ways a push changes memory: `grow_one`
(`mid_grow`), a store of the next term and the length (`mid_push`), a merge into the last term's weight (`mid_merge`).
The shared facts: terms through equal words elsewhere (`ents_congr2`), a block's bytes either written by the call or
not data memory at the entry (`wr_of_grown`), and a grown block apart from what the entry maps (`apart_of_grown`).
-/

namespace X86.Pilot.FmAdd

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Cfg
open X86.Pilot.LeafBalanceModel (Tm pushT)

@[expose] public section

theorem eA_add (p : BitVec 64) (t o : Nat) : eA p t + BitVec.ofNat 64 o = p + BitVec.ofNat 64 (40 * t + o) := by
  unfold eA; rw [add_ofNat_add]

/-- **Terms through equal words**, at another place. -/
theorem ents_congr2 {d d' : DataMem} {p p' : BitVec 64} {n : Nat}
    (h : ∀ t < n, ∀ o, o + 8 ≤ 40 →
      word d' (eA p' t + BitVec.ofNat 64 o) = word d (eA p t + BitVec.ofNat 64 o)) :
    ents d' p' n = ents d p n := by
  unfold ents
  refine List.map_congr_left fun t ht => ?_
  have ht := List.mem_range.mp ht
  have w0 := h t ht 0 (by decide)
  rw [BitVec.add_zero, BitVec.add_zero] at w0
  unfold entAt
  rw [w0, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
    show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
    show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl,
    h t ht 8 (by decide), h t ht 16 (by decide), h t ht 24 (by decide), h t ht 32 (by decide)]

theorem kinds_congr2 {d d' : DataMem} {p p' : BitVec 64} {n : Nat} (hk : KindsOk d p n)
    (h : ∀ t < n, ∀ o, o + 8 ≤ 40 →
      word d' (eA p' t + BitVec.ofNat 64 o) = word d (eA p t + BitVec.ofNat 64 o)) : KindsOk d' p' n := by
  intro t ht
  have w0 := h t ht 0 (by decide)
  rw [BitVec.add_zero, BitVec.add_zero] at w0
  rw [w0]
  exact hk t ht

/-- Words of terms whose bytes were copied. -/
theorem ents_words_of_copy {d d' : DataMem} {p p' : BitVec 64} {n : Nat}
    (h : ∀ i < 40 * n, d'.get? (p' + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) :
    ∀ t < n, ∀ o, o + 8 ≤ 40 → word d' (eA p' t + BitVec.ofNat 64 o) = word d (eA p t + BitVec.ofNat 64 o) :=
  fun t ht o ho => word_shift fun k hk => by
    rw [eA_add, eA_add, ← add_ofNat_add, ← add_ofNat_add]
    exact h _ (by omega)

theorem Grown.keep [AllocModel] {d d1 d2 : DataMem} {p0 p : BitVec 64} {n0 n : Nat} (h : Grown d d1 p0 n0 p n)
    (hl : ∀ q, live d2 q = live d1 q) : Grown d d2 p0 n0 p n :=
  ⟨h.1, fun a b => (hl p0).trans (h.2.1 a b), fun q a b => by rw [hl q]; exact h.2.2 q a b⟩

theorem self_add_sub (p q : BitVec 64) : p + BitVec.ofNat 64 (q - p).toNat = q := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

variable [XHostV] [AllocModel]

omit [XHostV] in
/-- A byte of a grown block: in the entry's block (written by the call) or not data memory at the entry. -/
theorem wr_of_grown {m : MachineData} {d : DataMem} {p : BitVec 64} {n : Nat}
    (hg : Grown m.dmem d (ptrM m) (blkM m) p n) {q : BitVec 64} (hq : InRange p n q) :
    Wr m q ∨ m.dmem.get? q = none := by
  by_cases h : InRange (ptrM m) (blkM m) q
  · exact .inl (.inr (.inr (.inl h)))
  · right
    have := hg.1 _ hq (by rw [self_add_sub]; exact h)
    rwa [self_add_sub] at this

omit [XHostV] in
/-- A byte no longer data memory: written by the call or not data memory at the entry. -/
theorem wr_of_none {m : MachineData} {d : DataMem}
    (hf : SameOutside m.dmem d (fun q => Wr m q ∨ m.dmem.get? q = none)) {q : BitVec 64} (h : d.get? q = none) :
    Wr m q ∨ m.dmem.get? q = none := by
  by_cases hw : Wr m q ∨ m.dmem.get? q = none
  · exact hw
  · rw [hf q hw] at h; exact .inr h

omit [XHostV] [AllocModel] in
theorem blk_ne {m : MachineData} (hc : capM m ≠ 0) : blkM m = capM m * 40 := by
  unfold blkM blkAt; unfold capM at hc; simp only [hc, ↓reduceIte]; rfl

/-- **Bytes off the entry's block**: those of a range apart from it. -/
theorem out_entry {m : MachineData} (hpre : Pre m) {X : BitVec 64} {k : Nat} (hXn : NoWrap X k)
    (hXo : capM m ≠ 0 → Apart (ptrM m) (capM m * 40) X k) :
    ∀ i < k, ¬InRange (ptrM m) (blkM m) (X + BitVec.ofNat 64 i) := by
  intro i hi h
  by_cases hc : capM m = 0
  · unfold blkM blkAt at h; unfold capM at hc; simp only [hc, ↓reduceIte, InRange, Nat.not_lt_zero] at h
  · rw [blk_ne hc] at h
    exact not_inRange_of_apart (hXo hc).symm hXn (hpre.vec.own hc).2.2.2.1 hi h

theorem mapped_mid {m : MachineData} (hpre : Pre m) {d : DataMem} (hko : KeptOut m.dmem d (InRange (ptrM m) (blkM m)))
    {X : BitVec 64} {k : Nat} (hX : Mapped m.dmem X k) (hXn : NoWrap X k)
    (hXo : capM m ≠ 0 → Apart (ptrM m) (capM m * 40) X k) : Mapped d X k :=
  fun i hi => hko _ (out_entry hpre hXn hXo i hi) (hX i hi)

/-- **A grown block apart** from bytes the entry maps off its block. -/
theorem apart_of_grown {m : MachineData} (hpre : Pre m) {d : DataMem} {p : BitVec 64} {n : Nat}
    (hg : Grown m.dmem d (ptrM m) (blkM m) p n) (hn : NoWrap p n) (hpos : 0 < n) {X : BitVec 64} {k : Nat}
    (hk : 0 < k) (hX : Mapped m.dmem X k) (hXn : NoWrap X k)
    (hXo : capM m ≠ 0 → Apart (ptrM m) (capM m * 40) X k) : Apart p n X k := by
  refine apart_of_out hn hpos hk fun i hi hin => ?_
  have hx := hX i hi
  rw [← self_add_sub p (X + BitVec.ofNat 64 i)] at hx
  rw [hg.1 _ hin (by rw [self_add_sub]; exact out_entry hpre hXn hXo i hi)] at hx
  exact absurd hx (by decide)

/-- The header's words below the length, the registry and the constant kept by writes to the length and a term. -/
structure HdrKeep (m : MachineData) (d d' : DataMem) : Prop where
  c : word d' (vOf m) = word d (vOf m)
  p : ptrAt d' (vOf m) = ptrAt d (vOf m)
  live : ∀ q, live d' q = live d q
  k : kAt d' (kP m) = kAt d (kP m)

/-- **Writes to the header's length and inside the block** keep the rest of the header, the registry and the
constant. -/
theorem hdr_keep {m : MachineData} (hpre : Pre m) {d d' : DataMem} {n0 : Nat} {ts : List (Tm × V)} {kv : V}
    (hM : Mid m d n0 ts kv)
    (hc : capAt d (vOf m) ≠ 0) {X : BitVec 64 → Prop}
    (hf : SameOutside d d' fun q => InRange (vOf m + BitVec.ofNat 64 16) 8 q ∨ X q)
    (hX : ∀ q, X q → InRange (ptrAt d (vOf m)) (capAt d (vOf m) * 40) q) : HdrKeep m d d' := by
  obtain ⟨-, -, -, o4, o5, o6⟩ := hM.vec.own hc
  have hvN := hpre.vN
  have hkN := hpre.kN
  have hvG := hpre.vG
  have hkG := hpre.kG
  have hvk := hpre.vk
  have hbk := hM.bk hc
  have hbN := base_nw (self := ‹AllocModel›)
  unfold NoWrap at hvN hkN hbN o4
  unfold Apart at hvG hkG hvk hbk o5 o6
  have hin : ∀ q, X q → (ptrAt d (vOf m)).toNat ≤ q.toNat ∧ q.toNat < (ptrAt d (vOf m)).toNat +
      capAt d (vOf m) * 40 := fun q h => (inRange_iff (by omega)).mp (hX q h)
  have hw : ∀ a : BitVec 64, ∀ o, a.toNat + o + 8 ≤ 2 ^ 64 →
      (a.toNat + o + 8 ≤ (ptrAt d (vOf m)).toNat ∨ (ptrAt d (vOf m)).toNat + capAt d (vOf m) * 40 ≤ a.toNat + o) →
      (a.toNat + o + 8 ≤ (vOf m).toNat + 16 ∨ (vOf m).toNat + 24 ≤ a.toNat + o) →
      word d' (a + BitVec.ofNat 64 o) = word d (a + BitVec.ofNat 64 o) := by
    intro a o h1 h2 h3
    refine hf.word fun i hi h => ?_
    rw [← add_ofNat_add] at h
    rcases h with h | h
    · rw [inRange_add_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h; omega
    · have := hin _ h; rw [toNat_add_ofNat _ _ (by omega)] at this; omega
  have w0 := hw (vOf m) 0 (by omega) (by omega) (by omega)
  rw [add_ofNat_zero] at w0
  have k0 := hw (kP m) 0 (by omega) (by omega) (by omega)
  rw [add_ofNat_zero] at k0
  refine ⟨w0, hw (vOf m) 8 (by omega) (by omega) (by omega), fun q => ?_, ?_⟩
  · rw [live_congr fun i hi => hf _ fun h => ?_]
    rcases h with h | h
    · rw [inRange_add_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h; omega
    · have := hin _ h; rw [toNat_add_ofNat _ _ (by omega)] at this; omega
  · unfold kAt
    rw [k0, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, hw (kP m) 8 (by omega) (by omega) (by omega)]

end

end X86.Pilot.FmAdd
