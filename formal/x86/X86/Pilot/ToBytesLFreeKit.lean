module

public import X86.Pilot.ToBytesLKit

/-!
# `write_phase`'s levels: through `free(nodes)`

`lvec_keep`: the output vector through a change off its header and buffer, its entry kept (as `ToBytesInsKit`'s
`vecOk_keepG`). `Buf.lchg`, `DV.lchg`: an owned block and `distinct` through a change off their bytes and the header,
their entry kept. `lnot_in`, `lne_of_apart`: apart ranges.
-/

namespace X86.Pilot.ToBytes

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Cfg X86.Pilot.ToBytesSort

@[expose] public section

theorem lnot_in {a b x : BitVec 64} {n k : Nat} (h : Apart a n b k) (ha : NoWrap a n) (hb : NoWrap b k)
    (hx : InRange a n x) : ¬InRange b k x := by
  unfold NoWrap at ha hb
  unfold Apart at h
  rw [inRange_iff ha] at hx
  rw [inRange_iff hb]
  omega

theorem lne_of_apart {a b : BitVec 64} {n k : Nat} (h : Apart a n b k) (hn : 0 < n) (hk : 0 < k) : a ≠ b := by
  intro e
  subst e
  unfold Apart at h
  omega

section
variable [AllocModel]

/-- **The output vector through a change** off its header and buffer, its registry entry kept. -/
theorem lvec_keep {m : MachineData} {d d' : DataMem} {bs : List UInt8} (hv : VecOk G m d bs)
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X) (hV : ∀ q, X q → ¬InRange (V G m) 24 q)
    (hP : capW d (V G m) ≠ 0 → ∀ q, X q → ¬InRange (ptrW d (V G m)) (capW d (V G m)) q)
    (hlv : capW d (V G m) ≠ 0 → live d' (ptrW d (V G m)) = live d (ptrW d (V G m))) : VecOk G m d' bs := by
  have hd := hv.hdr
  have hsN := hd.sNw
  have hs : ∀ i < 24, ¬X (V G m + BitVec.ofNat 64 i) := fun i hi hx => hV _ hx (lin_self hsN hi)
  have hw : ∀ o, o + 8 ≤ 24 → word d' (V G m + BitVec.ofNat 64 o) = word d (V G m + BitVec.ofNat 64 o) :=
    fun o ho => hf.word fun j hj => by rw [← add_ofNat_add]; exact hs _ (by omega)
  have hc : capW d' (V G m) = capW d (V G m) := by
    have := hw 0 (by decide)
    rw [show V G m + BitVec.ofNat 64 0 = V G m from BitVec.add_zero _] at this
    unfold capW; rw [this]
  have hp : ptrW d' (V G m) = ptrW d (V G m) := hw 8 (by decide)
  have hl : lenW d' (V G m) = lenW d (V G m) := by unfold lenW; rw [hw 16 (by decide)]
  have hb : capW d (V G m) ≠ 0 → ∀ i < capW d (V G m), ¬X (ptrW d (V G m) + BitVec.ofNat 64 i) :=
      fun h0 i hi hx => by
    obtain ⟨-, -, -, o4, -, -, -⟩ := hd.own h0
    simp only [Nat.mul_one] at o4
    exact hP h0 _ hx (lin_self o4 hi)
  refine ⟨⟨fun i hi => by rw [hf _ (hs i hi)]; exact hd.sMap i hi, hd.sNw, hd.sG, hd.sW,
    by rw [hc, hl]; exact hd.lenle, by rw [hc]; exact hd.capOk, fun h0 => ?_⟩, by rw [hl]; exact hv.len, ?_,
    by rw [hc, hp]; exact hv.fresh⟩
  · rw [hc] at h0 ⊢
    rw [hp, hlv h0]
    obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := hd.own h0
    refine ⟨o1, o2, fun i hi => ?_, o4, o5, o6, o7⟩
    rw [hf _ (hb h0 i (by simpa using hi))]
    exact o3 i hi
  · rw [hp]
    by_cases h0 : capW d (V G m) = 0
    · have : bs.length = 0 := by have := hd.lenle; have := hv.len; omega
      rw [this]
      have := hv.bytes
      rw [List.eq_nil_of_length_eq_zero (by omega : bs.length = 0)] at this ⊢
      rfl
    · rw [bytesOf_congr hf fun i hi => hb h0 i (by have := hd.lenle; have := hv.len; omega)]
      exact hv.bytes

/-- **An owned block through a change** off its bytes and the vector's header, its registry entry kept. -/
theorem Buf.lchg {m : MachineData} (h : Win G m) {d d' : DataMem} {q : BitVec 64} {n : Nat} (hb : Buf m d q n)
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X) (hq : ∀ i < n, ¬X (q + BitVec.ofNat 64 i))
    (hV : ∀ x, X x → ¬InRange (V G m) 24 x) (hlv : live d' q = live d q) : Buf m d' q n := by
  have hw : ∀ o, o + 8 ≤ 24 → word d' (V G m + BitVec.ofNat 64 o) = word d (V G m + BitVec.ofNat 64 o) :=
    fun o ho => hf.word fun j hj hx => hV _ hx (by rw [← add_ofNat_add]; exact lin_self (lvNw h) (by omega))
  have hc0 : capW d' (V G m) = capW d (V G m) := by
    have := hw 0 (by decide)
    rw [BitVec.add_zero] at this
    unfold capW
    rw [this]
  have hp0 : ptrW d' (V G m) = ptrW d (V G m) := hw 8 (by decide)
  refine ⟨hb.nz, by rw [hlv]; exact hb.lv, fun i hi => by rw [hf _ (hq i hi)]; exact hb.map i hi, hb.nw, hb.reg,
    hb.fresh, ?_⟩
  rw [hc0, hp0]
  exact hb.out

/-- **`distinct` through such a change.** -/
theorem DV.lchg {m : MachineData} (h : Win G m) {p : Nat} {c q : BitVec 64} {dl : List Nat} {d d' : DataMem}
    (hv : DV m p c q dl d) {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hq : c.toNat ≠ 0 → ∀ i < c.toNat * 8, ¬X (q + BitVec.ofNat 64 i))
    (hV : ∀ x, X x → ¬InRange (V G m) 24 x)
    (hlv : c.toNat ≠ 0 → live d' q = live d q) : DV m p c q dl d' := by
  refine ⟨hv.le, hv.cap, fun h0 => (hv.buf h0).lchg h hf (hq h0) hV (hlv h0), fun j hj => ?_⟩
  have hl := hv.le
  have h0 : c.toNat ≠ 0 := by omega
  rw [hf.word fun i hi => by rw [← add_ofNat_add]; exact hq h0 _ (by omega)]
  exact hv.el j hj

end

end

end X86.Pilot.ToBytes
