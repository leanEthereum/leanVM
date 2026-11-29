module

public import X86.Pilot.GrowNNReserve
public import X86.Pilot.MallocKit

/-!
# A vector's room after `reserve`

What a vector at `s` (capacity, pointer, length; `e`-byte elements) is after making room for `add` more elements
(`Room`), from `d` to `d'`: room for them, the buffer live and holding the first `len` elements, every other live block
kept. `Room.refl` (no growth), `room_of_grow` (`grow_amortized`'s `PostNN`) and `room_of_reserve` (`Vec::reserve`'s
`Post`) give it; `Room.post` and `Room.pre` carry it across later and earlier writes elsewhere; `Room.apart` places
the buffer apart from earlier data outside the old buffer.
-/

namespace X86.Pilot.ExtKit

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.GrowKit X86.Pilot.MallocKit

@[expose] public section

def capW (d : DataMem) (s : BitVec 64) : Nat := (word d s).toNat
def ptrW (d : DataMem) (s : BitVec 64) : BitVec 64 := word d (s + BitVec.ofNat 64 8)
def lenW (d : DataMem) (s : BitVec 64) : Nat := (word d (s + BitVec.ofNat 64 16)).toNat
/-- The buffer's size, zero for none. -/
def oszW (e : Nat) (d : DataMem) (s : BitVec 64) : Nat := if capW d s = 0 then 0 else capW d s * e

section
variable [AllocModel]

/-- A vector header at `s`: 24 bytes data memory, apart from the registry and a window `W`; `len ≤ cap`, the layout
below `2 ^ 63` bytes; the buffer, when `cap` is nonzero, live, data memory, apart from the registry, the window and
the header. -/
structure Hdr (e : Nat) (d : DataMem) (s W : BitVec 64) (nW : Nat) : Prop where
  sMap : Mapped d s 24
  sNw : NoWrap s 24
  sG : Apart s 24 base size
  sW : Apart s 24 W nW
  lenle : lenW d s ≤ capW d s
  capOk : capW d s * e < 2 ^ 63
  own : capW d s ≠ 0 → ptrW d s ≠ 0 ∧ live d (ptrW d s) = some (capW d s * e) ∧
    Mapped d (ptrW d s) (capW d s * e) ∧ NoWrap (ptrW d s) (capW d s * e) ∧
    Apart (ptrW d s) (capW d s * e) base size ∧ Apart (ptrW d s) (capW d s * e) W nW ∧
    Apart (ptrW d s) (capW d s * e) s 24

/-- **The room for `add` more elements**, from `d` to `d'`: `len + add ≤ cap'`; the buffer, when `cap'` is nonzero,
live with `cap' e` bytes, data memory, apart from the registry; its first `len e` bytes the old buffer's; its bytes
outside the old buffer not data memory in `d`; every other live block kept, the old one freed when moved. -/
structure Room (e add : Nat) (d d' : DataMem) (s : BitVec 64) : Prop where
  room : lenW d s + add ≤ capW d' s
  capOk : capW d' s * e < 2 ^ 63
  buf : capW d' s ≠ 0 → ptrW d' s ≠ 0 ∧ NoWrap (ptrW d' s) (capW d' s * e) ∧
    Mapped d' (ptrW d' s) (capW d' s * e) ∧
    Apart (ptrW d' s) (capW d' s * e) base size ∧ live d' (ptrW d' s) = some (capW d' s * e)
  keep : ∀ i < lenW d s * e, d'.get? (ptrW d' s + BitVec.ofNat 64 i) = d.get? (ptrW d s + BitVec.ofNat 64 i)
  fresh : ∀ i < capW d' s * e, ¬InRange (ptrW d s) (oszW e d s) (ptrW d' s + BitVec.ofNat 64 i) →
    d.get? (ptrW d' s + BitVec.ofNat 64 i) = none
  liveK : ∀ q, q ≠ ptrW d s → q ≠ ptrW d' s → live d' q = live d q
  gone : oszW e d s ≠ 0 → ptrW d s ≠ ptrW d' s → live d' (ptrW d s) = none

omit [AllocModel] in
theorem len_mul_le {e : Nat} {d : DataMem} {s : BitVec 64} (h : lenW d s ≤ capW d s) :
    lenW d s * e ≤ oszW e d s := by
  have := h
  unfold oszW
  split
  · have : lenW d s = 0 := by omega
    simp [this]
  · exact Nat.mul_le_mul_right _ this

/-- No growth. -/
theorem Room.refl {e add : Nat} {d : DataMem} {s W : BitVec 64} {nW : Nat} (h : Hdr e d s W nW)
    (hr : lenW d s + add ≤ capW d s) : Room e add d d s := by
  refine ⟨hr, h.capOk, fun hc => ?_, fun _ _ => rfl, fun i hi hn => absurd ?_ hn, fun _ _ _ => rfl,
    fun _ hne => absurd rfl hne⟩
  · obtain ⟨h0, hl, hm, hnw, hg, -, -⟩ := h.own hc
    exact ⟨h0, hnw, hm, hg, hl⟩
  · have hc : capW d s ≠ 0 := by intro h0; rw [h0, Nat.zero_mul] at hi; omega
    obtain ⟨-, -, -, hnw, -, -, -⟩ := h.own hc
    unfold oszW
    simp only [hc, ↓reduceIte]
    exact inRange_add hnw hi

/-- Across later writes outside the header's capacity and pointer, the old elements and the registry, keeping data
memory. -/
theorem Room.post {e add : Nat} {d d1 d2 : DataMem} {s : BitVec 64} (h : Room e add d d1 s)
    {X : BitVec 64 → Prop} (hf : SameOutside d1 d2 X) (hk : Kept d1 d2)
    (hs : ∀ i < 16, ¬X (s + BitVec.ofNat 64 i))
    (hb : ∀ i < lenW d s * e, ¬X (ptrW d1 s + BitVec.ofNat 64 i))
    (hg : ∀ i < size, ¬X (base + BitVec.ofNat 64 i)) : Room e add d d2 s := by
  have hc : word d2 s = word d1 s := by
    exact hf.word fun j hj => hs j (by omega)
  have hp : ptrW d2 s = ptrW d1 s := by
    unfold ptrW
    refine hf.word fun j hj => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hs _ (by omega)
  have hcap : capW d2 s = capW d1 s := by unfold capW; rw [hc]
  have hl := live_eq hf hg
  refine ⟨hcap ▸ h.room, hcap ▸ h.capOk, fun hc0 => ?_, fun i hi => ?_, fun i hi hn => ?_, fun q h1 h2 => ?_,
    fun h1 h2 => ?_⟩
  · rw [hcap] at hc0 ⊢
    obtain ⟨a, b, c, g, l⟩ := h.buf hc0
    rw [hp]
    exact ⟨a, b, c.of_kept hk, g, (hl _).trans l⟩
  · rw [hp, hf _ (hb i hi)]
    exact h.keep i hi
  · rw [hp]
    rw [hcap] at hi
    rw [hp] at hn
    exact h.fresh i hi hn
  · rw [hp] at h2
    exact (hl q).trans (h.liveK q h1 h2)
  · rw [hp] at h2
    exact (hl _).trans (h.gone h1 h2)

/-- Across earlier writes outside the header, the old elements and the registry, keeping data memory. -/
theorem Room.pre {e add : Nat} {d0 d1 d2 : DataMem} {s : BitVec 64} (h : Room e add d1 d2 s)
    {X : BitVec 64 → Prop} (hf : SameOutside d0 d1 X) (hk : Kept d0 d1)
    (hs : ∀ i < 24, ¬X (s + BitVec.ofNat 64 i))
    (hb : ∀ i < lenW d0 s * e, ¬X (ptrW d0 s + BitVec.ofNat 64 i))
    (hg : ∀ i < size, ¬X (base + BitVec.ofNat 64 i)) : Room e add d0 d2 s := by
  have hc : word d1 s = word d0 s := by
    exact hf.word fun j hj => hs j (by omega)
  have hp : ptrW d1 s = ptrW d0 s := by
    unfold ptrW
    refine hf.word fun j hj => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hs _ (by omega)
  have hlen : lenW d1 s = lenW d0 s := by
    unfold lenW
    rw [hf.word fun j hj => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hs _ (by omega)]
  have hcap : capW d1 s = capW d0 s := by unfold capW; rw [hc]
  have hosz : oszW e d1 s = oszW e d0 s := by unfold oszW; rw [hcap]
  have hl := live_eq hf hg
  refine ⟨hlen ▸ h.room, h.capOk, h.buf, fun i hi => ?_, fun i hi hn => ?_, fun q h1 h2 => ?_, fun h1 h2 => ?_⟩
  · rw [h.keep i (by rw [hlen]; exact hi), hp, hf _ (hb i hi)]
  · have h' := h.fresh i hi (by rw [hp, hosz]; exact hn)
    cases h0 : d0.get? (ptrW d2 s + BitVec.ofNat 64 i) with
    | none => rfl
    | some x => exact absurd (hk _ (by rw [h0]; rfl)) (by rw [h']; decide)
  · rw [← hp] at h1
    exact (h.liveK q h1 h2).trans (hl q)
  · rw [← hosz] at h1
    rw [← hp] at h2 ⊢
    exact h.gone h1 h2

/-- The buffer apart from data of `d` outside the old buffer. -/
theorem Room.apart {e add : Nat} {d d' : DataMem} {s : BitVec 64} (h : Room e add d d' s) {a : BitVec 64} {k : Nat}
    (hm : Mapped d a k) (ha : NoWrap a k) (hk : 0 < k) (hn : 0 < capW d' s * e)
    (hO : ∀ i < k, ¬InRange (ptrW d s) (oszW e d s) (a + BitVec.ofNat 64 i)) :
    Apart (ptrW d' s) (capW d' s * e) a k := by
  have hc : capW d' s ≠ 0 := fun h0 => by rw [h0, Nat.zero_mul] at hn; omega
  obtain ⟨-, hp, -, -, -⟩ := h.buf hc
  have hp' := hp
  unfold NoWrap at hp' ha
  unfold Apart
  rcases Nat.lt_or_ge ((ptrW d' s).toNat + capW d' s * e) (a.toNat + 1) with h1 | h1
  · exact .inl (by omega)
  rcases Nat.lt_or_ge (a.toNat + k) ((ptrW d' s).toNat + 1) with h2 | h2
  · exact .inr (by omega)
  exfalso
  rcases Nat.lt_or_ge a.toNat (ptrW d' s).toNat with hlt | hge
  · have ei : a + BitVec.ofNat 64 ((ptrW d' s).toNat - a.toNat) = ptrW d' s + BitVec.ofNat 64 0 := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
      omega
    have hi : (ptrW d' s).toNat - a.toNat < k := by omega
    have hfr := h.fresh 0 (by omega) (by rw [← ei]; exact hO _ hi)
    have := hm _ hi
    rw [ei, hfr] at this
    exact absurd this (by decide)
  · have ei : a + BitVec.ofNat 64 0 = ptrW d' s + BitVec.ofNat 64 (a.toNat - (ptrW d' s).toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
      omega
    have hfr := h.fresh (a.toNat - (ptrW d' s).toNat) (by omega) (by rw [← ei]; exact hO 0 hk)
    have := hm 0 hk
    rw [ei, hfr] at this
    exact absurd this (by decide)

/-- No growth, across writes outside the header, the buffer and the registry. -/
theorem room_same {e add : Nat} {d d' : DataMem} {s W : BitVec 64} {nW : Nat} (h : Hdr e d s W nW)
    (hr : lenW d s + add ≤ capW d s) {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hs : ∀ i < 24, ¬X (s + BitVec.ofNat 64 i))
    (hb : capW d s ≠ 0 → ∀ i < capW d s * e, ¬X (ptrW d s + BitVec.ofNat 64 i))
    (hg : ∀ i < size, ¬X (base + BitVec.ofNat 64 i)) : Room e add d d' s := by
  have hc : word d' s = word d s := hf.word fun j hj => hs j (by omega)
  have hp : ptrW d' s = ptrW d s := by
    unfold ptrW
    refine hf.word fun j hj => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hs _ (by omega)
  have hcap : capW d' s = capW d s := by unfold capW; rw [hc]
  have hl := live_eq hf hg
  refine ⟨hcap ▸ hr, hcap ▸ h.capOk, fun hc0 => ?_, fun i hi => ?_, fun i hi hn => absurd ?_ hn,
    fun q _ _ => hl q, fun _ hne => absurd hp.symm hne⟩
  · rw [hcap] at hc0 ⊢
    rw [hp]
    obtain ⟨h0, hlv, hm, hnw, hgg, -, -⟩ := h.own hc0
    refine ⟨h0, hnw, fun i hi => ?_, hgg, (hl _).trans hlv⟩
    rw [hf _ (hb hc0 i hi)]
    exact hm i hi
  · have hc0 : capW d s ≠ 0 := by
      intro h0
      have := h.lenle
      rw [h0] at this
      have : lenW d s = 0 := by omega
      rw [this, Nat.zero_mul] at hi
      omega
    have := h.lenle
    rw [hp, hf _ (hb hc0 i (Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_right _ this)))]
  · rw [hcap] at hi
    have hc0 : capW d s ≠ 0 := by intro h0; rw [h0, Nat.zero_mul] at hi; omega
    obtain ⟨-, -, -, hnw, -, -, -⟩ := h.own hc0
    rw [hp]
    unfold oszW
    simp only [hc0, ↓reduceIte]
    exact inRange_add hnw hi

section
open X86.Pilot.GrowAmortized

/-- From `grow_amortized`'s success, its `len` the header's. -/
theorem room_of_grow {m m' : MachineData} (hpre : GrowAmortized.Pre m)
    (hlen : GrowAmortized.lenOf m = lenW m.dmem (GrowAmortized.selfOf m))
    (hle : lenW m.dmem (GrowAmortized.selfOf m) ≤ capW m.dmem (GrowAmortized.selfOf m))
    (hfit : GrowAmortized.newCap m * elemOf m ≤ 2 ^ 63 - alignOf m) (hQ : GrowAmortized.PostNN m m') :
    Room (elemOf m) (GrowAmortized.addOf m) m.dmem m'.dmem (GrowAmortized.selfOf m) := by
  obtain ⟨⟨hok, -, -⟩, hrax⟩ := hQ
  obtain ⟨-, hcap, hmv, -⟩ := hok hrax
  obtain ⟨hp0, hnw, hmp, hg, -, hkeep, hfr, -, hlv, hgone, hoth⟩ := hmv
  have he := hpre.e0
  have ha : 1 ≤ alignOf m := by rw [hpre.al2]; exact Nat.one_le_two_pow
  have hnc : GrowAmortized.newCap m ≤ GrowAmortized.newCap m * elemOf m := Nat.le_mul_of_pos_right _ (by omega)
  have hcapW : capW m'.dmem (GrowAmortized.selfOf m) = GrowAmortized.newCap m := by
    unfold capW
    rw [hcap, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hge : lenW m.dmem (GrowAmortized.selfOf m) + GrowAmortized.addOf m ≤ GrowAmortized.newCap m := by
    rw [← hlen]
    exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  refine ⟨hcapW ▸ hge, by rw [hcapW]; omega, fun _ => ?_, fun i hi => ?_, fun i hi hn => ?_,
    fun q h1 h2 => hoth q (fun _ => h1) h2, fun h1 h2 => hgone h1 h2⟩
  · rw [hcapW]
    exact ⟨hp0, hnw, hmp, hg, hlv⟩
  · refine hkeep i (Nat.lt_min.mpr ⟨Nat.lt_of_lt_of_le hi ?_, Nat.lt_of_lt_of_le hi ?_⟩)
    · exact len_mul_le hle
    · exact Nat.mul_le_mul_right _ (by omega)
  · rw [hcapW] at hi
    exact hfr i hi hn

end

/-- From `Vec::reserve`'s return, its layout valid. -/
theorem room_of_reserve {a e : Nat} {m m' : MachineData} (hpre : Reserve.PreNN a e m) (ha : 1 ≤ a) (he : e ≠ 0)
    (hle : lenW m.dmem (Reserve.selfOf m) ≤ capW m.dmem (Reserve.selfOf m)) (hQ : Reserve.Post a e m m') :
    Room e (Reserve.addOf m) m.dmem m'.dmem (Reserve.selfOf m) := by
  obtain ⟨hp, hfit⟩ := hpre
  obtain ⟨hno, hyes, -⟩ := hQ
  by_cases hg : Reserve.grows m
  · obtain ⟨hreq, hnc⟩ := hfit hg
    obtain ⟨hcap, hmv, -⟩ := hyes hg
    obtain ⟨hp0, hnw, hmp, hgg, -, hkeep, hfr, -, hlv, hgone, hoth⟩ := hmv
    have hn1 : Reserve.newCap e m ≤ Reserve.newCap e m * e := Nat.le_mul_of_pos_right _ (by omega)
    have hcapW : capW m'.dmem (Reserve.selfOf m) = Reserve.newCap e m := by
      unfold capW
      rw [hcap, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    have hge : lenW m.dmem (Reserve.selfOf m) + Reserve.addOf m ≤ Reserve.newCap e m :=
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
    refine ⟨hcapW ▸ hge, by rw [hcapW]; omega, fun _ => ?_, fun i hi => ?_, fun i hi hn => ?_,
      fun q h1 h2 => hoth q (fun _ => h1) h2, fun h1 h2 => hgone h1 h2⟩
    · rw [hcapW]
      exact ⟨hp0, hnw, hmp, hgg, hlv⟩
    · refine hkeep i (Nat.lt_min.mpr ⟨Nat.lt_of_lt_of_le hi (len_mul_le hle), Nat.lt_of_lt_of_le hi ?_⟩)
      exact Nat.mul_le_mul_right _ (by omega)
    · rw [hcapW] at hi
      exact hfr i hi hn
  · obtain ⟨-, hf⟩ := hno hg
    have hw := hp.wNw
    have hs := hp.sNw
    have hsw := hp.sW
    have hr : lenW m.dmem (Reserve.selfOf m) + Reserve.addOf m ≤ capW m.dmem (Reserve.selfOf m) := by
      unfold Reserve.grows at hg
      have h1 := (word m.dmem (Reserve.selfOf m)).isLt
      have h2 := (word m.dmem (Reserve.selfOf m + BitVec.ofNat 64 16)).isLt
      rw [BitVec.toNat_sub] at hg
      unfold lenW capW at *
      omega
    refine room_same (W := Reserve.W m) (nW := stack + 224)
      ⟨hp.sMap, hp.sNw, hp.sG, hp.sW, hle, hp.capOk, hp.own⟩ hr hf (fun i hi => ?_) (fun hc i hi => ?_)
      (fun i hi => ?_)
    · exact not_inRange_of_apart (hp.sW.mono (Nat.le_refl _) (by omega)) hp.sNw (hp.wNw.mono (by omega)) hi
    · obtain ⟨-, -, -, hnw, -, hap, -⟩ := hp.own hc
      exact not_inRange_of_apart (hap.mono (Nat.le_refl _) (by omega)) hnw (hp.wNw.mono (by omega)) hi
    · exact not_inRange_of_apart (hp.wG.symm.mono (Nat.le_refl _) (by omega)) base_nw (hp.wNw.mono (by omega)) hi

end

end

end X86.Pilot.ExtKit
