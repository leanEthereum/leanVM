module

public import X86.Pilot.NC39AKit2

/-!
# `eq_sums`' fold block task: a block's points through frame writes

The registry (`live_frL`), the vector (`acc_keepF`), its zeroed slots (`zero_keepF`), a block's point (`bk_keepF`)
through writes of a walk to the frame; a block's point through a callee that keeps memory (`bk_eqd`).
-/

namespace X86.Pilot.NC39A

open X86.Sym X86.Cfg X86.Code.F.New_call_08289a04 X86.Pilot.NC39Walks X86.Pilot.NC39Model X86.Alloc X86.AllocModel

@[expose] public section

variable [AllocModel] [XHostV]

/-- The vector's slots zero. -/
def Zr (m : MachineData) (p : BitVec 64) (d : DataMem) : Prop :=
  ∀ t < nA m, word128 d (p + BitVec.ofNat 64 (16 * t)) = 0

/-- The registry, through frame writes. -/
theorem live_frL {m : MachineData} (hpre : Pre m) {d d' : DataMem} {lim : List (Nat × Nat)}
    (hf : SameOutside d d' (FrL m lim)) (hin : inFr lim = true) : ∀ q, live d' q = live d q :=
  MallocKit.live_eq hf fun i hi hq => by
    have h1 := frL_T hpre hin hq
    have k0 := hpre.kG
    have k1 := hpre.kNw
    have b0 := base_nw (self := ‹AllocModel›)
    unfold Apart at k0
    unfold NoWrap at k1 b0
    simp only [← Nat.add_assoc] at k0 k1
    rw [inRange_iff (show (T m).toNat + (stack + 408) ≤ 2 ^ 64 by rw [← Nat.add_assoc]; omega),
      toNat_add_ofNat _ _ (by omega)] at h1
    omega

/-- **The vector, through frame writes** that miss its words. -/
theorem acc_keepF {m : MachineData} (hpre : Pre m) {b : Nat} (hb : b < eOf m) {p : BitVec 64}
    {d d' : DataMem} (hkm : Kept m.dmem d) (h : Acc m b p d) {lim : List (Nat × Nat)}
    (hf : SameOutside d d' (FrL m lim)) (hin : inFr lim = true) (hav : avoidL [16, 24, 32] lim = true)
    (hk : Kept d d') : Acc m b p d' := by
  obtain ⟨_, _, _, hg⟩ := gp hpre
  have hav' : ∀ o ∈ [16, 24, 32], avoidL [o] lim = true := fun o ho => by
    simp only [avoidL, List.all_cons, List.all_nil, Bool.and_true]
    exact List.all_eq_true.mp hav o ho
  have hP : ∀ b', sOf m ≤ b' → b' < b → slotP m d' b' = slotP m d b' := fun b' h1 h2 =>
    out_keep hpre hkm h1 h2 hb hf (fun q hq => .inl (frL_T hpre hin hq)) (o := 8) (by decide)
  refine ⟨(word_keepL hg hf (hav' 16 (by simp)) (by decide)).trans h.ptr,
    (word_keepL hg hf (hav' 24 (by simp)) (by decide)).trans h.len,
    (word_keepL hg hf (hav' 32 (by simp)) (by decide)).trans h.cap, h.z,
    fun hw => Blk.keep (h.blk hw) hk (live_frL hpre hf hin p), fun b' h1 h2 hw => ?_⟩
  rw [hP b' h1 h2]
  exact h.ap b' h1 h2 hw

omit [XHostV] in
/-- **The vector's slots, through writes** that miss its block. -/
theorem zero_keep {m : MachineData} {p : BitVec 64} {d d' : DataMem}
    (hblk : nA m ≠ 0 → Blk m d p (16 * nA m)) (h : Zr m p d) {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hX : ∀ q, X q → ¬InRange p (16 * nA m) q) : Zr m p d' := fun t ht => by
  have hB := hblk (by omega)
  have hn := hB.nw
  unfold NoWrap at hn
  have e : ∀ o, o + 8 ≤ 16 * nA m → word d' (p + BitVec.ofNat 64 o) = word d (p + BitVec.ofNat 64 o) :=
    fun o ho => hf.word fun i hi hx => hX _ hx (by
      rw [add_off, inRange_iff hn, toNat_add_ofNat _ _ (by omega)]
      omega)
  have hv := h t ht
  unfold word128 at hv ⊢
  rw [add_off, e _ (by omega), e _ (by omega), ← add_off]
  exact hv

/-- **The vector's slots, through frame writes.** -/
theorem zero_keepF {m : MachineData} (hpre : Pre m) {p : BitVec 64} {d d' : DataMem}
    (hblk : nA m ≠ 0 → Blk m d p (16 * nA m)) (h : Zr m p d) {lim : List (Nat × Nat)}
    (hf : SameOutside d d' (FrL m lim)) (hin : inFr lim = true) : Zr m p d' :=
  zero_keep hblk h hf fun q hq hp => by
    rcases Nat.eq_zero_or_pos (nA m) with h0 | h0
    · rw [h0] at hp; unfold InRange at hp; omega
    · exact T_notBlk hpre (hblk (by omega)) (frL_T hpre hin hq) hp

/-- What a block's point keeps but RSP and the frame's pointers. -/
structure Bk0 (m : MachineData) (b : Nat) (p : BitVec 64) (d : MachineData) : Prop where
  ge : sOf m ≤ b
  lt : b < eOf m
  bs : Bs m b d
  acc : Acc m b p d.dmem
  w104 : fwd m d 104 = outP m
  w120 : fwd m d 120 = eW m
  w128 : fwd m d 128 = pP m

theorem Bk.bk0 {m : MachineData} {b : Nat} {p : BitVec 64} {d : MachineData} (h : Bk m b p d) : Bk0 m b p d :=
  ⟨h.ge, h.lt, h.bs, h.acc, h.w104, h.w120, h.w128⟩

theorem Bk0.bk {m : MachineData} {b : Nat} {p : BitVec 64} {d : MachineData} (h : Bk0 m b p d) (hrg : Rg m d) :
    Bk m b p d := ⟨h.ge, h.lt, h.bs, hrg, h.acc, h.w104, h.w120, h.w128⟩

/-- **A block's point, through frame writes** that miss its words. -/
theorem bk0_keepF {m : MachineData} (hpre : Pre m) {b : Nat} {p : BitVec 64} {d d' : MachineData} (h : Bk0 m b p d)
    {lim : List (Nat × Nat)} (hf : SameOutside d.dmem d'.dmem (FrL m lim)) (hin : inFr lim = true)
    (hav : avoidL wsO lim = true) (hav3 : avoidL [16, 24, 32] lim = true)
    (hav1 : avoidL [104] lim = true) (hav2 : avoidL [120] lim = true) (hav4 : avoidL [128] lim = true)
    (hdf : d'.df = d.df) (hk : Kept d.dmem d'.dmem) : Bk0 m b p d' := by
  obtain ⟨_, _, _, hg⟩ := gp hpre
  exact ⟨h.ge, h.lt, bs_keepF hpre h.bs hf hin hav h.ge h.lt hdf hk,
    acc_keepF hpre h.lt h.bs.cf.kept h.acc hf hin hav3 hk,
    (word_keepL hg hf hav1 (by decide)).trans h.w104, (word_keepL hg hf hav2 (by decide)).trans h.w120,
    (word_keepL hg hf hav4 (by decide)).trans h.w128⟩

/-- Back from a callee that keeps memory. -/
theorem bk0_eqd {m : MachineData} {b : Nat} {p : BitVec 64} {d d' : MachineData} (h : Bk0 m b p d)
    (hcf : CallFrame m (G m) (ws m) d') (hd : d'.dmem = d.dmem) : Bk0 m b p d' :=
  ⟨h.ge, h.lt, ⟨hcf, hd ▸ h.bs.done, hd ▸ h.bs.frame⟩, hd ▸ h.acc, by unfold fwd; rw [hd]; exact h.w104,
    by unfold fwd; rw [hd]; exact h.w120, by unfold fwd; rw [hd]; exact h.w128⟩

end

end X86.Pilot.NC39A
