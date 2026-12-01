module

public import X86.Pilot.FmNewKit

/-!
# `leaf::Formula::new`, the invariant's lemmas

The vector's block was not data memory at the entry (`Inv.none`), so it lies off every byte the entry mapped
(`Inv.out`, `Inv.apart`). `Inv` survives the callees' return slot written (`Inv.keep8`). For the call to `add` from the
loop (its return address at `F`): bytes `new` only reads, `add` only reads (`roN_ro`); the loop's frame words kept
(`frame_add`); `Inv` after the turn from `add`'s `Mid` (`inv_succ`).
-/

namespace X86.Pilot.FmNew

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Cfg
open X86.Pilot.LeafBalanceModel (Tm Blk Fm)

@[expose] public section

variable [XHostV] [AllocModel] {K : Nat} {b : Blk}

theorem Inv.none {m : MachineData} {i : Nat} {d : DataMem} (hI : Inv K b m i d) {q : BitVec 64}
    (hq : InRange (ptrAt d (F m + BitVec.ofNat 64 48)) (blkAt d (F m + BitVec.ofNat 64 48) 40) q) :
    m.dmem.get? q = none := by
  have := hI.grown.1 _ hq (fun h => Nat.not_lt_zero _ h)
  rwa [FmAdd.self_add_sub] at this

theorem Inv.out {m : MachineData} {i : Nat} {d : DataMem} (hI : Inv K b m i d) {q : BitVec 64}
    (hq : (m.dmem.get? q).isSome) :
    ¬InRange (ptrAt d (F m + BitVec.ofNat 64 48)) (blkAt d (F m + BitVec.ofNat 64 48) 40) q := fun h => by
  rw [hI.none h] at hq
  exact absurd hq (by decide)

/-- **The block apart** from bytes the entry mapped. -/
theorem Inv.apart {m : MachineData} {i : Nat} {d : DataMem} (hI : Inv K b m i d)
    (hc : capAt d (F m + BitVec.ofNat 64 48) ≠ 0) {X : BitVec 64} {n : Nat} (hn : 0 < n) (hX : Mapped m.dmem X n) :
    Apart (ptrAt d (F m + BitVec.ofNat 64 48)) (capAt d (F m + BitVec.ofNat 64 48) * 40) X n := by
  have o4 := (hI.vec.own hc).2.2.2.1
  refine apart_of_out o4 (by omega) hn fun j hj hin => ?_
  refine hI.out (hX j hj) ?_
  unfold blkAt
  simp only [hc, ↓reduceIte]
  exact hin

omit [XHostV] in
/-- A byte the call only reads is no byte it may write. -/
theorem roN_out {m : MachineData} {q : BitVec 64} (h : RoN K m q) :
    ¬(InRange (W K m) (stack + K) q ∨ InRange base size q ∨ m.dmem.get? q = none) := fun h' => by
  rcases h' with h' | h' | h'
  · exact h.2.1 (by unfold InRange at h' ⊢; omega)
  · exact h.2.2.1 h'
  · have := h.1; rw [h'] at this; exact absurd this (by decide)

/-- **`Inv` through writes to the callees' return slot**. -/
theorem Inv.keep8 {m : MachineData} (hpre : Pre K b m) {i : Nat} {d d' : DataMem} (hI : Inv K b m i d)
    (hf : SameOutside d d' (InRange (F m) 8)) (hk : Kept d d') : Inv K b m i d' := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geoN hpre
  have hfn := fNw hpre
  have hwG := hpre.stk.wG
  have hbN := base_nw (self := ‹AllocModel›)
  unfold NoWrap at hfn hbN
  unfold Apart at hwG
  have hF : ∀ o, 8 ≤ o → o + 8 ≤ 152 → word d' (F m + BitVec.ofNat 64 o) = word d (F m + BitVec.ofNat 64 o) :=
    fun o h1 h2 => hf.word fun j hj h => by
      rw [← add_ofNat_add, inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h
      omega
  have hc : word d' (F m + BitVec.ofNat 64 48) = word d (F m + BitVec.ofNat 64 48) := hF 48 (by decide) (by decide)
  have hp : ptrAt d' (F m + BitVec.ofNat 64 48) = ptrAt d (F m + BitVec.ofNat 64 48) := by
    unfold ptrAt; rw [← add_ofNat_add]; exact hF 56 (by decide) (by decide)
  have hl : lenAt d' (F m + BitVec.ofNat 64 48) = lenAt d (F m + BitVec.ofNat 64 48) := by
    unfold lenAt; rw [← add_ofNat_add, hF 64 (by decide) (by decide)]
  have hcc : capAt d' (F m + BitVec.ofNat 64 48) = capAt d (F m + BitVec.ofNat 64 48) := by unfold capAt; rw [hc]
  have hbk : blkAt d' (F m + BitVec.ofNat 64 48) 40 = blkAt d (F m + BitVec.ofNat 64 48) 40 := by
    unfold blkAt; rw [hcc]
  have hlive : ∀ q, live d' q = live d q := live_eq hf fun j hj h => by
    rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h
    omega
  have hx : ∀ x, InRange (F m) 8 x →
      ¬InRange (ptrAt d (F m + BitVec.ofNat 64 48)) (blkAt d (F m + BitVec.ofNat 64 48) 40) x := fun x h hb => by
    have h8 : (x - F m).toNat < 8 := h
    refine hI.out (frameN hpre (Kept.refl _) (x - F m).toNat (by omega)) ?_
    rw [FmAdd.self_add_sub]
    exact hb
  have hd1 := hI.vec
  have hle := hd1.le
  have hwords : ∀ t < lenAt d (F m + BitVec.ofNat 64 48), ∀ o, o + 8 ≤ 40 →
      word d' (FmAdd.eA (ptrAt d (F m + BitVec.ofNat 64 48)) t + BitVec.ofNat 64 o) =
      word d (FmAdd.eA (ptrAt d (F m + BitVec.ofNat 64 48)) t + BitVec.ofNat 64 o) := by
    intro t ht o ho
    have hc0 : capAt d (F m + BitVec.ofNat 64 48) ≠ 0 := by omega
    have o4 := (hd1.own hc0).2.2.2.1
    unfold NoWrap at o4
    refine hf.word fun j hj h => hx _ h ?_
    unfold blkAt
    simp only [hc0, ↓reduceIte]
    rw [FmAdd.eA_add, ← add_ofNat_add, inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]
    omega
  refine ⟨hd1.keep hc hp hl hlive hk, ?_, ?_, ?_, ?_, (hI.fr.trans hf).mono fun q h => ?_, hI.kept.trans hk, ?_⟩
  · rw [hp, hl]; exact FmAdd.kinds_congr2 hI.kinds hwords
  · rw [hp, hl, FmAdd.ents_congr2 hwords, hI.ents]
  · unfold FmAdd.kAt
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← add_ofNat_add, hF 32 (by decide) (by decide),
      hF 40 (by decide) (by decide)]
    have := hI.k
    unfold FmAdd.kAt at this
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← add_ofNat_add] at this
    exact this
  · rw [hp, hbk]; exact hI.grown.keep hlive
  · rcases h with h | h
    · exact h
    · left
      rw [inRange_iff (by omega)] at h ⊢
      omega
  · rw [hl]; exact hI.fit

/-- The places of `add` called from the loop: its return address at `F`, the vector and the constant in the frame, its
stack inside `new`'s. -/
structure AtAdd (K : Nat) (m m1 : MachineData) : Prop where
  sp : rspOf m1 = F m
  v : FmAdd.vOf m1 = F m + BitVec.ofNat 64 48
  k : FmAdd.kP m1 = F m + BitVec.ofNat 64 32
  nk : FmAdd.nK m1 + 136 ≤ K

theorem addGeo {m m1 : MachineData} (hpre : Pre K b m) (ha : AtAdd K m m1) :
    (W (FmAdd.nK m1) m1).toNat + (stack + FmAdd.nK m1) = (F m).toNat ∧ (W K m).toNat ≤ (W (FmAdd.nK m1) m1).toNat := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geoN hpre
  have hnk := ha.nk
  have hw : (W (FmAdd.nK m1) m1).toNat = (F m).toNat - (stack + FmAdd.nK m1) := by
    unfold W; rw [ha.sp, toNat_below (by omega)]
  omega

/-- **A byte `new` only reads**, `add` only reads. -/
theorem roN_ro {m m1 : MachineData} (hpre : Pre K b m) {i : Nat} (hI : Inv K b m i m1.dmem) (ha : AtAdd K m m1)
    {q : BitVec 64} (h : RoN K m q) : FmAdd.Ro m1 q := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geoN hpre
  obtain ⟨a1, a2⟩ := addGeo hpre ha
  have hfn := fNw hpre
  have hwn := hpre.stk.wNw
  unfold NoWrap at hfn hwn
  have hwin : (W K m).toNat ≤ q.toNat → q.toNat < (rspOf m).toNat + 8 → False := fun h1 h2 =>
    h.2.1 (by rw [inRange_iff (by omega)]; exact ⟨h1, by omega⟩)
  refine ⟨by rw [roN_keep hI.fr h]; exact h.1, fun hw => ?_, fun hr => ?_⟩
  · unfold FmAdd.Wr at hw
    rw [ha.v, ha.k] at hw
    rcases hw with hw | hw | hw | hw | hw
    · rw [inRange_add_iff (by omega)] at hw; exact hwin (by omega) (by omega)
    · rw [inRange_add_iff (by omega)] at hw; exact hwin (by omega) (by omega)
    · unfold FmAdd.ptrM FmAdd.blkM at hw
      rw [ha.v] at hw
      exact hI.out h.1 hw
    · exact h.2.2.1 hw
    · rw [inRange_iff (by omega)] at hw; exact hwin (by omega) (by omega)
  · rw [ha.sp, inRange_iff (by omega)] at hr; exact hwin (by omega) (by omega)

/-- **The loop's frame words** other than the vector and the constant, kept by `add`. -/
theorem frame_add {m m1 : MachineData} (hpre : Pre K b m) {i : Nat} (hI : Inv K b m i m1.dmem) (ha : AtAdd K m m1)
    {d2 : DataMem} (hf : SameOutside m1.dmem d2 fun q => FmAdd.Wr m1 q ∨ m1.dmem.get? q = none) {o : Nat}
    (ho : o + 8 ≤ 32 ∨ 72 ≤ o) (ho' : o + 8 ≤ 136) (h8 : 8 ≤ o) :
    word d2 (F m + BitVec.ofNat 64 o) = word m1.dmem (F m + BitVec.ofNat 64 o) := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geoN hpre
  obtain ⟨a1, a2⟩ := addGeo hpre ha
  have hfn := fNw hpre
  have hwG := hpre.stk.wG
  have hbN := base_nw (self := ‹AllocModel›)
  unfold NoWrap at hfn hbN
  unfold Apart at hwG
  refine hf.word fun j hj h => ?_
  rw [← add_ofNat_add] at h
  rcases h with h | h
  · unfold FmAdd.Wr at h
    rw [ha.v, ha.k] at h
    rcases h with h | h | h | h | h
    · rw [inRange_add_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h; omega
    · rw [inRange_add_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h; omega
    · unfold FmAdd.ptrM FmAdd.blkM at h
      rw [ha.v] at h
      exact hI.out (frameN hpre (Kept.refl _) (o + j) (by omega)) h
    · rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h; omega
    · rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h; omega
  · have := frameN hpre hI.kept (o + j) (by omega)
    rw [h] at this
    exact absurd this (by decide)

/-- **`Inv` after a turn**: `add`'s `Mid` against its entry, with coordinate `i` added. -/
theorem inv_succ {m m1 : MachineData} (hpre : Pre K b m) {i : Nat} (hi : i < b.coords.length)
    (hI : Inv K b m i m1.dmem) (ha : AtAdd K m m1) {d2 : DataMem} {ts : List (Tm × V)} {kv : V}
    (hM : FmAdd.Mid m1 d2 0 ts kv) (hts : ts = (accN b m (i + 1)).1) (hkv : kv = (accN b m (i + 1)).2)
    (hlen : lenAt d2 (F m + BitVec.ofNat 64 48) ≤ lenAt m1.dmem (F m + BitVec.ofNat 64 48) + FmAdd.cnt b.coords[i]) :
    Inv K b m (i + 1) d2 := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geoN hpre
  obtain ⟨a1, a2⟩ := addGeo hpre ha
  have hfn := fNw hpre
  unfold NoWrap at hfn
  have hv := ha.v
  have v1 := hM.vec
  have k1 := hM.kinds
  have e1 := hM.ents
  have kk1 := hM.k
  have gr1 := hM.grown
  have b1 := hM.cap0
  have ko1 := hM.ko
  rw [hv] at v1 k1 e1 gr1 b1
  rw [ha.k] at kk1
  unfold FmAdd.ptrM FmAdd.blkM at gr1 ko1
  unfold FmAdd.capM at b1
  rw [hv] at gr1 b1 ko1
  have hblk : ∀ d, blkAt d (F m + BitVec.ofNat 64 48) 40 ≠ 0 ↔ capAt d (F m + BitVec.ofNat 64 48) ≠ 0 := fun d => by
    unfold blkAt; split <;> (constructor <;> intro h <;> omega)
  have hwin : ∀ q : BitVec 64, (W K m).toNat ≤ q.toNat → q.toNat < (rspOf m).toNat →
      InRange (W K m) (stack + K) q := fun q h1 h2 => by
    rw [inRange_iff (by have := hpre.stk.wNw; unfold NoWrap at this; omega)]; omega
  have hdn := FmAdd.cntL_drop b.coords i hi
  have hfit := hI.fit
  refine ⟨v1, k1, by rw [e1, hts], by rw [kk1, hkv],
    FmAdd.Grown.trans hI.grown gr1 (fun q _ h => hI.kept q h) (fun h => absurd rfl h)
      (fun h => (hblk _).mpr (b1 ((hblk _).mp h))), (hI.fr.trans hM.fr).mono fun q h => ?_,
    fun q hq => ko1 q (hI.out hq) (hI.kept q hq), by omega⟩
  rcases h with h | h | h
  · exact h
  · unfold FmAdd.Wr at h
    rw [hv, ha.k] at h
    rcases h with h | h | h | h | h
    · left; rw [inRange_add_iff (by omega)] at h; exact hwin q (by omega) (by omega)
    · left; rw [inRange_add_iff (by omega)] at h; exact hwin q (by omega) (by omega)
    · unfold FmAdd.ptrM FmAdd.blkM at h
      rw [hv] at h
      exact .inr (.inr (hI.none h))
    · exact .inr (.inl h)
    · left; rw [inRange_iff (by omega)] at h; exact hwin q (by omega) (by omega)
  · by_cases hx : InRange (W K m) (stack + K) q ∨ InRange base size q ∨ m.dmem.get? q = none
    · exact hx
    · rw [hI.fr q hx] at h; exact .inr (.inr h)

end

end X86.Pilot.FmNew
