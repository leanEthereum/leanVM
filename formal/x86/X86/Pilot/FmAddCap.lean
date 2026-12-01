module

public import X86.Pilot.FmAddMerge

/-!
# `leaf::Formula::add`: the capacity test (129) and `grow_one`

`mid_stack`: `Mid` through writes to the stack below the return address. `capOk`: from 129, `wN` reaches the store
with room, or calls `grow_one` on a full vector (`PushKit.growPre`, `growPost`, `mid_grow`) and `wA` reaches the store.
-/

namespace X86.Pilot.FmAdd

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Cfg
open X86.Pilot.LeafBalanceModel (Tm pushT)
open X86.Code.F.Add_cbd8d89a (code)

@[expose] public section

variable [XHostV] [AllocModel]

/-- **`Mid` through stack writes** below the return address. -/
theorem mid_stack {m : MachineData} (hpre : Pre m) {d d' : DataMem} {n : Nat} {ts : List (Tm × V)} {kv : V}
    (hM : Mid m d n ts kv) (hf : SameOutside d d' (InRange (W (nK m) m) (stack + nK m))) (hk : Kept d d') :
    Mid m d' n ts kv := by
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre
  have hwN := hpre.stk.wNw
  have hwG := hpre.stk.wG
  have hvN := hpre.vN
  have hkN := hpre.kN
  have hvW := hpre.vW
  have hkW := hpre.kW
  unfold NoWrap at hwN hvN hkN
  unfold Apart at hwG hvW hkW
  have hw : ∀ a : BitVec 64, ∀ o, a.toNat + o + 8 ≤ 2 ^ 64 →
      (a.toNat + o + 8 ≤ (W (nK m) m).toNat ∨ (W (nK m) m).toNat + (stack + nK m) ≤ a.toNat + o) →
      word d' (a + BitVec.ofNat 64 o) = word d (a + BitVec.ofNat 64 o) := by
    intro a o h1 h2
    refine hf.word fun i hi h => ?_
    rw [← add_ofNat_add, inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h
    omega
  have hc : word d' (vOf m) = word d (vOf m) := by
    have := hw (vOf m) 0 (by omega) (by omega); rwa [add_ofNat_zero] at this
  have hp : ptrAt d' (vOf m) = ptrAt d (vOf m) := hw (vOf m) 8 (by omega) (by omega)
  have hl : lenAt d' (vOf m) = lenAt d (vOf m) := by unfold lenAt; rw [hw (vOf m) 16 (by omega) (by omega)]
  have hcp : capAt d' (vOf m) = capAt d (vOf m) := by unfold capAt; rw [hc]
  have hlive : ∀ q, live d' q = live d q := fun q => by
    rw [live_congr fun i hi => hf _ fun h => ?_]
    have hbN := base_nw (self := ‹AllocModel›)
    unfold NoWrap at hbN
    rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h
    omega
  have hent : ∀ t < lenAt d (vOf m), ∀ o, o + 8 ≤ 40 → word d' (eA (ptrAt d (vOf m)) t + BitVec.ofNat 64 o) =
      word d (eA (ptrAt d (vOf m)) t + BitVec.ofNat 64 o) := by
    intro t ht o ho
    have hle := hM.vec.le
    have hc0 : capAt d (vOf m) ≠ 0 := by omega
    have o4 := (hM.vec.own hc0).2.2.2.1
    have hb := hM.bW hc0
    unfold NoWrap at o4
    unfold Apart at hb
    rw [eA_add]
    exact hw _ _ (by omega) (by omega)
  have hk0 : kAt d' (kP m) = kAt d (kP m) := by
    have h0 := hw (kP m) 0 (by omega) (by omega)
    rw [add_ofNat_zero] at h0
    unfold kAt
    rw [h0, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, hw (kP m) 8 (by omega) (by omega)]
  have hblk : blkAt d' (vOf m) 40 = blkAt d (vOf m) 40 := by unfold blkAt; rw [hcp]
  refine ⟨hM.vec.keep hc hp hl hlive hk, ?_, ?_, by rw [hk0]; exact hM.k, by rw [hp, hblk]; exact hM.grown.keep hlive,
    (hM.fr.trans hf).mono fun q h => h.elim id fun h => .inl (.inr (.inr (.inr (.inr h)))),
    KeptOut.trans hM.ko hk, by rw [hcp, hp]; exact hM.bW, by rw [hcp, hp]; exact hM.bk, by rw [hl]; exact hM.fit,
    by rw [hcp]; exact hM.cap0⟩
  · rw [hp, hl]; exact kinds_congr2 hM.kinds hent
  · rw [hp, hl, ents_congr2 hent]; exact hM.ents

/-- A frame word from 16 on, kept by `grow_one` called from the frame. -/
theorem grow_frame {m : MachineData} (hpre : Pre m) {d1 d2 : DataMem} {n : Nat} {ts : List (Tm × V)} {kv : V}
    (hM : Mid m d1 n ts kv) {Wg p1 : BitVec 64} {N : Nat}
    (hF : SameOutside d1 d2 fun q => InRange (vOf m) 16 q ∨ InRange (ptrAt d1 (vOf m)) (blkAt d1 (vOf m) 40) q ∨
      InRange p1 N q ∨ InRange base size q ∨ InRange Wg (stack + 216) q)
    (hWg : Wg.toNat + (stack + 216) = (B m).toNat + 8)
    (hnew : ∀ q, (d1.get? q).isSome → ¬InRange (ptrAt d1 (vOf m)) (blkAt d1 (vOf m) 40) q → ¬InRange p1 N q)
    {o : Nat} (ho : 16 ≤ o) (ho' : o + 8 ≤ 224) :
    word d2 (B m + BitVec.ofNat 64 o) = word d1 (B m + BitVec.ofNat 64 o) := by
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre
  have hbm := frame_mapped hpre hM
  have hbn := bNw hpre
  have hwG := hpre.stk.wG
  have hvW := hpre.vW
  have hbN := base_nw (self := ‹AllocModel›)
  have hvN := hpre.vN
  unfold NoWrap at hbn hbN hvN
  unfold Apart at hwG hvW
  have hold : ∀ i < 8,
      ¬InRange (ptrAt d1 (vOf m)) (blkAt d1 (vOf m) 40) (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
    intro i hi h
    unfold blkAt at h
    split at h
    · simp only [InRange, Nat.not_lt_zero] at h
    · next hc =>
      have hb := hM.bW hc
      have o4 := (hM.vec.own hc).2.2.2.1
      unfold Apart at hb
      unfold NoWrap at o4
      rw [← add_ofNat_add, inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h
      omega
  refine hF.word fun i hi h => ?_
  rcases h with h | h | h | h | h
  · rw [← add_ofNat_add, inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h; omega
  · exact hold i hi h
  · exact hnew _ (by rw [← add_ofNat_add]; exact hbm _ (by omega)) (hold i hi) h
  · rw [← add_ofNat_add, inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h; omega
  · rw [← add_ofNat_add, inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h; omega

end

end X86.Pilot.FmAdd
