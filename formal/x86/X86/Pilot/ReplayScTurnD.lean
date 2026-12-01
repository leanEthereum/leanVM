module

public import X86.Pilot.ReplayScTurnC

/-!
# `transcript::replay_sumcheck`: the store

From `St`: the challenge stored at the slot after the vector's elements, the length bumped (`Mem.store`), then the
rounds' counter: the head (`H (t + 1)`) or the return.
-/

namespace X86.Pilot.ReplaySc

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.PushLoopKit
open X86.Pilot.PushSiteKit (shl4 elem2)
open X86.Pilot.ReplayScWalks X86.Code.F.Transcript_replay_sumcheck_d20929a6
open X86.Model.Sponge
open X86.Pilot.SpongeModel (spongeOf spongeOf_congr len_pending)

@[expose] public section

variable [AllocModel]

/-- The slot after the vector's elements. -/
def sl (d : DataMem) (m : MachineData) : BitVec 64 := ptrAt d (vOf m) + BitVec.ofNat 64 (16 * lenAt d (vOf m))

/-- The store's environment: the frame, the header, the slot. -/
abbrev E3 (m d : MachineData) : Env :=
  Env.ofMachine d [(B m, 72), (vOf m, 24), (sl d.dmem m, 16)] (fun _ => 0) 0

variable [XHostV]

/-- The slot's facts at the store. -/
theorem sl_ok {m : MachineData} (hpre : Pre m) (hv : vOf m ≠ 0) {s : Sponge} {o : Nat}
    {chs : List (List (BitVec 64))} {d : DataMem} (hM : Mem m s o chs d) (hr : lenAt d (vOf m) < capAt d (vOf m)) :
    Mapped d (sl d m) 16 ∧ NoWrap (sl d m) 16 ∧ Apart (B m) 72 (sl d m) 16 ∧ Apart (vOf m) 24 (sl d m) 16 ∧
      (sl d m).toNat = (ptrAt d (vOf m)).toNat + 16 * lenAt d (vOf m) ∧
      (ptrAt d (vOf m)).toNat + capAt d (vOf m) * 16 ≤ 2 ^ 64 := by
  have hc : capAt d (vOf m) ≠ 0 := by omega
  obtain ⟨-, -, o3, o4, -, o6⟩ := (hM.vec hv).vec.own hc
  have o4' := o4
  unfold NoWrap at o4'
  have hs : (sl d m).toNat = (ptrAt d (vOf m)).toNat + 16 * lenAt d (vOf m) := by
    unfold sl; rw [toNat_add_ofNat _ _ (by omega)]
  have hcB := cur_apart hM hv hc (a := B m) (n := 72) (by decide) fun i hi => w_facts hpre (by
    obtain ⟨hB, hW, h0, w0⟩ := geo hpre
    have := (B_ok hpre hM).2
    unfold NoWrap at this
    rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]
    omega)
  refine ⟨fun i hi => ?_, by unfold NoWrap; omega, apart_in hcB.symm (by omega) (by omega), apart_in o6.symm
    (by omega) (by omega), hs, o4'⟩
  have := o3 (16 * lenAt d (vOf m) + i) (by omega)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  exact this

/-- **The store's writes**: the length and the slot; the memory with the challenge pushed. -/
theorem Mem.store {m : MachineData} (hpre : Pre m) (hv : vOf m ≠ 0) {s : Sponge} {o : Nat}
    {chs : List (List (BitVec 64))} {d d' : DataMem} (hM : Mem m s o chs d)
    (hr : lenAt d (vOf m) < capAt d (vOf m))
    (hf : SameOutside d d' fun q => InRange (vOf m + BitVec.ofNat 64 16) 8 q ∨ InRange (sl d m) 16 q)
    (hk : Kept d d') (hlen : lenAt d' (vOf m) = lenAt d (vOf m) + 1) :
    Mem m s o (chs ++ [elem d' (ptrAt d (vOf m)) 2 (lenAt d (vOf m))]) d' := by
  obtain ⟨slM, slN, -, svA, hs, hpN⟩ := sl_ok hpre hv hM hr
  have vN := hpre.vN hv
  unfold NoWrap at vN
  have hin : ∀ q, InRange (sl d m) 16 q → cuR m d q := fun q h => by
    rw [inRange_iff (by omega), hs] at h
    refine ⟨hv, ?_⟩
    rw [inRange_iff hpN]
    omega
  have hX : ∀ q, (InRange (vOf m + BitVec.ofNat 64 16) 8 q ∨ InRange (sl d m) 16 q) →
      InRange (vOf m) 24 q ∨ cuR m d q := fun q h => by
    rcases h with h | h
    · left
      rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h
      rw [inRange_iff (by omega)]
      omega
    · exact .inr (hin q h)
  -- a byte of data memory at the entry outside its block and the header misses the writes
  have hout : ∀ q, (m.dmem.get? q).isSome → ¬obR m q → ¬InRange (vOf m) 24 q →
      ¬(InRange (vOf m + BitVec.ofNat 64 16) 8 q ∨ InRange (sl d m) 16 q) := fun q hs ho hh h =>
    (hX q h).elim hh (cur_not hM hs ho)
  have hself : ∀ i < 344, d'.get? (selfOf m + BitVec.ofNat 64 i) = d.get? (selfOf m + BitVec.ofNat 64 i) :=
    fun i hi => hf _ (hout _ (hpre.sM i hi) (self_ob hpre i hi) (nin0 hpre.sN (hpre.vN hv) (hpre.vS hv).symm
      (Nat.le_refl _) hi))
  have hn4 : (word d (selfOf m + BitVec.ofNat 64 320)).toNat ≤ 4 := by rw [← len_pending, hM.sp]; exact hM.pend
  have hw : ∀ o, o + 8 ≤ 16 → word d' (vOf m + BitVec.ofNat 64 o) = word d (vOf m + BitVec.ofNat 64 o) :=
    fun o ho => hf.word fun i hi h => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
      rcases h with h | h
      · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
          toNat_add_ofNat _ _ (by omega)] at h
        omega
      · exact nin0 (n := 24) (hpre.vN hv) slN svA (Nat.le_refl _) (by omega) h
  have hc0 : word d' (vOf m) = word d (vOf m) := by
    have := hw 0 (by decide)
    rwa [BitVec.add_zero] at this
  have hp : ptrAt d' (vOf m) = ptrAt d (vOf m) := hw 8 (by decide)
  have hcap : capAt d' (vOf m) = capAt d (vOf m) := by unfold capAt; rw [hc0]
  have hbase : ∀ i < size, ¬(InRange (vOf m + BitVec.ofNat 64 16) 8 (base + BitVec.ofNat 64 i) ∨
      InRange (sl d m) 16 (base + BitVec.ofNat 64 i)) := fun i hi h => by
    rcases hX _ h with h | h
    · exact nin0 base_nw (hpre.vN hv) (hpre.vG hv).symm (Nat.le_refl _) hi h
    · obtain ⟨-, -, -, o4, o5, -⟩ := (hM.vec hv).vec.own (by omega)
      exact nin0 base_nw o4 o5.symm (Nat.le_refl _) hi h.2
  have hVR := (hM.vec hv).keep hc0 hp (by rw [hlen]; omega) (MallocKit.live_eq hf hbase) hk
  have hg : word d' (selfOf m) = 0 := by rw [word_congr fun i hi => hself i (by omega)]; exact hM.ground
  have hsg : spongeOf d' (selfOf m) = s := by rw [spongeOf_congr hn4 fun i hi => hself i (by omega)]; exact hM.sp
  have hsw : ∀ i < 8, d'.get? (selfOf m + BitVec.ofNat 64 336 + BitVec.ofNat 64 i) =
      d.get? (selfOf m + BitVec.ofNat 64 336 + BitVec.ofNat 64 i) := fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hself (336 + i) (by omega)
  have hof : word d' (selfOf m + BitVec.ofNat 64 336) = BitVec.ofNat 64 o := by
    rw [word_congr hsw]
    exact hM.off
  refine ⟨hg, hsg, hM.pend, hof, hM.olt, (hM.fr.trans hf).mono fun q h => ?_, hM.ko.trans hk, fun _ => hVR, fun _ => ?_⟩
  · have hcu : ∀ q, cuR m d q → cuR m d' q := fun q ⟨hv', h⟩ => ⟨hv', by rw [hp, hcap]; exact h⟩
    rcases h with (h | h | h) | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (hcu q h))
    · rcases hX q h with h | h
      · exact .inl (.inr (.inr (.inr (.inr ⟨hv, h⟩))))
      · exact .inr (.inr (hcu q h))
  · rw [hp, hlen, elems_push' hf fun i hi h => ?_, hM.els hv, List.append_assoc]
    obtain ⟨-, -, -, o4, -, o6⟩ := (hM.vec hv).vec.own (by omega)
    have o4' := o4
    unfold NoWrap at o4'
    rcases h with h | h
    · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
        toNat_add_ofNat _ _ (by omega)] at h
      unfold Apart at o6
      omega
    · rw [inRange_iff (by omega), hs, toNat_add_ofNat _ _ (by omega)] at h
      omega

end

end X86.Pilot.ReplaySc
