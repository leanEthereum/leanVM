module

public import X86.Pilot.SweepFCFrame

/-!
# `cpu::finish_claims`: the vector moved and kept

`vecOk_at`: the vector at another header holding the same words; `vecOk_frame`: the vector through a frame that misses
its header, block and copies.
-/

namespace X86.Pilot.SweepFC

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit

@[expose] public section

variable [AllocModel]

/-- **The vector at another header** holding the same words, the block apart from it. -/
theorem vecOk_at {m0 : MachineData} {ps : List (CE × BitVec 64)} {d : DataMem} {v v' : BitVec 64}
    (h : VecOk m0 ps d v) (hc : word d v' = word d v) (hp : ptrAt d v' = ptrAt d v) (hl : lenAt d v' = lenAt d v)
    (ha : capAt d v ≠ 0 → Apart (ptrAt d v) (capAt d v * 32) v' 24) : VecOk m0 ps d v' := by
  have hcap : capAt d v' = capAt d v := by unfold capAt; rw [hc]
  obtain ⟨hvec, hl0, hxs, hblk, hcps, hpw⟩ := h
  refine ⟨⟨by rw [hl, hcap]; exact hvec.le, by rw [hcap]; exact hvec.capOk, fun h0 => ?_⟩, by rw [hl]; exact hl0,
    by rw [hp]; exact hxs, by rw [hcap, hp]; exact hblk, by rw [hcap, hp]; exact hcps, hpw⟩
  rw [hcap] at h0 ⊢
  rw [hp]
  obtain ⟨o1, o2, o3, o4, o5, -⟩ := hvec.own h0
  exact ⟨o1, o2, o3, o4, o5, ha h0⟩

/-- **The vector through a frame `X`** that misses its header, block and copies, data memory and the registry kept
outside it. -/
theorem vecOk_frame {m0 : MachineData} {ps : List (CE × BitVec 64)} {d d' : DataMem} {v : BitVec 64}
    (h : VecOk m0 ps d v) {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hk : ∀ a, ¬X a → (d.get? a).isSome → (d'.get? a).isSome)
    (hlv : ∀ a, ¬X a → (d.get? a).isSome → live d' a = live d a) (hh : ∀ i < 24, ¬X (v + BitVec.ofNat 64 i))
    (hb : ∀ a, X a → ¬InRange (ptrAt d v) (blkAt d v 32) a)
    (hc : ∀ a, X a → ∀ c ∈ ps, c.1.n ≠ 0 → ¬InRange c.2 (16 * c.1.n) a) : VecOk m0 ps d' v := by
  obtain ⟨hvec, hl, hxs, hblk, hcps, hpw⟩ := h
  have hin : ∀ (a : BitVec 64) (n k : Nat), k < n → InRange a n (a + BitVec.ofNat 64 k) := fun a n k h => by
    unfold InRange
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    omega
  have hhv : ∀ o, o + 8 ≤ 24 → word d' (v + BitVec.ofNat 64 o) = word d (v + BitVec.ofNat 64 o) :=
    fun o ho => hf.word fun i hi hx => hh (o + i) (by omega) (by rwa [BitVec.ofNat_add, ← BitVec.add_assoc])
  have hcw : word d' v = word d v := by
    have := hhv 0 (by decide)
    rwa [BitVec.add_zero] at this
  have hcap : capAt d' v = capAt d v := by unfold capAt; rw [hcw]
  have hptr : ptrAt d' v = ptrAt d v := hhv 8 (by decide)
  have hlen : lenAt d' v = lenAt d v := by unfold lenAt; rw [hhv 16 (by decide)]
  have hblkb : capAt d v ≠ 0 → ∀ i < capAt d v * 32, ¬X (ptrAt d v + BitVec.ofNat 64 i) :=
    fun hz i hi hx => hb _ hx (by
      unfold blkAt
      simp only [hz, ↓reduceIte]
      exact hin _ _ _ hi)
  refine ⟨⟨by rw [hlen, hcap]; exact hvec.le, by rw [hcap]; exact hvec.capOk, fun h0 => ?_⟩,
    by rw [hlen]; exact hl, ?_, by rw [hcap, hptr]; exact hblk, fun c hc' => ?_, hpw⟩
  · rw [hcap] at h0 ⊢
    rw [hptr]
    obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hvec.own h0
    have hd0 : (d.get? (ptrAt d v)).isSome := by
      have := o3 0 (by omega)
      rwa [BitVec.add_zero] at this
    have hx0 : ¬X (ptrAt d v) := by
      have := hblkb h0 0 (by omega)
      rwa [BitVec.add_zero] at this
    exact ⟨o1, by rw [hlv _ hx0 hd0]; exact o2, fun i hi => hk _ (hblkb h0 i hi) (o3 i hi), o4, o5, o6⟩
  · rw [hptr]
    by_cases hz : capAt d v = 0
    · have : ps.length = 0 := by have := hvec.le; omega
      rw [this] at hxs ⊢
      exact hxs
    · rw [← hxs]
      unfold elems elem
      refine List.map_congr_left fun j hj => List.map_congr_left fun i hi => hf.word fun i' hi' hx => ?_
      have hj' := List.mem_range.mp hj
      have hi'' := List.mem_range.mp hi
      have hbd := PushKit.bound (w := 4) hj' hi'' hi'
      have hl' := hvec.le
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
      exact hblkb hz _ (by omega) hx
  · obtain ⟨hz, hnz⟩ := hcps c hc'
    refine ⟨hz, fun hn => ?_⟩
    obtain ⟨f0, fM, fN, fG, fL, fA, fB, fP⟩ := hnz hn
    have hcx : ∀ i < 16 * c.1.n, ¬X (c.2 + BitVec.ofNat 64 i) := fun i hi hx => hc _ hx c hc' hn (hin _ _ _ hi)
    have hd0 : (d.get? c.2).isSome := by
      have := fM 0 (by omega)
      rwa [BitVec.add_zero] at this
    have hx0 : ¬X c.2 := by
      have := hcx 0 (by omega)
      rwa [BitVec.add_zero] at this
    refine ⟨f0, fun i hi => hk _ (hcx i hi) (fM i hi), fN, fG, by rw [hlv _ hx0 hd0]; exact fL, fA, ?_,
      by rw [hcap, hptr]; exact fP⟩
    rw [hf.bytesOf hcx]
    exact fB

end

end X86.Pilot.SweepFC
