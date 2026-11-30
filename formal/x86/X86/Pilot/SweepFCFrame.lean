module

public import X86.Pilot.SweepFCKit

/-!
# `cpu::finish_claims`: `Mem` through a frame

`mem_frame`: `Mem` through writes outside the header, the vector's block and the copies, within `Y`, the registry
kept at data memory.
-/

namespace X86.Pilot.SweepFC

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ColKappa

@[expose] public section

variable [AllocModel]

/-- **`Mem` through a frame `X`** that misses the header, the block and the copies and lies in `Y`, the registry kept
at data memory. -/
theorem mem_frame {m0 : MachineData} {ps : List (CE × BitVec 64)} {d d' : DataMem} (hM : Mem m0 ps d)
    (hk0 : Kept m0.dmem d) (hk : Kept d d') {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hlv : ∀ a, (d.get? a).isSome → live d' a = live d a) (hY : ∀ a, X a → Y m0 a)
    (hh : ∀ a, X a → ¬InRange (hv m0) 24 a)
    (hb : ∀ a, X a → ¬InRange (ptrAt d (hv m0)) (blkAt d (hv m0) 32) a)
    (hc : ∀ a, X a → ∀ c ∈ ps, c.1.n ≠ 0 → ¬InRange c.2 (16 * c.1.n) a) : Mem m0 ps d' := by
  obtain ⟨⟨hvec, hl, hxs, hblk, hcps, hpw⟩, hfr, hlv0⟩ := hM
  have hin : ∀ (a : BitVec 64) (n k : Nat), k < n → InRange a n (a + BitVec.ofNat 64 k) := fun a n k h => by
    unfold InRange
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    omega
  have hhv : ∀ o, o + 8 ≤ 24 → word d' (hv m0 + BitVec.ofNat 64 o) = word d (hv m0 + BitVec.ofNat 64 o) :=
    fun o ho => hf.word fun i hi hx => hh _ hx (by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hin _ _ _ (by omega))
  have hcw : word d' (hv m0) = word d (hv m0) := by
    have := hhv 0 (by decide)
    rwa [BitVec.add_zero] at this
  have hcap : capAt d' (hv m0) = capAt d (hv m0) := by unfold capAt; rw [hcw]
  have hptr : ptrAt d' (hv m0) = ptrAt d (hv m0) := hhv 8 (by decide)
  have hlen : lenAt d' (hv m0) = lenAt d (hv m0) := by unfold lenAt; rw [hhv 16 (by decide)]
  have hblkb : capAt d (hv m0) ≠ 0 → ∀ i < capAt d (hv m0) * 32, ¬X (ptrAt d (hv m0) + BitVec.ofNat 64 i) :=
    fun hz i hi hx => hb _ hx (by
      unfold blkAt
      simp only [hz, ↓reduceIte]
      exact hin _ _ _ hi)
  refine ⟨⟨⟨by rw [hlen, hcap]; exact hvec.le, by rw [hcap]; exact hvec.capOk, fun h0 => ?_⟩,
    by rw [hlen]; exact hl, ?_, by rw [hcap, hptr]; exact hblk, fun c hc' => ?_, hpw⟩,
    fun a ha => (hf a fun hx => ha (hY a hx)).trans (hfr a ha),
    fun a h8 ha => (hlv a (hk0 a ha)).trans (hlv0 a h8 ha)⟩
  · rw [hcap] at h0 ⊢
    rw [hptr]
    obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hvec.own h0
    have hd0 : (d.get? (ptrAt d (hv m0))).isSome := by
      have := o3 0 (by omega)
      rwa [BitVec.add_zero] at this
    exact ⟨o1, by rw [hlv _ hd0]; exact o2, o3.of_kept hk, o4, o5, o6⟩
  · rw [hptr]
    by_cases hz : capAt d (hv m0) = 0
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
    have hd0 : (d.get? c.2).isSome := by
      have := fM 0 (by omega)
      rwa [BitVec.add_zero] at this
    refine ⟨f0, fM.of_kept hk, fN, fG, by rw [hlv _ hd0]; exact fL, fA, ?_, by rw [hcap, hptr]; exact fP⟩
    rw [hf.bytesOf fun i hi hx => hc _ hx c hc' hn (hin _ _ _ hi)]
    exact fB

end

end X86.Pilot.SweepFC
