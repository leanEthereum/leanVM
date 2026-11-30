module

public import X86.Pilot.ExecScalarsLiveKit
public import X86.Pilot.ExecScalarsMemCall

/-!
# `cpu::execute::execute_scalars`: the `Mem` through a change that misses it

`MemInv.keepL`: the `Mem`'s invariant, its decoding and its blocks through a change outside its header and blocks
that keeps each block's registry entry (the rest of the registry free to change).
-/

namespace X86.Pilot.ExecScalarsSetup

open X86 X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsKeep X86.Pilot.ExecScalarsLiveKit
open X86.Pilot.ExecScalarsMemCall

@[expose] public section

variable [AllocModel]

omit [AllocModel] in
theorem blk_ne {d : DataMem} {v : BitVec 64} {e : Nat} (hc : capAt d v ≠ 0) (he : e ≠ 0) : blkAt d v e ≠ 0 := by
  unfold blkAt
  simp only [hc, ↓reduceIte]
  exact Nat.mul_ne_zero hc he

/-- **The `Mem` through a change** outside its header and blocks, each block's registry entry kept. -/
theorem MemInv.keepL {d d' : DataMem} {M : BitVec 64} (h : MemInv d M) (hN : NoWrap M 144)
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X) (hX : ∀ q, X q → ¬InRange M 144 q ∧ ¬InMem d M q)
    (hlv : ∀ b ∈ memBlocks d M, b.2 ≠ 0 → live d' b.1 = live d b.1) :
    MemInv d' M ∧ memOf d' M = memOf d M ∧ memBlocks d' M = memBlocks d M := by
  have hA : Agree d d' M 144 := fun i hi => hf _ fun hx => (hX _ hx).1 (X86.inRange_add hN hi)
  have inB : ∀ b ∈ memBlocks d M, ∀ i < b.2, ¬X (b.1 + BitVec.ofNat 64 i) := fun b hb i hi hx =>
    (hX _ hx).2 ⟨b, hb, X86.inRange_add (h.own b hb (by omega)).2 hi⟩
  have hB : ∀ b ∈ memBlocks d M, Agree d d' b.1 b.2 := fun b hb i hi => hf _ (inB b hb i hi)
  have mA : vblk d M 24 ∈ memBlocks d M := List.mem_append_right _ (by simp)
  have mL : (GPowX.mP d (at' M 24), 24 * GPowX.mN d (at' M 24)) ∈ memBlocks d M :=
    List.mem_append_right _ (by simp)
  have mC : vblk d (at' M 56) 8 ∈ memBlocks d M := List.mem_append_right _ (by simp)
  have mE : vblk d (at' M 80) 8 ∈ memBlocks d M := List.mem_append_right _ (by simp)
  have mU : vblk d (at' M 104) 4 ∈ memBlocks d M := List.mem_append_right _ (by simp)
  have mP : ∀ j < lenAt d M, (pptr d M j, 1572864) ∈ memBlocks d M := fun j hj =>
    List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
  have hO : Outside d M X := ⟨fun i hi hx => (hX _ hx).1 (X86.inRange_add hN (by omega)),
    fun i hi => inB _ mA i hi, fun j hj i hi => inB _ (mP j hj) i hi⟩
  obtain ⟨pg, -, hlen, hpp⟩ := pagesAt_keepL h.pages hf hO
    (fun hc => hlv _ mA (blk_ne hc (by decide))) (fun j hj => hlv _ (mP j hj) (by show (1572864 : Nat) ≠ 0; decide))
  have e24 : (at' M 24).toNat = M.toNat + 24 := by
    have := hN
    unfold NoWrap at this
    exact X86.Sym.toNat_add_ofNat _ _ (by omega)
  have hNt := hN
  unfold NoWrap at hNt
  obtain ⟨lk, -, -⟩ := GPowX.MapOk.keep h.links hf (fun q hx => ⟨fun hq => (hX q hx).1 (by
      rw [X86.Sym.inRange_iff (by rw [e24]; omega), e24] at hq
      rw [X86.Sym.inRange_iff (by omega)]
      omega), fun _ hq => (hX q hx).2 ⟨_, mL, hq⟩⟩) (fun h0 => hlv _ mL (by omega))
  have vk : ∀ o e, e ≠ 0 → o + 24 ≤ 144 → vblk d (at' M o) e ∈ memBlocks d M → VecAt d (at' M o) e →
      VecAt d' (at' M o) e := fun o e he ho hm hv =>
    vecAt_keepL hv (hA.sub ho) (fun hc i hi => hB _ hm i (by
      show i < blkAt d (at' M o) e
      unfold blkAt; simp only [hc, ↓reduceIte]; exact hi)) (fun hc => hlv _ hm (blk_ne hc he))
  have hM24 : Agree d d' (at' M 24) 32 := hA.sub (by decide)
  have hmP : GPowX.mP d' (at' M 24) = GPowX.mP d (at' M 24) := hM24.atR (o := 8) (by decide)
  have hmN : GPowX.mN d' (at' M 24) = GPowX.mN d (at' M 24) := by
    unfold GPowX.mN; rw [hM24.atR (o := 16) (by decide)]
  have hmL : GPowX.mL d' (at' M 24) = GPowX.mL d (at' M 24) := by
    unfold GPowX.mL; rw [hM24.atR (o := 24) (by decide)]
  have hA0 : Agree d d' M 24 := fun i hi => hA i (by omega)
  have eB : memBlocks d' M = memBlocks d M := by
    unfold memBlocks
    rw [hlen, vblk_eq hA0, hmP, hmN, vblk_eq (hA.sub (o := 56) (k := 24) (by decide)),
      vblk_eq (hA.sub (o := 80) (k := 24) (by decide)), vblk_eq (hA.sub (o := 104) (k := 24) (by decide))]
    congr 1
    exact List.map_congr_left fun j hj => by rw [hpp j (List.mem_range.mp hj)]
  have hu : UsedOk d' M := by
    have := h.used
    unfold UsedOk usedAt at this ⊢
    rw [hA.atR (o := 128) (by decide), hlen]
    exact this
  refine ⟨⟨pg, hu, lk, vk 56 8 (by decide) (by decide) mC h.chains, vk 80 8 (by decide) (by decide) mE h.edges,
    vk 104 4 (by decide) (by decide) mU h.unread, by rw [eB]; exact h.apart, fun b hb h0 => ?_,
    fun hn => by rw [hmN, hmL] at *; exact h.half hn, fun b hb h0 => h.gh b (by rw [eB] at hb; exact hb) h0⟩,
    memOf_congr ⟨hA, agree_mono (hB _ mA) (vec_part h.pages.vec), fun j hj => hB _ (mP j hj), hB _ mL,
      agree_mono (hB _ mC) (vec_part h.chains), agree_mono (hB _ mE) (vec_part h.edges),
      agree_mono (hB _ mU) (vec_part h.unread)⟩, eB⟩
  rw [eB] at hb
  exact ⟨Agree.mapped (hB b hb) (h.own b hb h0).1, (h.own b hb h0).2⟩

end

end X86.Pilot.ExecScalarsSetup
