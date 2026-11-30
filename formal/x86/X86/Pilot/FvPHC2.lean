module

public import X86.Pilot.FvPHC1

/-!
# `leanvm_fv_prove`'s guest: the loop's blocks through a change off their bytes, and `malloc`

`HS.keepX`: `HS` and `HintsAt` through a change outside `X`, where `X` misses the blocks' bytes, their registry
entries and the headers kept (the registry may gain entries). `hs_add`: a fresh block joins the pending ones.
-/

namespace X86.Pilot.FvPH

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.DropCoord (bufB szOf capOf ptrOf SameB same_off mem_buf)
open X86.Pilot.Drop5 (same_word bufB_congr)
open X86.Pilot.NodeAggModel X86.Pilot.FvPModel X86.Pilot.FvPCuts

@[expose] public section

section
variable [AllocModel] {m : MachineData}

/-- **`HS` and `HintsAt` through a change off the blocks' bytes** keeping their registry entries and the headers. -/
theorem HS.keepX {d d' : DataMem} {F : List (BitVec 64 × Nat)} {hs : List (Nat × List HintV)} (hS : HS m d F)
    (hh : HintsAt d (fa m 6384) hs) {X : BitVec 64 → Prop} (hso : SameOutside d d' X)
    (hX : ∀ b ∈ hbl m d ++ F, ∀ i < b.2, ¬X (b.1 + BitVec.ofNat 64 i))
    (hlv : ∀ b ∈ hbl m d ++ F, live d' b.1 = live d b.1)
    (w480 : word d' (fa m 480) = word d (fa m 480)) (w488 : word d' (fa m 488) = word d (fa m 488))
    (w6384 : word d' (fa m 6384) = word d (fa m 6384)) (w6392 : word d' (fa m 6392) = word d (fa m 6392))
    (w6400 : word d' (fa m 6400) = word d (fa m 6400)) :
    HS m d' F ∧ HintsAt d' (fa m 6384) hs ∧ hbl m d' = hbl m d := by
  have hown := hS.own
  have same : ∀ b ∈ hbl m d ++ F, SameB d d' b.1 b.2 := fun b hb i hi => hso _ (hX b hb i hi)
  have hp : ptrAt d' (fa m 6384) = ptrAt d (fa m 6384) := by rw [FvPH.ptr_fa, FvPH.ptr_fa]; exact w6392
  have hl : lenAt d' (fa m 6384) = lenAt d (fa m 6384) := by rw [FvPH.len_fa, FvPH.len_fa]; exact congrArg _ w6400
  have hpg : ptrAt d (fa m 6384) = word d (fa m 6392) := by rw [FvPH.ptr_fa]
  have hng : hs.length = (word d (fa m 6400)).toNat := by rw [← hh.len, FvPH.len_fa]
  have inBl : ∀ b ∈ Drop4.blks d (ptrAt d (fa m 6384)) hs.length, b ∈ hbl m d ++ F := fun b hb => by
    unfold hbl; rw [← hpg, ← hng]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hb))
  have in84 : ∀ b ∈ bufB d (fa m 6384), b ∈ hbl m d ++ F := fun b hb =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hb))
  have in80 : ∀ b ∈ bufB d (fa m 480), b ∈ hbl m d ++ F := fun b hb =>
    List.mem_append_left _ (List.mem_append_right _ hb)
  -- a vector's block among them: its registry entry and its bytes kept
  have vk : ∀ {v : BitVec 64} {e : Nat}, VecAt d v e →
      (capAt d v ≠ 0 → (ptrAt d v, szOf d (ptrAt d v)) ∈ hbl m d ++ F) →
      word d' v = word d v → ptrAt d' v = ptrAt d v → lenAt d' v = lenAt d v → VecAt d' v e := by
    intro v e hv hm hc hpv hlv'
    refine vec_keep hv hc hpv hlv' (fun h0 => hlv _ (hm h0)) fun h0 i hi => ?_
    have hsz : szOf d (ptrAt d v) = capAt d v * e := by unfold szOf; rw [(hv.own h0).2.1]; rfl
    have := same _ (hm h0) i (by dsimp only; rw [hsz]; exact hi)
    dsimp only at this
    rw [this]
    exact (hv.own h0).2.2.1 i hi
  have hE : capAt d (fa m 6384) ≠ 0 → (ptrAt d (fa m 6384), szOf d (ptrAt d (fa m 6384))) ∈ hbl m d ++ F :=
    fun h0 => in84 _ (mem_buf (d := d) (fun e => h0 (by unfold capAt; rw [show word d _ = 0 from e]; rfl)))
  have hel : SameB d d' (ptrAt d (fa m 6384)) (32 * hs.length) := by
    by_cases h0 : capAt d (fa m 6384) = 0
    · have := hh.vec.le; rw [h0, hh.len] at this
      intro i hi; omega
    · have := hh.vec.le; rw [hh.len] at this
      have hsz : szOf d (ptrAt d (fa m 6384)) = capAt d (fa m 6384) * 32 := by
        unfold szOf; rw [(hh.vec.own h0).2.1]; rfl
      exact fun i hi => same _ (hE h0) i (by dsimp only; rw [hsz]; omega)
  have hblk : ∀ b ∈ Drop4.blks d (ptrAt d (fa m 6384)) hs.length, SameB d d' b.1 b.2 ∧ live d' b.1 = live d b.1 :=
    fun b hb => ⟨same b (inBl b hb), hlv b (inBl b hb)⟩
  obtain ⟨hg', hbl'⟩ := Drop4.congr hh.good hel hblk
  have b1 : bufB d' (fa m 6384) = bufB d (fa m 6384) :=
    bufB_congr (by unfold capOf; exact w6384) (by unfold ptrOf; rw [FvPNode.fa_add]; exact w6392)
      (fun h0 => hlv _ (in84 _ (mem_buf h0)))
  have b2 : bufB d' (fa m 480) = bufB d (fa m 480) :=
    bufB_congr (by unfold capOf; exact w480) (by unfold ptrOf; rw [FvPNode.fa_add]; exact w488)
      (fun h0 => hlv _ (in80 _ (mem_buf h0)))
  have hhb : hbl m d' = hbl m d := by
    unfold hbl
    rw [b1, b2, w6392, w6400, ← hpg, ← hng, hbl']
  refine ⟨⟨fun b hb => ?_, ?_⟩, ⟨vk hh.vec hE w6384 hp hl, by rw [hl]; exact hh.len, fun g hg0 => ?_,
    by rw [hp]; exact hg', fun b hb => ?_, fun h0 => ?_, fun g hg0 => ?_, hh.pcLt,
    dec_keep hh hp hel hblk⟩, hhb⟩
  · rw [hhb] at hb
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hown b hb
    exact ⟨h1, by rw [hlv b hb]; exact h2, fun i hi => by rw [same b hb i hi]; exact h3 i hi, h4, h5, h6, h7⟩
  · rw [hhb]; exact hS.dist
  · rw [hp, wordN_congr (same_off hel (o := 32 * g) (w := 4) (by omega))]
    exact hh.pc g hg0
  · rw [hp, hbl'] at hb
    exact hh.pos b hb
  · have hc : capAt d' (fa m 6384) = capAt d (fa m 6384) := by unfold capAt; rw [w6384]
    rw [hp]; exact hh.p8 (hc ▸ h0)
  · rw [hp]
    have hs32 : SameB d d' (Drop4.eAt (ptrAt d (fa m 6384)) g) 32 := same_off hel (o := 32 * g) (by omega)
    have hv : SameB d d' (Drop4.vv (Drop4.eAt (ptrAt d (fa m 6384)) g)) 24 := same_off hs32 (o := 8) (by omega)
    have w0 := same_word hv (o := 0) (by omega)
    have w8 := same_word hv (o := 8) (by omega)
    have w16 := same_word hv (o := 16) (by omega)
    rw [BitVec.add_zero] at w0
    obtain ⟨iv, il⟩ := hh.inner g hg0
    have hlen' : lenAt d' (Drop4.vv (Drop4.eAt (ptrAt d (fa m 6384)) g)) =
        lenAt d (Drop4.vv (Drop4.eAt (ptrAt d (fa m 6384)) g)) := by unfold lenAt; rw [w16]
    refine ⟨vk iv (fun h0 => inBl _ (Drop4.mem_blks hg0 (List.mem_append_right _ (mem_buf (d := d) ?_)))) w0 w8 hlen',
      by rw [hlen']; exact il⟩
    exact fun e => h0 (by unfold capAt; rw [show word d _ = 0 from e]; rfl)

omit [AllocModel] in
theorem distR_symm' {b b' : BitVec 64 × Nat} (h : FvPPg.DistR b b') : FvPPg.DistR b' b := ⟨h.1.symm, h.2.symm⟩

/-- **A fresh block joins** the pending ones: owned, registered, not data memory before. -/
theorem hs_add {d : DataMem} {F : List (BitVec 64 × Nat)} (hS : HS m d F) {R : BitVec 64} {n : Nat}
    (hown : OwnF m d (R, n)) (hnone : ∀ b ∈ hbl m d ++ F, ∀ i < n, ¬InRange b.1 b.2 (R + BitVec.ofNat 64 i))
    (hne : ∀ b ∈ hbl m d ++ F, b.1 ≠ R) : HS m d (F ++ [(R, n)]) := by
  refine ⟨fun b hb => ?_, ?_⟩
  · rw [← List.append_assoc] at hb
    rcases List.mem_append.mp hb with hb | hb
    · exact hS.own b hb
    · rw [List.mem_singleton.mp hb]; exact hown
  · rw [← List.append_assoc]
    refine List.pairwise_append.mpr ⟨hS.dist, List.pairwise_singleton _ _, fun b hb x hx => ?_⟩
    rw [List.mem_singleton.mp hx]
    have ho := hS.own b hb
    exact ⟨hne b hb, (FvPPg.distR_of ho.2.2.2.1 ho.2.2.2.2.2.1 hown.2.2.2.2.2.1 (hnone b hb)).2⟩

end

end

end X86.Pilot.FvPH
