module

public import X86.Pilot.FvPHG3

/-!
# `leanvm_fv_prove`'s guest: the groups' buffer moved (`grow_one`), `HS` and `HintsAt`

`MvG`: what `grow_one` on the groups' vector does. `rest_ofG`: the blocks but the groups' buffer (`RbG`) owned,
distinct, apart from the new buffer, their registry entries and bytes kept. `hs_moveG`: `HS` with the same pending
blocks and the hints' vector holding the same groups, its buffer the new one.
-/

namespace X86.Pilot.FvPH

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.DropCoord (bufB szOf capOf ptrOf lenOf mem_buf SameB same_off)
open X86.Pilot.Drop4 (eAt vv rAt blks eblk ins rblk)
open X86.Pilot.NodeAggModel X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn

@[expose] public section

section
variable [AllocModel] {m : MachineData}

/-- **`grow_one` on the groups' vector**: full, its capacity grown, its length kept, its buffer moved; the change in
the two buffers, the registry and bytes data memory at the entry; the instructions' header kept. -/
structure MvG (m : MachineData) (d d' : DataMem) : Prop where
  vec' : VecAt d' (fa m 6384) 32
  len' : lenAt d' (fa m 6384) = lenAt d (fa m 6384)
  full : lenAt d (fa m 6384) = capAt d (fa m 6384)
  gt : capAt d (fa m 6384) < capAt d' (fa m 6384)
  mv : GrowKit.Moved d d' (ptrAt d (fa m 6384)) (blkAt d (fa m 6384) 32) (ptrAt d' (fa m 6384))
    (capAt d' (fa m 6384) * 32) 8
  so : SameOutside d d' (fun q => InRange (ptrAt d (fa m 6384)) (blkAt d (fa m 6384) 32) q ∨
    InRange (ptrAt d' (fa m 6384)) (capAt d' (fa m 6384) * 32) q ∨ InRange base size q ∨ (m.dmem.get? q).isSome)
  w480 : word d' (fa m 480) = word d (fa m 480)
  w488 : word d' (fa m 488) = word d (fa m 488)
  kp : ∀ q, ¬InRange (ptrAt d (fa m 6384)) (blkAt d (fa m 6384) 32) q → (d.get? q).isSome → (d'.get? q).isSome
  km : Kept m.dmem d

/-- The blocks but the groups' buffer. -/
def RbG (m : MachineData) (d : DataMem) (n : Nat) (F : List (BitVec 64 × Nat)) : List (BitVec 64 × Nat) :=
  blks d (ptrAt d (fa m 6384)) n ++ bufB d (fa m 480) ++ F

theorem hbl_permG {d : DataMem} {F : List (BitVec 64 × Nat)} {hs : List (Nat × List HintV)}
    (hh : HintsAt d (fa m 6384) hs) : (hbl m d ++ F).Perm (RbG m d hs.length F ++ bufB d (fa m 6384)) := by
  have e : hbl m d = blks d (ptrAt d (fa m 6384)) hs.length ++ bufB d (fa m 6384) ++ bufB d (fa m 480) := by
    unfold hbl; rw [← hh.len, len_fa, ptr_fa]
  rw [e]
  unfold RbG
  rw [List.perm_iff_count]
  intro a
  simp only [List.count_append]
  omega

/-- The old buffer's size. -/
theorem blk_old {d : DataMem} {F : List (BitVec 64 × Nat)} {hs : List (Nat × List HintV)} (hS : HS m d F)
    (hh : HintsAt d (fa m 6384) hs) (h0 : capAt d (fa m 6384) ≠ 0) :
    bufB d (fa m 6384) = [(ptrAt d (fa m 6384), blkAt d (fa m 6384) 32)] ∧
      OwnF m d (ptrAt d (fa m 6384), blkAt d (fa m 6384) 32) := by
  have hb : blkAt d (fa m 6384) 32 = capAt d (fa m 6384) * 32 := by
    unfold blkAt; rw [ite_eq_right_of_eq_false _ _ (eq_false h0)]
  rw [hb]
  exact hints_own hS hh h0

/-- **The blocks but the groups' buffer**: owned, distinct, off the old buffer, apart from the new one, their
registry entries and bytes kept. -/
theorem rest_ofG {d d' : DataMem} {F : List (BitVec 64 × Nat)} {hs : List (Nat × List HintV)} (hS : HS m d F)
    (hh : HintsAt d (fa m 6384) hs) (hM : MvG m d d') :
    (RbG m d hs.length F).Pairwise FvPPg.DistR ∧ (∀ b ∈ RbG m d hs.length F, OwnF m d b) ∧
      (∀ b ∈ RbG m d hs.length F, FvPPg.DistR b (ptrAt d' (fa m 6384), capAt d' (fa m 6384) * 32)) ∧
      (∀ b ∈ RbG m d hs.length F, live d' b.1 = live d b.1) ∧
      (∀ b ∈ RbG m d hs.length F, SameB d d' b.1 b.2) ∧
      (∀ b ∈ RbG m d hs.length F, ∀ i < b.2,
        ¬InRange (ptrAt d (fa m 6384)) (blkAt d (fa m 6384) 32) (b.1 + BitVec.ofNat 64 i)) := by
  have hp := hbl_permG (F := F) hh
  have hown : ∀ b ∈ RbG m d hs.length F ++ bufB d (fa m 6384), OwnF m d b := fun b hb =>
    hS.own b (hp.symm.subset hb)
  have hdist : (RbG m d hs.length F ++ bufB d (fa m 6384)).Pairwise FvPPg.DistR :=
    (List.Perm.pairwise_iff distR_symm hp).mp hS.dist
  obtain ⟨hR, -, hRQ⟩ := List.pairwise_append.mp hdist
  have hoR : ∀ b ∈ RbG m d hs.length F, OwnF m d b := fun b hb => hown b (List.mem_append_left _ hb)
  have hmv := hM.mv
  have hN0 : 0 < capAt d' (fa m 6384) * 32 := by have := hM.gt; omega
  have hout : ∀ b ∈ RbG m d hs.length F, ∀ i < b.2,
      ¬InRange (ptrAt d (fa m 6384)) (blkAt d (fa m 6384) 32) (b.1 + BitVec.ofNat 64 i) := by
    intro b hb i hi hin
    by_cases hc : capAt d (fa m 6384) = 0
    · unfold blkAt at hin; rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at hin
      unfold InRange at hin; omega
    · obtain ⟨hB, hQ⟩ := blk_old hS hh hc
      have hd := (hRQ b hb _ (by rw [hB]; exact List.mem_singleton_self _)).2
      exact not_inRange_of_apart hd (hoR b hb).2.2.2.1 hQ.2.2.2.1 hi hin
  have hap : ∀ b ∈ RbG m d hs.length F, Apart (ptrAt d' (fa m 6384)) (capAt d' (fa m 6384) * 32) b.1 b.2 :=
    fun b hb => PushKit.moved_apart hmv (hoR b hb).2.2.1 hN0 (Nat.pos_of_ne_zero (hoR b hb).2.2.2.2.2.1)
      (hout b hb)
  have hne : ∀ b ∈ RbG m d hs.length F, b.1 ≠ ptrAt d' (fa m 6384) := fun b hb e => by
    have := hap b hb
    unfold Apart at this
    have h0 := (hoR b hb).2.2.2.2.2.1
    rw [e] at this
    omega
  have hneQ : ∀ b ∈ RbG m d hs.length F, blkAt d (fa m 6384) 32 ≠ 0 → b.1 ≠ ptrAt d (fa m 6384) := by
    intro b hb h0 e
    have hz := hout b hb 0 (Nat.pos_of_ne_zero (hoR b hb).2.2.2.2.2.1)
    rw [BitVec.add_zero, e] at hz
    exact hz (by unfold InRange; simp; omega)
  have hlv : ∀ b ∈ RbG m d hs.length F, live d' b.1 = live d b.1 := fun b hb =>
    hmv.2.2.2.2.2.2.2.2.2.2 b.1 (hneQ b hb) (hne b hb)
  refine ⟨hR, hoR, fun b hb => ⟨hne b hb, (hap b hb).symm⟩, hlv, fun b hb i hi => hM.so _ ?_, hout⟩
  rintro (h | h | h | h)
  · exact hout b hb i hi h
  · exact not_inRange_of_apart (hap b hb).symm (hoR b hb).2.2.2.1 hmv.2.1 hi h
  · exact not_inRange_of_apart (hoR b hb).2.2.2.2.1 (hoR b hb).2.2.2.1 base_nw hi h
  · rw [(hoR b hb).2.2.2.2.2.2 i hi] at h
    cases h

end

end

end X86.Pilot.FvPH
