module

public import X86.Pilot.FvPHS213b
public import X86.Pilot.FvPHSModel

/-!
# `leanvm_fv_prove`'s guest: the last group's buffer moved (`grow_one`), its blocks

`rblk_shift`: an `RHint`'s owned vector from equal bytes at another address. `Mv`: what `grow_one` on the last
group's vector does (`growPost`'s facts). `rest_of`: the blocks but the last group's buffer (`Rb`), owned, distinct,
apart from the new buffer, their registry entries and (off the vector's header) bytes kept.
-/

namespace X86.Pilot.FvPH

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.DropCoord (bufB szOf capOf ptrOf lenOf mem_buf SameB)
open X86.Pilot.Drop4 (eAt vv rAt blks eblk ins rblk)
open X86.Pilot.NodeAggModel X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn

@[expose] public section

section
variable [AllocModel] {m : MachineData}

/-- **An `RHint`'s owned vector from equal bytes** at another address. -/
theorem rblk_shift {d d' : DataMem} {r r' : BitVec 64}
    (hs : ∀ i < 40, d'.get? (r' + BitVec.ofNat 64 i) = d.get? (r + BitVec.ofNat 64 i))
    (hb : ∀ b ∈ rblk d r, live d' b.1 = live d b.1) : rblk d' r' = rblk d r := by
  have ht : Drop4.tg d' r' = Drop4.tg d r := by
    unfold Drop4.tg; rw [FvPHd.wordN_shift fun i hi => hs i (by omega)]
  have hw : ∀ o, o + 8 ≤ 40 → word d' (r' + BitVec.ofNat 64 o) = word d (r + BitVec.ofNat 64 o) := fun o ho =>
    FvPHd.word_shift fun i hi => by rw [← add_ofNat_add, ← add_ofNat_add]; exact hs _ (by omega)
  have hbuf : ∀ o, o + 16 ≤ 40 → (capOf d (r + BitVec.ofNat 64 o) ≠ 0 →
      live d' (ptrOf d (r + BitVec.ofNat 64 o)) = live d (ptrOf d (r + BitVec.ofNat 64 o))) →
      bufB d' (r' + BitVec.ofNat 64 o) = bufB d (r + BitVec.ofNat 64 o) := fun o ho hl => by
    have e1 : capOf d' (r' + BitVec.ofNat 64 o) = capOf d (r + BitVec.ofNat 64 o) := hw o (by omega)
    have e2 : ptrOf d' (r' + BitVec.ofNat 64 o) = ptrOf d (r + BitVec.ofNat 64 o) := by
      unfold ptrOf; rw [← add_ofNat_add, ← add_ofNat_add]; exact hw (o + 8) (by omega)
    unfold bufB
    rw [e1, e2]
    by_cases h0 : capOf d (r + BitVec.ofNat 64 o) = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      unfold szOf
      rw [hl h0]
  unfold rblk at hb ⊢
  rw [ht]
  rcases Drop4.cls_cases (Drop4.tg d r) with hc | hc | hc <;> simp only [hc] at hb ⊢
  · exact hbuf 16 (by decide) fun h0 => hb _ (mem_buf h0)
  · exact hbuf 8 (by decide) fun h0 => hb _ (mem_buf h0)

/-- A vector through a change keeping its header and its block's registry entry. -/
theorem vec_keep {d d' : DataMem} {v : BitVec 64} {e : Nat} (h : VecAt d v e) (hc : word d' v = word d v)
    (hp : ptrAt d' v = ptrAt d v) (hl : lenAt d' v = lenAt d v)
    (hlive : capAt d v ≠ 0 → live d' (ptrAt d v) = live d (ptrAt d v))
    (hmap : capAt d v ≠ 0 → Mapped d' (ptrAt d v) (capAt d v * e)) : VecAt d' v e := by
  have hc' : capAt d' v = capAt d v := by unfold capAt; rw [hc]
  refine ⟨by rw [hl, hc']; exact h.le, by rw [hc']; exact h.capOk, fun h0 => ?_⟩
  rw [hc'] at h0 ⊢
  rw [hp]
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := h.own h0
  exact ⟨o1, by rw [hlive h0]; exact o2, hmap h0, o4, o5, o6⟩

/-- **`grow_one` on the last group's vector** (`n' + 1` groups): full, its capacity grown, its length kept, its
buffer moved; the change in the vector's header, the two buffers, the registry and bytes data memory at the entry; the
frame's headers kept. -/
structure Mv (m : MachineData) (d d' : DataMem) (n' : Nat) : Prop where
  vec' : VecAt d' (lastV m d n') 40
  len' : lenAt d' (lastV m d n') = lenAt d (lastV m d n')
  full : lenAt d (lastV m d n') = capAt d (lastV m d n')
  gt : capAt d (lastV m d n') < capAt d' (lastV m d n')
  mv : GrowKit.Moved d d' (ptrAt d (lastV m d n')) (blkAt d (lastV m d n') 40) (ptrAt d' (lastV m d n'))
    (capAt d' (lastV m d n') * 40) 8
  so : SameOutside d d' (fun q => InRange (lastV m d n') 16 q ∨
    InRange (ptrAt d (lastV m d n')) (blkAt d (lastV m d n') 40) q ∨
    InRange (ptrAt d' (lastV m d n')) (capAt d' (lastV m d n') * 40) q ∨ InRange base size q ∨
    (m.dmem.get? q).isSome)
  w6384 : word d' (fa m 6384) = word d (fa m 6384)
  w6392 : word d' (fa m 6392) = word d (fa m 6392)
  w6400 : word d' (fa m 6400) = word d (fa m 6400)
  w480 : word d' (fa m 480) = word d (fa m 480)
  w488 : word d' (fa m 488) = word d (fa m 488)
  kp : ∀ q, ¬InRange (ptrAt d (lastV m d n')) (blkAt d (lastV m d n') 40) q → (d.get? q).isSome →
    (d'.get? q).isSome
  km : Kept m.dmem d

/-- The blocks but the last group's buffer. -/
def Rb (m : MachineData) (d : DataMem) (n' : Nat) (F : List (BitVec 64 × Nat)) : List (BitVec 64 × Nat) :=
  blks d (ptrAt d (fa m 6384)) n' ++ ins d (eAt (ptrAt d (fa m 6384)) n') (lenAt d (lastV m d n')) ++
    bufB d (fa m 6384) ++ bufB d (fa m 480) ++ F

/-- The new buffer. -/
def yB (m : MachineData) (d' d : DataMem) (n' : Nat) : BitVec 64 × Nat :=
  (ptrAt d' (lastV m d n'), capAt d' (lastV m d n') * 40)

theorem hbl_perm {d : DataMem} {F : List (BitVec 64 × Nat)} {hs : List (Nat × List HintV)} {n' : Nat}
    (hh : HintsAt d (fa m 6384) hs) (hn : hs.length = n' + 1) :
    (hbl m d ++ F).Perm (Rb m d n' F ++ bufB d (lastV m d n')) := by
  have hbl_d : hbl m d = blks d (ptrAt d (fa m 6384)) (n' + 1) ++ bufB d (fa m 6384) ++ bufB d (fa m 480) := by
    unfold hbl; rw [← hn, ← hh.len, len_fa, ptr_fa]
  rw [hbl_d, Drop4.blks_succ]
  unfold eblk Rb
  rw [List.perm_iff_count]
  intro a
  have e : lenOf d (vv (eAt (ptrAt d (fa m 6384)) n')) = lenAt d (lastV m d n') := rfl
  simp only [List.count_append, e]
  show _ = _ + List.count a (bufB d (vv (eAt (ptrAt d (fa m 6384)) n')))
  omega

/-- **The blocks but the last group's buffer**: owned, distinct, apart from it and from the new one, their
registry entries kept, their bytes off the vector's header kept. -/
theorem rest_of {d d' : DataMem} {F : List (BitVec 64 × Nat)} {hs : List (Nat × List HintV)} {n' : Nat}
    (hS : HS m d F) (hh : HintsAt d (fa m 6384) hs) (hn : hs.length = n' + 1) (hM : Mv m d d' n') :
    (Rb m d n' F).Pairwise FvPPg.DistR ∧ (∀ b ∈ Rb m d n' F, OwnF m d b) ∧
      (∀ b ∈ Rb m d n' F, ∀ x ∈ bufB d (lastV m d n'), FvPPg.DistR b x) ∧
      (∀ b ∈ Rb m d n' F, FvPPg.DistR b (yB m d' d n')) ∧
      (∀ b ∈ Rb m d n' F, live d' b.1 = live d b.1) ∧
      (∀ b ∈ Rb m d n' F, ∀ i < b.2, ¬InRange (lastV m d n') 16 (b.1 + BitVec.ofNat 64 i) →
        d'.get? (b.1 + BitVec.ofNat 64 i) = d.get? (b.1 + BitVec.ofNat 64 i)) ∧
      (∀ b ∈ Rb m d n' F, ∀ i < b.2,
        ¬InRange (ptrAt d (lastV m d n')) (blkAt d (lastV m d n') 40) (b.1 + BitVec.ofNat 64 i)) := by
  have hp := hbl_perm (F := F) hh hn
  have hown : ∀ b ∈ Rb m d n' F ++ bufB d (lastV m d n'), OwnF m d b := fun b hb => hS.own b (hp.symm.subset hb)
  have hdist : (Rb m d n' F ++ bufB d (lastV m d n')).Pairwise FvPPg.DistR :=
    (List.Perm.pairwise_iff distR_symm hp).mp hS.dist
  obtain ⟨hR, -, hRQ⟩ := List.pairwise_append.mp hdist
  have hoR : ∀ b ∈ Rb m d n' F, OwnF m d b := fun b hb => hown b (List.mem_append_left _ hb)
  have hmv := hM.mv
  have hN0 : 0 < capAt d' (lastV m d n') * 40 := by have := hM.gt; omega
  -- off the old buffer
  have hout : ∀ b ∈ Rb m d n' F, ∀ i < b.2,
      ¬InRange (ptrAt d (lastV m d n')) (blkAt d (lastV m d n') 40) (b.1 + BitVec.ofNat 64 i) := by
    intro b hb i hi hin
    by_cases hc : capAt d (lastV m d n') = 0
    · unfold blkAt at hin; rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at hin
      unfold InRange at hin; omega
    · have hc' : capOf d (lastV m d n') ≠ 0 := fun e => hc (by unfold capAt; rw [show word d _ = 0 from e]; rfl)
      have hmem := mem_buf (d := d) hc'
      have hQ := hown _ (List.mem_append_right _ hmem)
      have hsz : szOf d (ptrOf d (lastV m d n')) = blkAt d (lastV m d n') 40 := by
        unfold blkAt szOf
        rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
        show (live d (ptrAt d (vv (eAt (ptrAt d (fa m 6384)) n')))).getD 0 = _
        rw [((hh.inner n' (by omega)).1.own hc).2.1]
        rfl
      have hd := (hRQ b hb _ hmem).2
      rw [hsz] at hd
      exact not_inRange_of_apart hd (hoR b hb).2.2.2.1 (by rw [← hsz]; exact hQ.2.2.2.1) hi hin
  have hap : ∀ b ∈ Rb m d n' F, Apart (yB m d' d n').1 (yB m d' d n').2 b.1 b.2 := fun b hb =>
    PushKit.moved_apart hmv (hoR b hb).2.2.1 hN0 (Nat.pos_of_ne_zero (hoR b hb).2.2.2.2.2.1) (hout b hb)
  have hne : ∀ b ∈ Rb m d n' F, b.1 ≠ (yB m d' d n').1 := fun b hb e => by
    have := hap b hb
    unfold Apart at this
    have h0 := (hoR b hb).2.2.2.2.2.1
    rw [e] at this
    unfold yB at this
    dsimp only at this
    omega
  have hneQ : ∀ b ∈ Rb m d n' F, blkAt d (lastV m d n') 40 ≠ 0 → b.1 ≠ ptrAt d (lastV m d n') := by
    intro b hb h0 e
    have hz := hout b hb 0 (Nat.pos_of_ne_zero (hoR b hb).2.2.2.2.2.1)
    rw [BitVec.add_zero, e] at hz
    exact hz (by unfold InRange; simp; omega)
  have hlv : ∀ b ∈ Rb m d n' F, live d' b.1 = live d b.1 := fun b hb =>
    hmv.2.2.2.2.2.2.2.2.2.2 b.1 (hneQ b hb) (hne b hb)
  refine ⟨hR, hoR, hRQ, fun b hb => ⟨hne b hb, (hap b hb).symm⟩, hlv, fun b hb i hi hv => hM.so _ ?_, hout⟩
  rintro (h | h | h | h | h)
  · exact hv h
  · exact hout b hb i hi h
  · exact not_inRange_of_apart (hap b hb).symm (hoR b hb).2.2.2.1 hmv.2.1 hi h
  · exact not_inRange_of_apart (hoR b hb).2.2.2.2.1 (hoR b hb).2.2.2.1 base_nw hi h
  · rw [(hoR b hb).2.2.2.2.2.2 i hi] at h
    cases h

end

end

end X86.Pilot.FvPH
