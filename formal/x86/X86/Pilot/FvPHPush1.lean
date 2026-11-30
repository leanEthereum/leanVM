module

public import X86.Pilot.FvPHKit

/-!
# `leanvm_fv_prove`'s guest: an `RHint` pushed to the last group, the blocks

`PW`: the push's change among the bytes not data memory at the entry (the 40-byte slot and the vector's length word).
`blks_push`: `Drop_4`'s blocks after it are the earlier groups', the last group's earlier `RHint`s', the new `RHint`'s,
the last group's buffer.
-/

namespace X86.Pilot.FvPH

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.DropCoord (bufB szOf capOf ptrOf lenOf SameB same_off mem_buf)
open X86.Pilot.Drop5 (same_word same_cap same_ptr bufB_congr)
open X86.Pilot.Drop4 (eAt vv rAt blks eblk ins rblk)
open X86.Pilot.NodeAggModel X86.Pilot.FvPModel X86.Pilot.FvPCuts

@[expose] public section

/-- Bytes `[o, o + k)` from `x1` miss bytes `[o', o' + w)` from `x2`: the ranges in two blocks apart, or at disjoint
offsets of one. -/
theorem off_out {x1 x2 : BitVec 64} {n1 n2 o k o' w : Nat} (hnw1 : NoWrap x1 n1) (hnw2 : NoWrap x2 n2)
    (hk : o + k ≤ n1) (hw : o' + w ≤ n2) (h : Apart x1 n1 x2 n2 ∨ (x1 = x2 ∧ (o + k ≤ o' ∨ o' + w ≤ o))) :
    ∀ i < k, ¬InRange (x2 + BitVec.ofNat 64 o') w (x1 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  intro i hi hin
  unfold NoWrap at hnw1 hnw2
  have e1 : (x1 + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = x1.toNat + o + i := by
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
  have hw0 : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h0 | h0
    · subst h0; unfold InRange at hin; omega
    · exact h0
  rw [inRange_iff (NoWrap.shift hnw2 hw hw0), e1, toNat_add_ofNat _ _ (by omega)] at hin
  rcases h with h | ⟨rfl, h⟩
  · unfold Apart at h; omega
  · omega

section
variable [AllocModel] {m : MachineData}

/-- **The push's change**: every byte not data memory at the entry but the slot's and the length word's kept. -/
def PW (m : MachineData) (d d' : DataMem) (s lw : BitVec 64) : Prop :=
  ∀ q, m.dmem.get? q = none → ¬InRange s 40 q → ¬InRange lw 8 q → d'.get? q = d.get? q

/-- An owned block's part off the slot and the length word: kept. -/
theorem pw_same {d d' : DataMem} {s lw : BitVec 64} (hW : PW m d d' s lw) {b : BitVec 64 × Nat} (hb : OwnF m d b)
    {o k : Nat} (hk : o + k ≤ b.2) (hs : ∀ i < k, ¬InRange s 40 (b.1 + BitVec.ofNat 64 o + BitVec.ofNat 64 i))
    (hl : ∀ i < k, ¬InRange lw 8 (b.1 + BitVec.ofNat 64 o + BitVec.ofNat 64 i)) :
    SameB d d' (b.1 + BitVec.ofNat 64 o) k := fun i hi => by
  refine hW _ ?_ (hs i hi) (hl i hi)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hb.2.2.2.2.2.2 _ (by omega)

/-- **`Drop_4`'s blocks after a push to the last group** (`n' + 1` groups at `p`, in the owned block `E`): the
earlier groups', the last group's earlier `RHint`s', the new `RHint`'s (at the slot), the last group's buffer. -/
theorem blks_push {d d' : DataMem} {p : BitVec 64} {n' : Nat} {E : BitVec 64 × Nat}
    (hg : Drop4.Good d p (n' + 1)) (hB : ∀ b ∈ blks d p (n' + 1), OwnF m d b)
    (hD : (blks d p (n' + 1)).Pairwise FvPPg.DistR) (hE : OwnF m d E) (hEp : E.1 = p) (hE32 : 32 * (n' + 1) ≤ E.2)
    (hED : ∀ b ∈ blks d p (n' + 1), FvPPg.DistR b E) (hc : capOf d (vv (eAt p n')) ≠ 0)
    (hsz : 40 * (lenOf d (vv (eAt p n')) + 1) ≤ szOf d (ptrOf d (vv (eAt p n'))))
    (hW : PW m d d' (rAt d (eAt p n') (lenOf d (vv (eAt p n')))) (vv (eAt p n') + BitVec.ofNat 64 16))
    (hlen : lenOf d' (vv (eAt p n')) = lenOf d (vv (eAt p n')) + 1) (hlv : ∀ q, live d' q = live d q) :
    blks d' p (n' + 1) = blks d p n' ++ ins d (eAt p n') (lenOf d (vv (eAt p n'))) ++
      rblk d' (rAt d (eAt p n') (lenOf d (vv (eAt p n')))) ++ bufB d (vv (eAt p n')) ∧
    SameB d d' p (32 * n' + 24) ∧
    (∀ j < lenOf d (vv (eAt p n')), SameB d d' (rAt d (eAt p n') j) 40) ∧ Drop4.Good d' p n' ∧
    (∀ b ∈ blks d p n' ++ ins d (eAt p n') (lenOf d (vv (eAt p n'))), SameB d d' b.1 b.2) ∧
    ∀ b : BitVec 64 × Nat, OwnF m d b →
      FvPPg.DistR b (ptrOf d (vv (eAt p n')), szOf d (ptrOf d (vv (eAt p n')))) → FvPPg.DistR b E →
      SameB d d' b.1 b.2 := by
  generalize hL : lenOf d (vv (eAt p n')) = L at hsz hW hlen ⊢
  have hQ : (ptrOf d (vv (eAt p n')), szOf d (ptrOf d (vv (eAt p n')))) ∈ blks d p (n' + 1) :=
    Drop4.mem_blks (Nat.lt_succ_self n') (List.mem_append_right _ (mem_buf hc))
  have hQo := hB _ hQ
  have hEQ := (hED _ hQ).2.symm
  have hd : (blks d p n' ++ ins d (eAt p n') L ++ bufB d (vv (eAt p n'))).Pairwise FvPPg.DistR := by
    have := hD; rw [Drop4.blks_succ] at this; unfold eblk at this; rw [hL, ← List.append_assoc] at this; exact this
  have hX := (List.pairwise_append.mp hd).2.2
  have hs : rAt d (eAt p n') L = (ptrOf d (vv (eAt p n'))) + BitVec.ofNat 64 (40 * L) := rfl
  have hlw : vv (eAt p n') + BitVec.ofNat 64 16 = E.1 + BitVec.ofNat 64 (32 * n' + 24) := by
    unfold vv eAt; rw [hEp, ← add_ofNat_add, ← add_ofNat_add, show 32 * n' + 8 + 16 = 32 * n' + 24 by omega]
  have hv : vv (eAt p n') = E.1 + BitVec.ofNat 64 (32 * n' + 8) := by
    unfold vv eAt; rw [hEp, ← add_ofNat_add]
  have hp0 : p = E.1 + BitVec.ofNat 64 0 := by rw [hEp, BitVec.add_zero]
  rw [hs, hlw] at hW
  have nE := hE.2.2.2.1
  have nQ := hQo.2.2.2.1
  -- the earlier groups' elements and the last group's header
  have sAll : SameB d d' p (32 * n' + 24) := by
    rw [hp0]
    exact pw_same hW hE (by omega) (off_out nE nQ (by omega) hsz (.inl hEQ))
      (off_out nE nE (by omega) (by omega) (.inr ⟨rfl, .inl (by omega)⟩))
  have sEl : SameB d d' p (32 * n') := fun i hi => sAll i (by omega)
  have sV : SameB d d' (vv (eAt p n')) 16 := by
    have := same_off sAll (o := 32 * n' + 8) (w := 16) (by omega)
    rwa [show vv (eAt p n') = p + BitVec.ofNat 64 (32 * n' + 8) by unfold vv eAt; rw [← add_ofNat_add]]
  -- a block before the last group's buffer
  have sB : ∀ b ∈ blks d p n' ++ ins d (eAt p n') L, SameB d d' b.1 b.2 := fun b hb => by
    have hb' : b ∈ blks d p (n' + 1) := by
      rw [Drop4.blks_succ]; unfold eblk; rw [hL, ← List.append_assoc]; exact List.mem_append_left _ hb
    have ho := hB b hb'
    have h0 := pw_same hW ho (o := 0) (k := b.2) (by omega)
      (fun i hi => by
        have := off_out ho.2.2.2.1 nQ (o := 0) (k := b.2) (by omega) hsz (.inl (hX b hb _ (mem_buf hc)).2) i hi
        exact this)
      (fun i hi => off_out ho.2.2.2.1 nE (o := 0) (k := b.2) (by omega) (by omega) (.inl (hED b hb').2) i hi)
    rw [BitVec.add_zero] at h0
    exact h0
  have sAny : ∀ b : BitVec 64 × Nat, OwnF m d b →
      FvPPg.DistR b (ptrOf d (vv (eAt p n')), szOf d (ptrOf d (vv (eAt p n')))) → FvPPg.DistR b E →
      SameB d d' b.1 b.2 := fun b ho hq he => by
    have h0 := pw_same hW ho (o := 0) (k := b.2) (by omega)
      (fun i hi => off_out ho.2.2.2.1 nQ (o := 0) (k := b.2) (by omega) hsz (.inl hq.2) i hi)
      (fun i hi => off_out ho.2.2.2.1 nE (o := 0) (k := b.2) (by omega) (by omega) (.inl he.2) i hi)
    rw [BitVec.add_zero] at h0
    exact h0
  obtain ⟨hg', hfirst⟩ := Drop4.congr (fun i hi => hg i (by omega)) sEl fun b hb =>
      ⟨sB b (List.mem_append_left _ hb), hlv _⟩
  have sR : ∀ j < L, SameB d d' (rAt d (eAt p n') j) 40 := fun j hj =>
    pw_same hW hQo (o := 40 * j) (k := 40) (by omega)
      (off_out nQ nQ (by omega) hsz (.inr ⟨rfl, .inl (by omega)⟩))
      (off_out nQ nE (by omega) (by omega) (.inl hEQ.symm))
  have hcap : capOf d' (vv (eAt p n')) = capOf d (vv (eAt p n')) := same_cap sV (by omega)
  have hptr : ptrOf d' (vv (eAt p n')) = ptrOf d (vv (eAt p n')) := same_ptr sV (by omega)
  have hrA : ∀ j, rAt d' (eAt p n') j = rAt d (eAt p n') j := fun j => by unfold rAt; rw [hptr]
  have hins : ins d' (eAt p n') L = ins d (eAt p n') L := by
    unfold ins
    congr 1
    refine List.map_congr_left fun j hj => ?_
    have hj' := List.mem_range.mp hj
    rw [hrA]
    exact Drop4.congrR (sR j hj') fun b hb => hlv _
  have hbuf : bufB d' (vv (eAt p n')) = bufB d (vv (eAt p n')) := bufB_congr hcap hptr fun _ => hlv _
  refine ⟨?_, sAll, sR, hg', sB, sAny⟩
  rw [Drop4.blks_succ, hfirst]
  unfold eblk
  rw [hlen, Drop4.ins_succ, hins, hrA, hbuf, hs]
  simp only [List.append_assoc]

end

end

end X86.Pilot.FvPH
