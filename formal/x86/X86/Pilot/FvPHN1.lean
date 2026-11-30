module

public import X86.Pilot.FvPHC13

/-!
# `leanvm_fv_prove`'s guest: a new group's element stored, the blocks

`blks_new`: after the element `n` (pc, a vector of capacity and length 1 over the block `R`) is stored in the owned
groups' block `E`, `Drop_4`'s blocks are the earlier groups', the `RHint`'s owned vector, `R`.
-/

namespace X86.Pilot.FvPH

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.DropCoord (bufB szOf capOf ptrOf lenOf SameB same_off mem_buf)
open X86.Pilot.Drop4 (eAt vv rAt blks eblk ins rblk)
open X86.Pilot.NodeAggModel X86.Pilot.FvPModel X86.Pilot.FvPCuts

@[expose] public section

section
variable [AllocModel] {m : MachineData}

/-- **`Drop_4`'s blocks after a new group** (`n` groups at `p` in the owned block `E`, the new element at `n`). -/
theorem blks_new {d d' : DataMem} {p R : BitVec 64} {n : Nat} {E : BitVec 64 × Nat}
    (hg : Drop4.Good d p n) (hB : ∀ b ∈ blks d p n, OwnF m d b) (hE : OwnF m d E) (hEp : E.1 = p)
    (hE32 : 32 * (n + 1) ≤ E.2) (hED : ∀ b ∈ blks d p n, FvPPg.DistR b E) (hR : OwnF m d (R, 40))
    (hRE : FvPPg.DistR (R, 40) E)
    (hW : ∀ q, m.dmem.get? q = none → ¬InRange (eAt p n) 32 q → d'.get? q = d.get? q)
    (hc1 : word d' (eAt p n + BitVec.ofNat 64 8) = 1#64) (hp : word d' (eAt p n + BitVec.ofNat 64 16) = R)
    (hl1 : word d' (eAt p n + BitVec.ofNat 64 24) = 1#64) (hlv : ∀ q, live d' q = live d q) :
    blks d' p (n + 1) = blks d p n ++ (rblk d R ++ [(R, 40)]) ∧ SameB d d' p (32 * n) ∧ Drop4.Good d' p n ∧
      SameB d d' R 40 ∧ (∀ b ∈ blks d p n, SameB d d' b.1 b.2) ∧
      ∀ b : BitVec 64 × Nat, OwnF m d b → FvPPg.DistR b E → SameB d d' b.1 b.2 := by
  have nE := hE.2.2.2.1
  have hel : eAt p n = E.1 + BitVec.ofNat 64 (32 * n) := by unfold eAt; rw [hEp]
  have sm : ∀ b : BitVec 64 × Nat, OwnF m d b → ∀ k, k ≤ b.2 →
      (∀ i < k, ¬InRange (E.1 + BitVec.ofNat 64 (32 * n)) 32 (b.1 + BitVec.ofNat 64 0 + BitVec.ofNat 64 i)) →
      SameB d d' b.1 k := fun b hb k hk hn i hi => by
    refine hW _ (hb.2.2.2.2.2.2 i (by omega)) ?_
    rw [hel]
    have := hn i hi
    rwa [BitVec.add_zero] at this
  have sEl : SameB d d' p (32 * n) := by
    rw [← hEp]
    exact sm E hE (32 * n) (by omega) (off_out nE nE (by omega) (by omega) (.inr ⟨rfl, .inl (by omega)⟩))
  have sB : ∀ b ∈ blks d p n, SameB d d' b.1 b.2 := fun b hb =>
    sm b (hB b hb) b.2 (Nat.le_refl _) (off_out (hB b hb).2.2.2.1 nE (by omega) (by omega) (.inl (hED b hb).2))
  have sR : SameB d d' R 40 :=
    sm (R, 40) hR 40 (Nat.le_refl _) (off_out hR.2.2.2.1 nE (by omega) (by omega) (.inl hRE.2))
  obtain ⟨hg', hfirst⟩ := Drop4.congr hg sEl fun b hb => ⟨sB b hb, hlv _⟩
  have hvv : ∀ o, vv (eAt p n) + BitVec.ofNat 64 o = eAt p n + BitVec.ofNat 64 (8 + o) := fun o => by
    unfold vv; rw [← add_ofNat_add]
  have hcap : capOf d' (vv (eAt p n)) = 1#64 := by
    unfold capOf
    have := hvv 0
    rw [BitVec.add_zero] at this
    rw [this]
    exact hc1
  have hptr : ptrOf d' (vv (eAt p n)) = R := by unfold ptrOf; rw [hvv]; exact hp
  have hlen : lenOf d' (vv (eAt p n)) = 1 := by unfold lenOf; rw [hvv, hl1]; rfl
  have hrb : rblk d' R = rblk d R := Drop4.congrR sR fun b _ => hlv _
  have hsz : szOf d' R = 40 := by unfold szOf; rw [hlv, hR.2.1]; rfl
  refine ⟨?_, sEl, hg', sR, sB, fun b hb he =>
    sm b hb b.2 (Nat.le_refl _) (off_out hb.2.2.2.1 nE (by omega) (by omega) (.inl he.2))⟩
  rw [Drop4.blks_succ, hfirst]
  unfold eblk
  rw [hlen, show ins d' (eAt p n) 1 = rblk d' R by
    unfold ins rAt
    simp only [List.range_one, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil, Nat.mul_zero, hptr]
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero], hrb]
  unfold bufB
  rw [hcap, hptr, hsz]
  rfl

end

end

end X86.Pilot.FvPH
