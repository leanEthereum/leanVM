module

public import X86.Pilot.LeafBalanceFree
public import X86.Pilot.LeafBalanceKit

/-!
# `prove_balance`: the levels' drop with no layer left (`.L…_94`, 1410)

When push's levels are used up (the roots' cut with no layer, or a layer's last round), every tree's levels' vector
is empty: the loop at 1410 frees each vector's block (`free`, when its capacity is not zero) and leaves the claims'
empty vector at frame 1408 for the boundary's cut. `DM t`: what the loop keeps at tree `t` (`ζ`'s vector at 16, 32
and 64, the levels' vectors of trees `t..3` empty, the trees' fields, the owned blocks, the rest of the run); `CD t`:
the loop's head. `DM.keep`: `DM` one tree further through a change that keeps what it reads.
-/

namespace X86.Pilot.LeafBalanceDrop

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts X86.Pilot.LeafBalanceCongr
open X86.Pilot.LeafBalanceLayer
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt)

@[expose] public section

/-- The levels' vectors' blocks of trees `t..3`. -/
def dropBlks (d : DataMem) (m : MachineData) (t : Nat) : List (BitVec 64 × Nat) :=
  ((List.range 3).drop t).map fun t' => blkR d (fa m (1728 + 24 * t')) 48

theorem drop_range {t : Nat} (ht : t < 3) : (List.range 3).drop t = t :: (List.range 3).drop (t + 1) := by
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl <;> rfl

theorem dropBlks_cons (d : DataMem) (m : MachineData) {t : Nat} (ht : t < 3) :
    dropBlks d m t = blkR d (fa m (1728 + 24 * t)) 48 :: dropBlks d m (t + 1) := by
  unfold dropBlks; rw [drop_range ht]; rfl

theorem dropBlks_three (d : DataMem) (m : MachineData) : dropBlks d m 3 = [] := rfl

theorem mem_dropBlks {d : DataMem} {m : MachineData} {t : Nat} {r : BitVec 64 × Nat} (h : r ∈ dropBlks d m t) :
    ∃ t', t ≤ t' ∧ t' < 3 ∧ r = blkR d (fa m (1728 + 24 * t')) 48 := by
  unfold dropBlks at h
  obtain ⟨t', ht', rfl⟩ := List.mem_map.mp h
  have hm := List.mem_drop_iff_getElem.mp ht'
  obtain ⟨i, hi, he⟩ := hm
  rw [List.getElem_range] at he
  rw [List.length_range] at hi
  exact ⟨t', by omega, by omega, rfl⟩

section
variable [XHostV] [AllocModel]

variable (C : LeafBalanceModel.Callees) (I : In) (k K : Nat)

/-- `ζ`'s vector: pointer at 16, length at 32, capacity at 64. -/
def ZtAt (d : DataMem) (m : MachineData) (zeta : List V) : Prop :=
  esAt d (word d (fa m 16)) zeta.length = zeta ∧ (word d (fa m 32)).toNat = zeta.length ∧
    zeta.length ≤ (word d (fa m 64)).toNat ∧ 16 * (word d (fa m 64)).toNat < 2 ^ 63

/-- `ζ`'s block. -/
def ztBlk (d : DataMem) (m : MachineData) : BitVec 64 × Nat := (word d (fa m 16), 16 * (word d (fa m 64)).toNat)

/-- **What the drop keeps at tree `t`**. -/
structure DM (m : MachineData) (al : List V) (be : V) (zeta : List V) (t : Nat) (d : DataMem) : Prop where
  zt : ZtAt d m zeta
  lvs : ∀ t', t ≤ t' → t' < 3 → VecAt d (fa m (1728 + 24 * t')) 48 ∧ lenAt d (fa m (1728 + 24 * t')) = 0
  tr : TreesAt d m I al be
  own : Own K m d (treeBlks d (fa m 2080) ++ ztBlk d m :: dropBlks d m t)
  cont : CT0 C I m (bdryM C I al be zeta) d

/-- **The drop's head** (1410) at tree `t`: R14 `t`. -/
structure CD (m : MachineData) (al : List V) (be : V) (zeta : List V) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1410)
  bd : Body K m st
  lt : t < 3
  r14 : reg st.data .r14 = BitVec.ofNat 64 t
  dm : DM C I K m al be zeta t st.data.dmem

variable {C I K}

omit [XHostV] in
/-- **`DM` at a later tree `t₁`** through a change keeping the frame's words it reads, the registry, the owned blocks
but trees `t..t₁`'s levels' blocks and the transcript's bytes. -/
theorem DM.keep {m : MachineData} {al : List V} {be : V} {zeta : List V} {t t₁ : Nat} {d d' : DataMem}
    (h : DM C I K m al be zeta t d) (ht : t ≤ t₁)
    (hfr : ∀ q, (InRange (fa m 16) 56 q ∨ InRange (fa m 1728) 72 q ∨ InRange (fa m 2080) 264 q) →
      d'.get? q = d.get? q)
    (hl : ∀ r ∈ treeBlks d (fa m 2080) ++ ztBlk d m :: dropBlks d m t₁, r.2 ≠ 0 → live d' r.1 = live d r.1)
    (hag : ∀ r ∈ treeBlks d (fa m 2080) ++ ztBlk d m :: dropBlks d m t₁, Ag d d' r.1 r.2)
    (hown : Own K m d' (treeBlks d (fa m 2080) ++ ztBlk d m :: dropBlks d m t₁))
    (hps : ∀ q, PsBytes d (psR m) q → d'.get? q = d.get? q) : DM C I K m al be zeta t₁ d' := by
  have hF : ∀ o w, (16 ≤ o ∧ o + w ≤ 72 ∨ 1728 ≤ o ∧ o + w ≤ 1800 ∨ 2080 ≤ o ∧ o + w ≤ 2344) →
      Ag d d' (fa m o) w := fun o w ho q hq => hfr q (by
    rcases ho with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine .inl (StackOpenPs.inR_shift (o := o - 16) (m := w) ?_ (by omega))
      rwa [fa_add, show 16 + (o - 16) = o by omega]
    · refine .inr (.inl (StackOpenPs.inR_shift (o := o - 1728) (m := w) ?_ (by omega)))
      rwa [fa_add, show 1728 + (o - 1728) = o by omega]
    · refine .inr (.inr (StackOpenPs.inR_shift (o := o - 2080) (m := w) ?_ (by omega)))
      rwa [fa_add, show 2080 + (o - 2080) = o by omega])
  have w16 : word d' (fa m 16) = word d (fa m 16) := by
    have := (hF 16 8 (.inl ⟨by omega, by omega⟩)).word (o := 0) (by decide); rwa [at_zero] at this
  have w32 : word d' (fa m 32) = word d (fa m 32) := by
    have := (hF 32 8 (.inl ⟨by omega, by omega⟩)).word (o := 0) (by decide); rwa [at_zero] at this
  have w64 : word d' (fa m 64) = word d (fa m 64) := by
    have := (hF 64 8 (.inl ⟨by omega, by omega⟩)).word (o := 0) (by decide); rwa [at_zero] at this
  have hzb : ztBlk d' m = ztBlk d m := by unfold ztBlk; rw [w16, w64]
  have hT := TreesAt.congr h.tr (hF 2080 264 (.inr (.inr ⟨Nat.le_refl _, by omega⟩)))
    (fun r hr => hag r (List.mem_append_left _ hr)) (fun r hr => hl r (List.mem_append_left _ hr))
  have hV : ∀ t', t₁ ≤ t' → t' < 3 → VecAt d' (fa m (1728 + 24 * t')) 48 ∧
      lenAt d' (fa m (1728 + 24 * t')) = 0 ∧
      blkR d' (fa m (1728 + 24 * t')) 48 = blkR d (fa m (1728 + 24 * t')) 48 := fun t' h1 h2 => by
    have hA := hF (1728 + 24 * t') 24 (.inr (.inl ⟨by omega, by omega⟩))
    have a0 : word d' (fa m (1728 + 24 * t')) = word d (fa m (1728 + 24 * t')) := by
      have := hA.word (o := 0) (by decide); rwa [at_zero] at this
    have a8 : ptrAt d' (fa m (1728 + 24 * t')) = ptrAt d (fa m (1728 + 24 * t')) := hA.word (o := 8) (by decide)
    have a16 : lenAt d' (fa m (1728 + 24 * t')) = lenAt d (fa m (1728 + 24 * t')) := by
      unfold lenAt; exact congrArg _ (hA.word (o := 16) (by decide))
    obtain ⟨hv, hz⟩ := h.lvs t' (by omega) h2
    have hmem : blkR d (fa m (1728 + 24 * t')) 48 ∈ treeBlks d (fa m 2080) ++ ztBlk d m :: dropBlks d m t₁ :=
      List.mem_append_right _ (List.mem_cons_of_mem _ (by
        unfold dropBlks
        exact List.mem_map.mpr ⟨t', List.mem_drop_iff_getElem.mpr ⟨t' - t₁, by
          rw [List.length_range]; omega, by rw [List.getElem_range]; omega⟩, rfl⟩))
    have hb := hag _ hmem
    simp only [blkR, blkAt_eq] at hb
    refine ⟨vecAt_move hv (by decide) a0 a8 (by rw [a16]; exact Nat.le_refl _) (liveV hl hmem (by decide)) hb
      fun hc => (hv.own hc).2.2.2.2.2, by rw [a16, hz],
      ?_⟩
    simp only [blkR, blkAt, capAt, a0, a8]
    rfl
  have hdb : dropBlks d' m t₁ = dropBlks d m t₁ := by
    unfold dropBlks
    refine List.map_congr_left fun t' ht' => ?_
    obtain ⟨i, hi, he⟩ := List.mem_drop_iff_getElem.mp ht'
    rw [List.getElem_range] at he
    rw [List.length_range] at hi
    exact (hV t' (by omega) (by omega)).2.2
  obtain ⟨z1, z2, z3, z4⟩ := h.zt
  have hzag : Ag d d' (word d (fa m 16)) (16 * (word d (fa m 64)).toNat) :=
    hag _ (List.mem_append_right _ (List.mem_cons_self ..))
  refine ⟨⟨by rw [w16, esAt_ag z3 hzag]; exact z1, by rw [w32]; exact z2, by rw [w64]; exact z3,
    by rw [w64]; exact z4⟩, fun t' h1 h2 => ⟨(hV t' h1 h2).1, (hV t' h1 h2).2.1⟩, hT.1, ?_, ?_⟩
  · rw [hT.2, hzb, hdb]; exact hown
  · unfold CT0
    rw [StackOpenPs.psOf_congr hps]
    exact h.cont

omit [XHostV] in
/-- **`DM` past a tree whose levels' vector has no block.** -/
theorem DM.skip {m : MachineData} {al : List V} {be : V} {zeta : List V} {t : Nat} {d : DataMem}
    (h : DM C I K m al be zeta t d) (ht : t < 3) (hcap : capAt d (fa m (1728 + 24 * t)) = 0) :
    DM C I K m al be zeta (t + 1) d := by
  refine DM.keep h (by omega) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) ?_ fun _ _ => rfl
  have ho := h.own
  rw [dropBlks_cons d m ht] at ho
  have hz : nz [blkR d (fa m (1728 + 24 * t)) 48] = [] := nz_zero (by simp only [blkR, blkAt, hcap]; rfl)
  have e : nz (treeBlks d (fa m 2080) ++ ztBlk d m :: blkR d (fa m (1728 + 24 * t)) 48 :: dropBlks d m (t + 1)) =
      nz (treeBlks d (fa m 2080) ++ ztBlk d m :: dropBlks d m (t + 1)) := by
    rw [nz_append, nz_append, nz_cons (ztBlk d m) (_ :: _), nz_cons (ztBlk d m) (dropBlks d m (t + 1)),
      nz_cons (blkR d _ 48), hz, List.nil_append]
  exact Own.perm ho (List.Perm.of_eq e)

end

end

end X86.Pilot.LeafBalanceDrop
