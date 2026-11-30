module

public import X86.Pilot.FvPHD1

/-!
# `leanvm_fv_prove`'s guest: the groups' `RHint`s decode (`HDec`)

`HDec`: every `RHint` of the groups at `p` decodes to the model's. `hdec_nil`. `hdec_same`: through a change keeping the
groups' vectors' pointers and every `Drop_4` block. `hdec_new`, `hdec_last`: a hint pushed to a new group or to the
last group.
-/

namespace X86.Pilot.FvPH

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.DropCoord (bufB szOf capOf ptrOf lenOf mem_buf SameB same_off)
open X86.Pilot.Drop4 (eAt vv rAt blks eblk ins rblk)
open X86.Pilot.NodeAggModel X86.Pilot.FvPModel X86.Pilot.FvPCuts

@[expose] public section

section
variable [AllocModel]

/-- **Every `RHint` of the groups at `p` decodes** to the model's. -/
def HDec (d : DataMem) (p : BitVec 64) (hs : List (Nat × List HintV)) : Prop :=
  ∀ g (hg : g < hs.length) j (hj : j < hs[g].2.length), RDec d (rAt d (eAt p g) j) hs[g].2[j]

theorem hdec_nil (d : DataMem) (p : BitVec 64) : HDec d p [] := fun _ hg => absurd hg (Nat.not_lt_zero _)

/-- **The `RHint`s kept**: the groups' vectors' pointers kept (the groups now at `p'`), every `Drop_4` block's bytes
and registry entry kept. -/
theorem hdec_same {d d' : DataMem} {p p' : BitVec 64} {hs : List (Nat × List HintV)} (h : HDec d p hs)
    (hg : Drop4.Good d p hs.length) (hlen : ∀ g (hg : g < hs.length), lenOf d (vv (eAt p g)) = hs[g].2.length)
    (hp : ∀ g < hs.length, ptrOf d' (vv (eAt p' g)) = ptrOf d (vv (eAt p g)))
    (hb : ∀ b ∈ blks d p hs.length, SameB d d' b.1 b.2 ∧ live d' b.1 = live d b.1) : HDec d' p' hs := by
  intro g hgl j hj
  have hr : rAt d' (eAt p' g) j = rAt d (eAt p g) j := by unfold rAt; rw [hp g hgl]
  rw [hr]
  have hjl : j < lenOf d (vv (eAt p g)) := by rw [hlen g hgl]; exact hj
  have hG := hg g hgl
  have hc : capOf d (vv (eAt p g)) ≠ 0 := fun h0 => by rw [hG.1 h0] at hjl; omega
  have hle := hG.2.1 hc
  have hbuf := hb _ (Drop4.mem_blks hgl (List.mem_append_right _ (mem_buf hc)))
  refine rdec_shift (h g hgl j hj) (fun i hi => ?_)
    fun b hb' => hb b (Drop4.mem_blks hgl (List.mem_append_left _ (Drop4.mem_ins hjl hb')))
  unfold rAt
  rw [← add_ofNat_add]
  exact hbuf.1 _ (by omega)

/-- **A hint in a new group**: the earlier groups' `RHint`s and the new one decode. -/
theorem hdec_new {d : DataMem} {p : BitVec 64} {hs : List (Nat × List HintV)} {pc : Nat} {h : HintV}
    (hd : ∀ g (hg : g < hs.length) j (hj : j < hs[g].2.length), RDec d (rAt d (eAt p g) j) hs[g].2[j])
    (hn : RDec d (rAt d (eAt p hs.length) 0) h) : HDec d p (hs ++ [(pc, [h])]) := by
  intro g hg j hj
  simp only [List.length_append, List.length_singleton] at hg
  rcases Nat.lt_or_ge g hs.length with hg' | hg'
  · simp only [List.getElem_append_left hg'] at hj ⊢
    exact hd g hg' j hj
  · have e : g = hs.length := by omega
    subst e
    simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero,
      List.length_singleton] at hj ⊢
    have e : j = 0 := by omega
    subst e
    exact hn

/-- **A hint in the last group** (`n' + 1` groups): the other `RHint`s and the new one decode. -/
theorem hdec_last {d : DataMem} {p : BitVec 64} {hs : List (Nat × List HintV)} {n' : Nat} (hn : hs.length = n' + 1)
    {pc : Nat} {h : HintV}
    (hd : ∀ g (hg : g < hs.length) j (hj : j < hs[g].2.length), RDec d (rAt d (eAt p g) j) hs[g].2[j])
    (hl : RDec d (rAt d (eAt p n') (hs.getLast (List.ne_nil_of_length_eq_add_one hn)).2.length) h) :
    HDec d p (hs.dropLast ++ [(pc, (hs.getLast (List.ne_nil_of_length_eq_add_one hn)).2 ++ [h])]) := by
  have hne := List.ne_nil_of_length_eq_add_one hn
  have hlast : hs[n']'(by omega) = hs.getLast hne := by rw [List.getLast_eq_getElem]; simp [hn]
  intro g hg j hj
  simp only [List.length_append, List.length_dropLast, List.length_singleton, hn] at hg
  rcases Nat.lt_or_ge g n' with hg' | hg'
  · have hgd : g < hs.dropLast.length := by simp [hn]; omega
    simp only [List.getElem_append_left hgd, List.getElem_dropLast] at hj ⊢
    exact hd g (by omega) j hj
  · have e : g = n' := by omega
    subst e
    have hgd : hs.dropLast.length = g := by simp [hn]
    simp only [List.getElem_append_right (Nat.le_of_eq hgd), hgd, Nat.sub_self, List.getElem_cons_zero,
      List.length_append, List.length_singleton] at hj ⊢
    rcases Nat.lt_or_ge j (hs.getLast hne).2.length with hj' | hj'
    · simp only [List.getElem_append_left hj']
      have := hd g (by omega) j (by rw [hlast]; exact hj')
      simp only [hlast] at this
      exact this
    · have e : j = (hs.getLast hne).2.length := by omega
      subst e
      simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
      exact hl

end

end

end X86.Pilot.FvPH
