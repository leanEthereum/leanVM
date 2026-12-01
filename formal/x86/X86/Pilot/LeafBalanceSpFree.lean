module

public import X86.Pilot.LeafBalanceSpAlloc

/-!
# `prove_balance`: a spare buffer's old block dropped (934 to 938)

`zeroM`: no old block (capacity zero), nothing freed. `freeM`: `free` of the old block, the walk to the call writing
the return slot alone. Both give `M938`.
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer X86.Pilot.LeafBalanceFree
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE)

@[expose] public section

/-- The spare buffers' blocks, tree `t`'s first. -/
theorem spBlks_perm [AllocModel] (d : DataMem) (m : MachineData) {t : Nat} (ht : t < 3) :
    (spBlks d m).Perm (blkR d (fa m (544 + 24 * t)) 16 :: spOth d m t) := by
  have hr : List.range 3 = [0, 1, 2] := rfl
  unfold spBlks spOth
  rw [hr]
  rcases t3_cases ht with rfl | rfl | rfl
  · exact List.Perm.refl _
  · exact List.Perm.swap _ _ _
  · exact List.perm_middle (l₁ := [blkR d (fa m (544 + 24 * 0)) 16, blkR d (fa m (544 + 24 * 1)) 16])
      (l₂ := [])

/-- The owned blocks of `M934`, tree `t`'s old one between the others. -/
theorem own934_perm [AllocModel] (d : DataMem) (m : MachineData) {t : Nat} (ht : t < 3) (p : BitVec 64) (n : Nat)
    (R E : List (BitVec 64 × Nat)) :
    ((p, n) :: (R ++ spBlks d m ++ E)).Perm
      (((p, n) :: R) ++ blkR d (fa m (544 + 24 * t)) 16 :: (spOth d m t ++ E)) := by
  have h := ((spBlks_perm d m ht).append_left R).append_right E
  simp only [List.cons_append, List.append_assoc] at h ⊢
  exact h.cons _

section
variable [XHostV] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {k K : Nat} {m : MachineData}

/-- **No old block**: `M938` at once. -/
theorem zeroM {al : List V} {be : V} {point : List V} {ls : List (List (List V × Ones))} {lam : V} {j : Nat}
    {r : Option V} {L : LSt} {chi : List V} {t : Nat} {p : BitVec 64} {st : MachineState}
    (h : M934 C I k K m al be point ls lam j r L chi t p st) (hcap : capAt st.data.dmem (fa m (544 + 24 * t)) = 0) :
    M938 C I K m al be point ls lam j r L chi t p st := by
  have hown := Own.perm h.own (List.Perm.filter _ (own934_perm st.data.dmem m h.lt p (16 * spLen L t)
    (rcBlks st.data.dmem m) (eqBlks st.data.dmem m (eqOf point j))))
  have h0 : (blkR st.data.dmem (fa m (544 + 24 * t)) 16).2 = 0 := by simp only [blkR, blkAt, hcap, ↓reduceIte]
  have hown' : Own K m st.data.dmem (((p, 16 * spLen L t) :: rcBlks st.data.dmem m) ++
      (spOth st.data.dmem m t ++ eqBlks st.data.dmem m (eqOf point j))) :=
    Own.perm hown (by
      simp only [nz, List.filter_append, List.filter_cons, h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact List.Perm.refl _)
  refine ⟨h.rc, h.lt, h.r13, h.r12, h.r14, h.rbx, h.r15, h.ws, h.eq, fun t' ht' _ => h.sp t' ht', ?_, h.p0, h.pos,
    h.big, h.pG⟩
  simpa only [List.cons_append, List.append_assoc] using hown'

end

end

end X86.Pilot.LeafBalanceRound
