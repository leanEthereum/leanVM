module

public import X86.Pilot.EqSumsFam2

/-!
# `multilinear::eq_sums`' dispatch: the tasks' contract, `APre`

`out39`: the task's postcondition (with the registry's effect, `RegKept`) is its return in the family. `tasksE`:
`TasksA` from `New_call_39`'s contract with `RegKept`. `apreE`: `APre` at the call.
-/

namespace X86.Pilot.EqSums

open X86 X86.Sym X86.Model X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.DispatchKit X86.Pilot.DispatchAlloc
open X86.End (stackWin)

@[expose] public section

section
variable [XHostV] [AllocModel] {D : Nat} {m0 d m1 : MachineData} {lo hi a : BitVec 64} {s e : Nat}

/-- `New_call_39`'s postcondition with the registry's effect. -/
def PostR39 (m1 m1' : MachineData) : Prop := NC39Model.Post m1 m1' ∧ RegKept m1 m1'

/-- **The task's return in the family.** -/
theorem out39 (hpre : Pre D m0) (hA : AtD D m0 lo hi a d) (hti : TaskInA (famE m0 lo hi a) d s e m1) (hs : s < e)
    (he : e ≤ bk m0) {m1' : MachineData} (hq : PostR39 m1 m1') : TaskOutA (famE m0 lo hi a) d s e m1 m1' := by
  have hS := same39 hpre hA hti hs he
  have hO : NC39Model.outE m1 (NC39Model.sOf m1) = sa a s := by unfold NC39Model.outE sa; rw [hS.qoutP, hS.qsOf]; rfl
  obtain ⟨⟨hd, hf, hsv⟩, hr⟩ := hq
  refine ⟨⟨hd, hf, hsv⟩, hf.mono fun p hx => ?_, hr, hsv⟩
  unfold NC39Model.XT at hx
  rw [hO, hS.qeOf, hS.qsOf] at hx
  rcases hx with h | h | h | h
  · exact .inl ⟨he, h⟩
  · exact .inr (.inr (.inl h))
  · refine .inr (.inl ?_)
    unfold InRange NC39Model.T at h
    show (p - (rspOf m1 - BitVec.ofNat 64 (stack + 400))).toNat < stack + 400 + 8
    exact Nat.lt_of_lt_of_le h (by omega)
  · exact .inr (.inr (.inr h))

/-- **`TasksA` from `New_call_39`'s contract** at the closure's code pointer. -/
theorem tasksE (hpre : Pre D m0) (hA : AtD D m0 lo hi a d) {c : Int64}
    (h39 : Spec c NC39Model.Pre PostR39) (hc : callOf d = c) : TasksA (famE m0 lo hi a) d := by
  subst hc
  have hn : DispatchKit.nOf d = bk m0 := by
    unfold DispatchKit.nOf
    rw [hA.rdi, n64, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by have := bk_le m0; omega)
  exact tasksA_of h39 (fun _ _ _ hs he hti => pre39 hpre hA hti hs (hn ▸ he))
    fun _ _ _ _ hs he hti hq => out39 hpre hA hti hs (hn ▸ he) hq

/-- **`APre` at the call.** -/
theorem apreE (hpre : Pre D m0) (hA : AtD D m0 lo hi a d) {c : Int64} (h39 : Spec c NC39Model.Pre PostR39)
    (hc : callOf d = c) : APre D (famE m0 lo hi a) d := by
  have hs := hpre.stk
  have hk := hA.fm.cf.kept
  obtain ⟨hsp0, hW, hB, hr8⟩ := geo hs
  have hn : DispatchKit.nOf d = bk m0 := by
    unfold DispatchKit.nOf
    rw [hA.rdi, n64, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by have := bk_le m0; omega)
  have hB8 : (B m0 + n64 8).toNat = (B m0).toNat + 8 := toNat_add_ofNat _ _ (by omega)
  have hsw : (stackWin (D + (stack + 400)) d).toNat = (B m0).toNat + 8 - (D + (stack + 400)) := by
    unfold stackWin
    rw [hA.rsp, toNat_below (by rw [hB8]; omega_only [hsp0, hB, fr_eq D]), hB8]
  obtain ⟨wM, wN⟩ := win_part hs hk (b := stackWin (D + (stack + 400)) d) (n := D + (stack + 400) + 8)
    (by rw [hsw]; omega_only [hsp0, hW, hB, fr_eq D]) (by rw [hsw]; omega_only [hsp0, hB, fr_eq D])
  have gw := hs.wG
  unfold Apart at gw
  have anw := hA.ab.blk.fresh.1
  unfold NoWrap at anw
  have hbk := bk_le m0
  /- The outputs as numbers. -/
  have oN : ∀ s e p, s < e → e ≤ bk m0 → InRange (sa a s) (24 * (e - s)) p →
      a.toNat + 24 * s ≤ p.toNat ∧ p.toNat < a.toNat + 24 * e := fun s e p hs he h => by
    have e1 : (sa a s).toNat = a.toNat + 24 * s := toNat_add_ofNat _ _ (by omega)
    rw [inRange_iff (by rw [e1]; omega), e1] at h
    omega
  have oA : ∀ s e p, s < e → e ≤ bk m0 → InRange (sa a s) (24 * (e - s)) p → InRange a (24 * bk m0) p :=
    fun s e p hs he h => by
      have := oN s e p hs he h
      rw [inRange_iff (by omega)]
      omega
  /- The window is apart from every input and from the slots' block. -/
  have wA : ∀ {x : BitVec 64} {n : Nat}, Apart x n (W (fr D) m0) (stack + fr D + 8) →
      Apart x n (stackWin (D + (stack + 400)) d) (D + (stack + 400) + 8) := fun {x n} h => by
    unfold Apart at h ⊢
    rw [hsw]
    omega_only [h, hsp0, hW, hB, fr_eq D]
  have fA : ∀ {p : BitVec 64} {k : Nat},
      Bk m0 d.dmem p k → 0 < k → Apart p k (stackWin (D + (stack + 400)) d) (D + (stack + 400) + 8) :=
    fun {p k} hb hk0 => wA (AllocZeroed.fresh_apart hb.fresh hk0 hs.wMap (by omega) hs.wNw)
  have hpos : ∀ j, 0 < 16 * 2 ^ j := fun j => by have := Nat.two_pow_pos j; omega
  have notW : ∀ {x : BitVec 64} {n : Nat}, NoWrap x n →
      Apart x n (stackWin (D + (stack + 400)) d) (D + (stack + 400) + 8) → ∀ p, InRange x n p →
      ¬InRange (stackWin (D + (stack + 400)) d) (D + (stack + 400) + 8) p := fun {x n} hx ha p h1 h2 =>
    not_both ha hx wN h1 h2
  have hS : (famE m0 lo hi a).S = stack + 400 := rfl
  have efr := fr_eq D
  refine ⟨⟨by rw [hS, hA.rsp, hB8]; omega_only [hsp0, hB, fr_eq D], by
      rw [hA.rsp, hB8]; omega_only [hr8, hB], by rw [hS]; exact wM⟩,
    by rw [hA.rsp, hB8]; have := hpre.al; omega_only [this, hB],
    hA.fm.cf.df.trans hs.df, fun p hp h => ?_, fun s e p hs he ho => ?_, fun s1 e1 s2 e2 p h1 hle h2 he hp hq => ?_,
    by rw [hS]; unfold Apart; rw [hsw]; omega_only [gw, hsp0, hW, hB, fr_eq D], fun p hg h => ?_,
    tasksE hpre hA h39 hc⟩
  · rw [hS] at hp
    rcases h with h | ⟨he, h⟩
    · rcases h with h | h | ⟨t, ht, h⟩ | h | h | h
      · obtain ⟨-, -, fn, -⟩ := atd_frame_ro hpre hA (o := 56) (n := 224) (by decide) (by decide) (by decide)
        have hF := atd_frame hpre hA
        have hBn := hF.2
        unfold NoWrap at hBn
        rw [inRange_iff fn, n64, frame_nat hF.2 (by decide)] at h
        rw [inRange_iff wN, hsw] at hp
        omega
      · exact notW hpre.hN (wA hpre.hW) p h hp
      · exact notW (hpre.cNw t ht) (wA (hpre.cW t ht)) p h hp
      · exact notW hA.tabs.lB.fresh.1 (fA hA.tabs.lB (hpos _)) p h hp
      · exact notW hA.tabs.hB.fresh.1 (fA hA.tabs.hB (hpos _)) p h hp
      · exact notW hpre.tm.nw (wA hpre.tm.win) p h hp
    · rw [hn] at he h
      rcases Nat.eq_zero_or_pos (bk m0) with h0 | h0
      · have := bk_pos m0; omega
      · exact notW anw (fA hA.ab.blk (by omega)) p (oA 0 _ p h0 (Nat.le_refl _) h) hp
  · rw [hn] at he ⊢
    obtain ⟨he', ho⟩ := ho
    refine ⟨⟨Nat.le_refl _, ?_⟩, fun hr => atd_ro_out hpre hA hr (oA s e p hs he ho)⟩
    have := oN s e p hs he ho
    have e1 : (sa a 0).toNat = a.toNat + 24 * 0 := toNat_add_ofNat _ _ (by omega)
    rw [inRange_iff (by rw [e1]; omega), e1]
    omega
  · rw [hn] at he
    have := oN s1 e1 p h1 (by omega) hp.2
    have := oN s2 e2 p h2 he hq.2
    omega
  · have aG := hA.ab.blk.fresh.2.2.2
    rcases h with h | ⟨he, h⟩
    · rcases h with h | h | ⟨t, ht, h⟩ | h | h | h
      · obtain ⟨-, -, fn, fg⟩ := atd_frame_ro hpre hA (o := 56) (n := 224) (by decide) (by decide) (by decide)
        exact not_both fg fn base_nw h hg
      · exact not_both hpre.hG hpre.hN base_nw h hg
      · exact not_both (hpre.cG t ht) (hpre.cNw t ht) base_nw h hg
      · exact not_both hA.tabs.lB.fresh.2.2.2 hA.tabs.lB.fresh.1 base_nw h hg
      · exact not_both hA.tabs.hB.fresh.2.2.2 hA.tabs.hB.fresh.1 base_nw h hg
      · exact not_both hpre.tm.g hpre.tm.nw base_nw h hg
    · rw [hn] at he h
      rcases Nat.eq_zero_or_pos (bk m0) with h0 | h0
      · have := bk_pos m0; omega
      · exact not_both aG hA.ab.blk.fresh.1 base_nw (oA 0 _ p h0 (Nat.le_refl _) h) hg

end

end

end X86.Pilot.EqSums
