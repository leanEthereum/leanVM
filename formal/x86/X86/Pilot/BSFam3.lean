module

public import X86.Pilot.BSFam2

/-!
# `deferred::bytecode_sums`' dispatch: the tasks' contract, `APre`

`out15`: the task's postcondition (with the registry's effect, `TaskPost`) is its return in the family. `tasksB`:
`TasksA` from `New_call_15`'s contract. `apreB`: `APre` at the call.
-/

namespace X86.Pilot.BS

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.DispatchKit X86.Pilot.DispatchAlloc
open X86.End (stackWin)

@[expose] public section

section
variable [XHostV] [AllocModel] {D : Nat} {m d m1 : MachineData} {w bb : BitVec 64} {s e : Nat}

/-- **The task's return in the family.** -/
theorem out15 (hpre : Pre D m) (hA : AtC D m w bb d) (hti : TaskInA (famB m w bb) d s e m1) (hs : s < e)
    (he : e ≤ nB m) {m1' : MachineData} (hq : TaskPost m1 m1') : TaskOutA (famB m w bb) d s e m1 m1' := by
  have hS := same15 hpre hA hti hs he
  have hO : NC15Model.outE m1 (NC15Model.sOf m1) = bb + BitVec.ofNat 64 (24 * s) := by
    unfold NC15Model.outE; rw [hS.qout, hS.qs]
  obtain ⟨hpost, hr⟩ := hq
  refine ⟨hpost, hpost.2.1.mono fun p hx => ?_, hr, hpost.2.2.2⟩
  unfold NC15Model.XT at hx
  rw [hO, hS.qe, hS.qs] at hx
  rcases hx with h | h | h | h
  · exact .inl ⟨he, h⟩
  · exact .inr (.inr (.inl h))
  · refine .inr (.inl ?_)
    unfold InRange NC15Model.T at h
    show (p - (rspOf m1 - BitVec.ofNat 64 (stack + 304))).toNat < stack + 304 + 8
    exact Nat.lt_of_lt_of_le h (by omega)
  · exact .inr (.inr (.inr h))

omit [XHostV] in
theorem nOf_eq (hA : AtC D m w bb d) : DispatchKit.nOf d = nB m := by
  unfold DispatchKit.nOf
  rw [hA.rdi, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by have := nB_le m; omega)

/-- **`TasksA` from `New_call_15`'s contract** at the closure's code pointer. -/
theorem tasksB (hpre : Pre D m) (hA : AtC D m w bb d) {c : Int64} (h15 : Spec c NC15Model.Pre TaskPost)
    (hc : callOf d = c) : TasksA (famB m w bb) d := by
  subst hc
  have hn := nOf_eq hA
  exact tasksA_of h15 (fun _ _ _ hs he hti => pre15 hpre hA hti hs (hn ▸ he))
    fun _ _ _ _ hs he hti hq => out15 hpre hA hti hs (hn ▸ he) hq

/-- The window of `dispatch` and its tasks, as a number. -/
theorem win_nat (hpre : Pre D m) (hA : AtC D m w bb d) :
    (stackWin (D + (stack + 304)) d).toNat = (rspOf m).toNat - 224 - (D + (stack + 304)) := by
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  have e8 := fa0 hpre (o := 8) (by decide)
  have hk0 : D + stack + 1248 = Kw D + 224 := by unfold Kw; omega
  unfold stackWin
  rw [hA.rsp, toNat_below (by rw [e8]; omega_only [h0, hk0]), e8]
  omega_only [h0, hk0]

/-- **`APre` at the call.** -/
theorem apreB (hpre : Pre D m) (hA : AtC D m w bb d) {c : Int64} (h15 : Spec c NC15Model.Pre TaskPost)
    (hc : callOf d = c) : APre D (famB m w bb) d := by
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  have hk := hA.cf.kept
  have hk0 : D + stack + 1248 = Kw D + 224 := by unfold Kw; omega
  have hn := nOf_eq hA
  have hz := hpre.nz hA.nz
  have hnb := nB_le m
  have hnb0 : 0 < nB m := by have := hz.ps0; unfold nB nW; omega
  have e8 := fa0 hpre (o := 8) (by decide)
  have hsw := win_nat hpre hA
  have wn := hpre.wNw
  unfold NoWrap at wn
  obtain ⟨wM, wN⟩ := part_ok hpre.wMap hpre.wNw hk (b := stackWin (D + (stack + 304)) d)
    (n := D + (stack + 304) + 8) (by rw [hsw, hW]; omega_only [h0, hk0]) (by rw [hsw, hW]; omega_only [h0, hk0])
  have gw := hpre.wG
  unfold Apart at gw
  have anw := hA.bk.fresh.1
  unfold NoWrap at anw
  have win : ∀ p, InRange (stackWin (D + (stack + 304)) d) (D + (stack + 304) + 8) p →
      InRange (W D m) (Kw D + 232) p := fun p hp => by
    rw [inRange_iff wN, hsw] at hp
    rw [inRange_iff hpre.wNw, hW]
    omega_only [hp, h0, hk0]
  have notW : ∀ {x : BitVec 64} {n : Nat}, NoWrap x n → Apart x n (W D m) (Kw D + 232) → ∀ p, InRange x n p →
      ¬InRange (stackWin (D + (stack + 304)) d) (D + (stack + 304) + 8) p := fun {x n} hx ha p h1' h2' =>
    not_both ha hx hpre.wNw h1' (win p h2')
  have oN : ∀ s e p, s < e → e ≤ nB m → InRange (bb + BitVec.ofNat 64 (24 * s)) (24 * (e - s)) p →
      bb.toNat + 24 * s ≤ p.toNat ∧ p.toNat < bb.toNat + 24 * e := fun s e p hs he h => by
    have e1 : (bb + BitVec.ofNat 64 (24 * s)).toNat = bb.toNat + 24 * s := toNat_add_ofNat _ _ (by omega)
    rw [inRange_iff (by rw [e1]; omega), e1] at h
    omega
  have oA : ∀ s e p, s < e → e ≤ nB m → InRange (bb + BitVec.ofNat 64 (24 * s)) (24 * (e - s)) p →
      InRange bb (24 * nB m) p := fun s e p hs he h => by
    have := oN s e p hs he h
    rw [inRange_iff (by omega)]
    omega
  have hS : (famB m w bb).S = stack + 304 := rfl
  have rw' := rows_ok hpre
  have rW : Apart (rowsP m) (rN m) (W D m) (Kw D + 232) := by
    have t := hpre.tW
    obtain ⟨e1, e2⟩ := rows_nat hpre
    unfold Apart at t ⊢
    rw [e1]
    omega_only [t, e2]
  obtain ⟨fm, fn, fg⟩ := frame_ok hpre hk (o := 16) (n := 168) (by decide) (by decide)
  refine ⟨⟨by rw [hS, hA.rsp, e8]; omega_only [h0, hk0], by rw [hA.rsp, e8]; omega_only [h0, h1],
      by rw [hS]; exact wM⟩,
    by rw [hA.rsp, e8]; have := hpre.al; omega_only [this, h0], hA.cf.df.trans hpre.df,
    fun p hp h => ?_, fun s e p hs he ho => ?_, fun s1 e1 s2 e2 p h1' hle h2' he hp hq => ?_,
    by rw [hS]; unfold Apart; rw [hsw]; omega_only [gw, h0, hW, hk0], fun p hg h => ?_, tasksB hpre hA h15 hc⟩
  · rw [hS] at hp
    rcases h with h | ⟨he, h⟩
    · rcases h with h | h | h
      · rw [inRange_iff fn, fa0 hpre (by decide)] at h
        rw [inRange_iff wN, hsw] at hp
        omega_only [h, hp, h0, hk0]
      · exact notW hA.wts.bk.fresh.1 (hA.wts.bk.apW hpre (by have := hz.ps0; unfold nW; omega)) p h hp
      · exact notW rw'.2.1 rW p h hp
    · rw [hn] at he h
      exact notW anw (hA.bk.apW hpre (by omega)) p (oA 0 _ p hnb0 (Nat.le_refl _) h) hp
  · rw [hn] at he ⊢
    obtain ⟨-, ho⟩ := ho
    refine ⟨⟨Nat.le_refl _, ?_⟩, fun hr => ro_out hpre hA hr (oA s e p hs he ho)⟩
    have := oN s e p hs he ho
    have e1 : (bb + BitVec.ofNat 64 (24 * 0)).toNat = bb.toNat + 24 * 0 := toNat_add_ofNat _ _ (by omega)
    rw [inRange_iff (by rw [e1]; omega), e1]
    omega
  · rw [hn] at he
    have := oN s1 e1 p h1' (by omega) hp.2
    have := oN s2 e2 p h2' he hq.2
    omega
  · have aG := hA.bk.fresh.2.2.2
    rcases h with h | ⟨he, h⟩
    · rcases h with h | h | h
      · exact not_both fg fn base_nw h hg
      · exact not_both hA.wts.bk.fresh.2.2.2 hA.wts.bk.fresh.1 base_nw h hg
      · exact not_both rw'.2.2 rw'.2.1 base_nw h hg
    · rw [hn] at he h
      exact not_both aG anw base_nw (oA 0 _ p hnb0 (Nat.le_refl _) h) hg

end

end

end X86.Pilot.BS
