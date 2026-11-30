module

public import X86.Pilot.ExecScalarsRestSteps
public meta import X86.Code.F.Execute_execute_scalars
public meta import X86.Sym

/-!
# `cpu::execute::execute_scalars`: the `GPow`'s drop

`dstep`: from 1259 the walk to `drop_glue::<GPow>(Fr + 640)`, its precondition from the base (the `GPow` and its
blocks as at the first `free`, `GDropLaw` naming the blocks the glue frees), then 1263 with those blocks freed.
-/

namespace X86.Pilot.ExecScalarsRest

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ExecPages
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsLoop
open X86.Pilot.ExecScalarsKeep X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsMemAt X86.Pilot.DropKit
open X86.Pilot.ExecScalarsFinCopy X86.Pilot.ExecScalarsLiveKit
open X86.Code.F.Execute_execute_scalars

@[expose] public section

variable [AllocModel] [XHost]

section
variable {S : Sem} {GR : GRep S} {k : Nat} {m : MachineData}

/-- **The drop** of the `GPow` at frame 640: from 1259 to 1263, its blocks (among the representation's) freed. -/
theorem dstep (hp : Placed code k)
    (hdrop : Spec (Labels.label X86.Code.F.Ptr_drop_glue_15.sym) DropGPow.Pre DropGPow.Post) (hlaw : GDropLaw GR)
    {sF : StW S.G} {d0 : MachineData} (hB : RB GR m sF d0) {L : List (BitVec 64 × Nat)}
    (hLf : ∀ b ∈ L, b ∈ fgL GR d0.dmem (Fr m) (reg d0 .rdi) (ctx m).nops ∧ b.2 ≠ 0)
    (hLG : ∀ b ∈ L, ∀ g ∈ GR.blk d0.dmem (at' (Fr m) 640), RR b g) {st : MachineState}
    (hP : RPt k 1259 m d0 L st) :
    Eventually stepX (fun st' => ∃ L', RPt k 1263 m d0 (L ++ L') st' ∧
      ∀ b ∈ L', b ∈ GR.blk d0.dmem (at' (Fr m) 640) ∧ b.2 ≠ 0) st := by
  have hs := hB.hs
  have hL : ∀ b ∈ L, OwnR m d0.dmem b := fun b hb => hB.own b (hLf b hb).1 (hLf b hb).2
  have hF8 := pt_f8 hs hP
  have e1 := fr_nat hs
  have e2 := wn_nat hs
  have e3 := f8_nat hs
  have hsp := hs.sp
  have hcs : cStk = 4096 := rfl
  have hn : nWn = stack + cStk + 1744 := rfl
  have hW := (win_facts hs).1
  have hWg := (win_facts hs).2
  unfold NoWrap at hW
  unfold Apart at hWg
  have hwf : (Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (k + 1263)).toBitVec).WF := by
    refine Env.wf_of ?_ ?_
    · simp only [Env.ofMachine_regions, Env.ofMachine_mem0, AllOf]
      exact ⟨hF8, trivial⟩
    · simp only [Env.ofMachine_regions, List.pairwise_cons, List.not_mem_nil, false_implies, implies_true,
        List.Pairwise.nil, and_true]
  let E := Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (k + 1263)).toBitVec
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := hP.rsp.trans (f8_add hs).symm
  have hm : Match E SF st.data := by match_with using [SF] [hrsp8] []
  walk_open hp wD hwf hP.pc hm [] [] as st1 hm1 hc1 hpc1
  ok_split wD_f with g1 g2 g3 g4
  obtain ⟨hw1, he1⟩ := pt_walk hs hL hP ((frR hm1 hwf g3 (r := 0) rfl (by decide)).mono fun q h => slot_win hs h)
    (hm1.kept hwf) hm1.df
  have hr1 : rspOf st1.data = F8 m := (reg_of hm1 g1).trans (ptr0 rfl)
  have hself : DropGPow.selfOf st1.data = at' (Fr m) 640 :=
    (reg_of hm1 g2).trans ((eval_ptr rfl 648).trans (f8_at hs 640))
  -- the `GPow` and its blocks as at the base
  have hGo : ∀ g ∈ GR.blk d0.dmem (at' (Fr m) 640), g.2 ≠ 0 → OwnR m d0.dmem g := fun g hg h0 =>
    hB.own g (by simp [fgL, hg]) h0
  have hGk : ∀ g ∈ GR.blk d0.dmem (at' (Fr m) 640), Agree d0.dmem st1.data.dmem g.1 g.2 ∧
      (g.2 ≠ 0 → live st1.data.dmem g.1 = live d0.dmem g.1) := fun g hg =>
    keepB hs hL he1 (fun h0 => ⟨(hGo g hg h0).2.2.2.2.1, (hGo g hg h0).2.2.2.2.2.2, (hGo g hg h0).2.2.2.2.2.1⟩)
      fun b hb => hLG b hb g hg
  have eG := GR.congr d0.dmem st1.data.dmem (at' (Fr m) 640) (pt_ag hs hL he1 (by decide)) fun g hg => (hGk g hg).1
  obtain ⟨hsub, hnz, hbox⟩ := hlaw st1.data (by rw [hself, eG.2.1]; exact hB.gok) (by
    rw [hself, eG.2.2]
    intro g hg h0
    rw [(hGk g hg).2 h0]
    exact hB.glive g hg h0)
  rw [hself, eG.2.2] at hsub
  have hmG : ∀ b ∈ DropGPow.blocks st1.data, b ∈ GR.blk d0.dmem (at' (Fr m) 640) := fun b hb => hsub.subset hb
  -- the precondition
  have hWm : (DropGPow.W st1.data).toNat = (F8 m).toNat - DropGPow.K := by
    unfold DropGPow.W; rw [hr1, toNat_below (by unfold DropGPow.K; omega)]
  have hK : DropGPow.K = stack + 16 := rfl
  have hF := fr_nw hs
  have e640 : (at' (Fr m) 640).toNat = (Fr m).toNat + 640 := X86.Sym.toNat_add_ofNat _ _ (by omega)
  have hfr1 := part_ok hw1 (by unfold NoWrap; omega) (Kept.refl _) (B := Wn m) (N := nWn) (b := at' (Fr m) 640)
    (n := 96) (by rw [e640]; omega) (by rw [e640]; omega)
  have hpre : DropGPow.Pre st1.data := by
    refine ⟨by rw [hself]; exact hfr1.1, by rw [hself]; exact hfr1.2, by rw [hr1, hK]; omega,
      (part_ok hw1 (by unfold NoWrap; omega) (Kept.refl _) (by rw [hWm, hK]; omega) (by rw [hWm, hK]; omega)).1,
      by unfold NoWrap; rw [hWm, hK]; omega, by unfold Apart; rw [hWm, hK]; omega, ?_, ?_,
      he1.2.2.2.2.trans hB.df, fun b hb => ?_, ?_, hbox⟩
    · unfold Apart; rw [hself, hWm, hK, e640]; omega
    · unfold Apart; rw [hself, e640]; omega
    · obtain ⟨b0, b2⟩ := hnz b hb
      obtain ⟨-, -, o3, o4, o5, o6, o7⟩ := hGo b (hmG b hb) b2
      refine ⟨b0, by rw [(hGk b (hmG b hb)).2 b2]; exact o3, Agree.mapped (hGk b (hmG b hb)).1 o4, o5, o6, ?_, ?_⟩
      · unfold Apart at o7 ⊢; rw [hWm, hK]; omega
      · unfold Apart at o7 ⊢; rw [hself, e640]; omega
    · have hG : List.Pairwise RR (GR.blk d0.dmem (at' (Fr m) 640)) := by
        have h := hB.pw
        simp only [fgL, List.pairwise_cons] at h
        exact h.2.2.2.2.2
      exact (hG.sublist hsub).imp_of_mem fun ha hb' h => h (hnz _ ha).2 (hnz _ hb').2
  refine call_leaf hpc1 hdrop hpre fun st2 hpc2 hsp2 hq => .done _ ⟨DropGPow.blocks st1.data, ?_, fun b hb =>
    ⟨hmG b hb, (hnz b hb).2⟩⟩
  have hE := hq.1.widen (WB' := Wn m) (WN' := stack + cStk) fun q h => by
    unfold DropGPow.W at h
    rw [X86.Sym.inRange_iff (by rw [← DropGPow.W, hWm, hK]; omega), ← DropGPow.W, hWm, hK] at h
    rw [X86.Sym.inRange_iff (by omega)]
    omega
  refine ⟨hpc2, by rw [hsp2, hr1, f8_add hs], fun i hi => hE.2.2.2.1 _ (fun ⟨b, hb, h⟩ => ?_) (hw1 i hi),
    Eff.trans he1 hE (winM_nw hs) (fun b hb => own_clear (hL b hb)) fun b1 hb1 b2 hb2 => ?_⟩
  · obtain ⟨-, b2', -, -, b5, -, b7⟩ := hGo b (hmG b hb) (hnz b hb).2
    exact notIn_of_apart b7.symm (by unfold NoWrap; omega) b5 hi h
  · have h := hLG b1 hb1 b2 (hmG b2 hb2) (hLf b1 hb1).2 (hnz b2 hb2).2
    exact ⟨h.1, (hGo b2 (hmG b2 hb2) (hnz b2 hb2).2).2.2.2.2.1, h.2⟩

end

end

end X86.Pilot.ExecScalarsRest
