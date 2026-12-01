module

public import X86.Pilot.LeavesHeadQ
import all X86.Pilot.LeavesWalks

/-!
# `leaf::Formula::leaves`: an index term

From the term head (`wI`), `g_pow(z)` (to `I2`): its precondition from the frame's facts, its result as the model's
`gz`, read from the same tables.
-/

namespace X86.Pilot.LeavesHeadI

open X86.Sym X86.Code.F.Leaves_4f5325c5 X86.Pilot.LeavesWalks X86.Pilot.LeavesModel X86.Pilot.LeavesInv
  X86.Pilot.LeavesGeo X86.Pilot.LeavesCalls X86.Pilot.LeavesLoop X86.Pilot.LeavesTail X86.Pilot.LeavesVec
  X86.Pilot.LeavesHeadKit

@[expose] public section

theorem wI_ok2 : (wI.S2.reg .rsp == some (.ptr 0 120) && wI.S2.reg .rdi == some (.load 0 144 8) &&
    wI.S2.reg .r14 == some (.load 1 24 8) && wI.S2.reg .r15 == some (.load 1 32 8) &&
    wI.S2.reg .rbx == some (.ptr 0 192) && keeps wI.S2 [.r13, .rbp] && spillS wI.S2 &&
    writesWithin wI.S2 [(0, 120, 128), (0, 736, 992)] && wI.S2.regions == [1024, 40]) = true := by
  decide +kernel

variable [XHostV]

/-- `g_pow`'s tables as the model reads them, kept. -/
theorem gpow_eq {m d : MachineData} (hpre : Pre m) (hf : SameOutside m.dmem d.dmem (InRange (T m) 1104))
    (hdi : d.regs.get64 .rdi = zW m) : GPow.gpowM d = gz m := by
  have hS := sep hpre
  have hlo : ∀ i < 65536, GPow.gLo d i = GPow.gLo m i := fun i hi =>
    keepIn hpre hf hpre.lNw hS.tL.symm (n := 524288) (o := 8 * i) (by omega)
  have hhi : ∀ i < 65536, GPow.gHi d i = GPow.gHi m i := fun i hi =>
    keepIn hpre hf hpre.hNw hS.tH.symm (n := 524288) (o := 8 * i) (by omega)
  have he : GPow.eOf d = zN m % 2 ^ 32 := by unfold GPow.eOf zN; rw [hdi]
  unfold GPow.gpowM GPow.aOf GPow.bOf gz
  rw [he]
  dsimp only
  by_cases h : zN m % 2 ^ 32 / 65536 = 0
  · simp only [h, ↓reduceIte]
    exact hlo _ (by omega)
  · simp only [h, ↓reduceIte]
    rw [hlo _ (by omega), hhi _ (by omega)]

theorem gpowPre {m : MachineData} (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem)
    (hf : SameOutside m.dmem d.dmem (InRange (T m) 1104)) (hsp : rspOf d = FB m + BitVec.ofNat 64 120) :
    GPow.Pre d := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := geo hpre
  have hS := sep hpre
  have eK := fb_add hpre (o := 120) (by decide)
  have eF := fb_add hpre (o := 16) (by decide)
  have hF : GPow.F d = FB m + BitVec.ofNat 64 16 := by
    unfold GPow.F
    rw [hsp, show (120 : Nat) = 16 + 104 from rfl, ← fb_off, BitVec.add_sub_cancel]
  have tL := hS.tL
  have tH := hS.tH
  have tM := hS.tM
  have mN := hpre.mNw
  unfold Apart at tL tH tM
  unfold NoWrap at mN
  refine ⟨by rw [hsp, eK]; omega, by rw [hsp, eK]; omega, by rw [hF]; exact (mapF hpre hk (by decide)).1,
    by rw [hF]; exact (mapF hpre hk (by decide)).2, hpre.lMap.of_kept hk, hpre.lNw, hpre.hMap.of_kept hk, hpre.hNw,
    hpre.mAt.of_sameOutside hf fun i hi hx => ?_, hpre.mNw, ?_, ?_, ?_, hS.lh⟩
  · have hi' : i < 8 := hi
    rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hx
    omega
  all_goals unfold Apart; rw [hF, eF]; omega

/-- **An index term**: `g_pow(z)`, to `I2`. -/
theorem hStepI {k : Nat} (hp : Placed code k) (hgp : Spec (Labels.label gpowL) GPow.Pre GPow.Post)
    {m : MachineData} (hpre : Pre m) {t : Nat} (st : MachineState) (hH : LH k m t st) (hk2 : tag m t = 2) :
    Eventually (stepX) (I2 k m t) st := by
  have hB := hH.base
  have hk := hB.cf.kept
  have hT := hpre.terms hH.zr t hH.tl
  obtain ⟨hmF, hnF⟩ := mapFB hpre hk
  have a1 := fbApart hpre hT.tT
  let R := [(FB m, 1024), (tA m t, 40)]
  let E := Env.ofMachine st.data R (accV m t) (Host.addrOf (k + 119)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, ⟨hT.tMap.of_kept hk, hT.tNw⟩, trivial⟩ (by simp [E, R, a1])
  have hv : HV m t E := hv_of hpre hB hH.zr hT rfl rfl
  have hm : Match E SH st.data := by
    have h0 : Match E (init [1024, 40] [(.rsp, .ptr 0 128), (.rbx, .ptr 0 192)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 128).symm,
        hH.rbx.trans (eval_ptr rfl 192).symm, trivial⟩ trivial trivial trivial
    refine match_withAcc ((h0.withAlign (alignF hpre rfl)).withAlias ?_) fun r hr => hH.acc r hr
    show BinOp.apply .add .W64 ((Sym.load 0 232 8).eval E) (BinOp.apply .mul .W64 (BinOp.apply .add .W64
      (st.data.regs.get64 .r13) (BinOp.apply .mul .W64 (st.data.regs.get64 .r13) (BitVec.ofNat 64 4)))
      (BitVec.ofNat 64 8)) = _
    rw [hv.c232, hH.r13, mul40, Env.base_eq (b := tA m t) (n := 40) rfl]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact (BitVec.add_zero _).symm
  have eT0 := cT0 (E := E) hv.t0
  have eT1 := cT1 (E := E) hv.t0 hT.kind
  have hk2' : (tw m t 0).toNat = 2 := hk2
  ok_split wI_ok2 with i_sp i_di i_14 i_15 i_bx i_kp i_sl i_ww i_rg
  refine walk_then hp wI hwf (by walk_ret) hH.pc hm ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · intro st' ⟨_, hc, _⟩
    have h := hc.2.1
    dsimp only at h
    rw [eT0] at h
    simp at h
    omega
  · intro st' ⟨_, hc, _⟩
    have h := hc.2.1
    dsimp only at h
    rw [eT0] at h
    simp at h
    omega
  · -- `g_pow`.
    intro st1 ⟨hm1, hc, hpc1⟩
    have hB1 : Base m st1 := base_walk hpre hB hm1 hwf rfl i_ww (by decide) (by rw [wordsAvoid_cws]; decide)
      (keeps_reg hm1 i_kp (by simp))
    have hsp1 : rspOf st1.data = FB m + BitVec.ofNat 64 120 := (hm1.regs .rsp _ i_sp).trans (eval_ptr rfl 120)
    refine call_leaf hpc1 hgp (gpowPre hpre hB1.cf.kept hB1.fr hsp1) fun st2 hpc2 hsp2 hQ => .done _ ?_
    obtain ⟨hrax, hfr, hsv⟩ := hQ
    have hF : GPow.F st1.data = FB m + BitVec.ofNat 64 16 := by
      unfold GPow.F
      rw [hsp1, show (120 : Nat) = 16 + 104 from rfl, ← fb_off, BitVec.add_sub_cancel]
    rw [hF] at hfr
    refine ⟨hpc2, ⟨hH.zr, hH.tl, (hsv.1 .r13 rfl).trans ((keeps_reg hm1 i_kp (by simp)).trans hH.r13),
      spill_keep hpre (spill_of hm1 hwf rfl (by rw [i_rg]; rfl) i_sl) hfr fun p hp => by
        have := inF hpre (by decide) hp; omega,
      base_call hpre hB1 hsv hfr (fun p hp => inF_fb hpre (by decide) hp)
        (cws_off hpre (by rw [wordsOff_cws]; decide) (by decide))⟩,
      hk2, rsp_back hsp1 hsp2, (hsv.1 .rbx rfl).trans ((hm1.regs .rbx _ i_bx).trans (eval_ptr rfl 192)),
      hrax.trans (gpow_eq hpre hB1.fr ((hm1.regs .rdi _ i_di).trans hv.c144)),
      (hsv.1 .r14 rfl).trans ((hm1.regs .r14 _ i_14).trans hv.t24),
      (hsv.1 .r15 rfl).trans ((hm1.regs .r15 _ i_15).trans hv.t32)⟩
  · intro st' ⟨_, hc, _⟩
    have h := hc.2.1
    dsimp only at h
    rw [eT1] at h
    simp at h
    omega
  · intro st' ⟨_, hc, _⟩
    have h := hc.2.1
    dsimp only at h
    rw [eT1] at h
    simp at h
    omega

end

end X86.Pilot.LeavesHeadI
