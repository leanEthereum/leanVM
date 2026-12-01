module

public import X86.Pilot.PairSteps2
public import X86.Cfg.Tac

/-! `PairSteps2.entry` again, by the step tactics (a validation of `X86.Cfg.Tac`). -/

namespace X86.Cfg.TacCheckPair

open X86.Sym X86.Pilot X86.Code.F.Pair_5591b055 X86.Pilot.PairWalks X86.Pilot.PairModel X86.Pilot.PairInv X86.Pilot.PairSteps
  X86.Pilot.PairSteps2

@[expose] public section

variable [XHostV]

theorem entry {kk : Nat} (hp : Placed code kk) {m : MachineData} (hpre : Pre m) :
    Eventually (stepX) (OH kk m 0) ⟨m, Host.addrOf kk⟩ := by
  obtain ⟨hga, g1, g2, g3, g4⟩ := gp hpre
  obtain ⟨hmS, hnS⟩ := mapS hpre (Kept.refl m.dmem)
  pre_facts hpre
  have sK := hpre.sK
  rw [Apart] at sK
  let E0 := Env.ofMachine m [(SA m, 56)] (fun _ => 0) 0
  have hwf0 : E0.WF := by env_auto
  have hm0 : Match E0 SE m := by match_auto using [SE] [sa48]
  ok_split wE_ok with hsp1 hbp1 hkr1 b1 b2 b3 b4 b5 b6 hww1 hrg1
  walk_leaves hp wE hwf0 rfl hm0 [] as st1 hm1 hc1 hpc1
  have hf1 := frR hm1 hwf0 hww1 (r := 0) rfl rfl
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf0
  have hkq1 : ∀ q ∈ [Reg64.rdi, .rsi, .rdx, .rcx, .r8, .r12, .r13, .r14, .r15, .rbx],
      st1.data.regs.get64 q = m.regs.get64 q := fun q hq => reg_all hm1 hkr1 hq
  have hrsp1 : rspOf st1.data = G m + BitVec.ofNat 64 64 := by
    refine (reg_of hm1 hsp1).trans ?_
    show BinOp.apply .sub .W64 (BinOp.apply .and .W64 ((Sym.ptr 0 0).eval E0) (BitVec.ofNat 64 18446744073709551584))
      (BitVec.ofNat 64 2240) = _
    rw [ptr0 rfl]
    exact rsp_entry
  have hrbp1 : st1.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40 := by reg_auto []
  obtain ⟨hmG, hnG⟩ := mapG hpre hk1
  have hsM : Mapped st1.data.dmem (selfP m) 16 := hpre.sMap.of_kept hk1
  let EP := Env.ofMachine st1.data [(G m, 2304), (selfP m, 16)] (fun _ => 0) 0
  have hwfP : EP.WF := by env_auto
  have hl1 : ∀ o, o + 8 ≤ 16 → (Sym.load 1 o 8).eval EP = word m.dmem (selfP m + BitVec.ofNat 64 o) :=
    fun o ho => (load_eq (r := 1) rfl hsM ho).trans (by keep_auto [hf1])
  have hmP : Match EP SP st1.data := by match_auto using [SP] [hrsp1, hkq1 .rsi (by simp), selfP]
  ok_split wP_ok with ax sp r14 r15 kr l80 l96 l104 l112 l120 l128 l136 zs ww rg
  walk_leaves hp wP hwfP hpc1 hmP []
  refine .done _ ?_
  have hf2 := frR hm' hwfP ww (r := 0) rfl rfl
  have hw : ∀ o, o + 8 ≤ 2304 → word st'.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wP.S0.mem 0 o 8).eval EP :=
    fun o ho => hm'.word hwfP (r := 0) (sz := 2304) (by rw [rg]; rfl) rfl ho
  have hfix : Fix m st' := by
    refine ⟨by reg_auto [hrbp1], pushes_of fun o ho _ => (show word st'.data.dmem (SA m + BitVec.ofNat 64 o) =
      word st1.data.dmem (SA m + BitVec.ofNat 64 o) by keep_auto [hf2]).trans
      (hm1.word hwf0 (r := 0) (sz := 56) (by rw [hrg1]; rfl) rfl (by omega)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      by frame_auto [hf1, hf2], hk1.trans (hm'.kept hwfP), hm'.df.trans hm1.df⟩
    · rw [← sa48 m]; keep_auto [hf1, hf2]
    · rw [hw 80 (by decide), l80]; val_auto [hkq1 .rdi (by simp), outP]
    · rw [hw 96 (by decide), l96, hl1 0 (by decide), BitVec.add_zero]; rfl
    · rw [hw 104 (by decide), l104]; exact eval_ptr rfl 16
    · rw [hw 112 (by decide), l112]; val_auto [hkq1 .rcx (by simp), highP]
    · rw [hw 120 (by decide), l120]; val_auto [hkq1 .r8 (by simp)]
    · rw [hw 128 (by decide), l128]; val_auto [hkq1 .rdx (by simp), lowP]
    · rw [hw 136 (by decide), l136, hl1 8 (by decide)]
  refine ⟨hpc', by decide, hfix, by reg_auto [], by reg_auto [], by reg_auto [hkq1 .r8 (by simp)],
    by reg_auto [hkq1 .rcx (by simp), highP], fun k hk e he c hc q hq => ?_⟩
  have ho := accOff_lt he hc hq
  have h8 : accOff e c q % 8 = 0 := by unfold accOff; omega
  rw [hw _ (by omega), show 992 + 256 * k + accOff e c q = 992 + 8 * ((256 * k + accOff e c q) / 8) by omega,
    isZ_eval EP (List.all_eq_true.mp zs _ (List.mem_range.mpr (by omega)))]
  rfl

theorem mulPre {m : MachineData} (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem) {oS oR : Nat}
    (hs : MulUnreduced.selfOf d = G m + BitVec.ofNat 64 oS) (hr : MulUnreduced.rhsOf d = G m + BitVec.ofNat 64 oR)
    (ho : MulUnreduced.outOf d = G m + BitVec.ofNat 64 1760) (hsp : rspOf d = G m + BitVec.ofNat 64 56)
    (h1 : oS % 32 = 0) (h2 : oR % 32 = 0) (h3 : 64 ≤ oS) (h4 : 64 ≤ oR) (h5 : oS + 128 ≤ 1760) (h6 : oR + 128 ≤ 1760)
    (h7 : oS + 128 ≤ oR ∨ oR + 128 ≤ oS) : MulUnreduced.Pre d := by
  obtain ⟨hga, g1, g2, g3, g4⟩ := gp hpre
  pre_facts hpre
  have hkM := hpre.kMap
  pre_auto hk [hs, hr, ho, hsp]

end

end X86.Cfg.TacCheckPair
