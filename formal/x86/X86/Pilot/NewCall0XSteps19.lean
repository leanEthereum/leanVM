module

public import X86.Pilot.NewCall0XSteps17

/-!
# `__aggregate_with`'s witness task (`New_call`): a leanXMSS slot's windows vector's growth

`s168`: back from `g_pow`, the power to RBX, the windows' length to RBP; the windows vector with room, to 174; full,
`grow_one` on it (`gr_call`), back at 174.
-/

namespace X86.Pilot.NewCall0XSteps19

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.PushKit
  X86.Pilot.ADCallees X86.Pilot.NewCall0Model X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel
  X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XComp X86.Pilot.NewCall0XKit X86.Pilot.NewCall0XKit4
  X86.Pilot.NewCall0XKit11
  X86.Pilot.NewCall0XKit21 X86.Pilot.NewCall0XSteps1 X86.Pilot.NewCall0XSteps17 X86.Pilot.NewCall0XW153

@[expose] public section

variable [AllocModel] [XHost]

/-- **The windows vector's growth if full** (168 to 174). -/
theorem s168 {k : Nat} (hp : Placed code k)
    (hg : Spec (Labels.label X86.Code.F.Grow_one_12.sym) (GrowOne.PreNN 8 16) (GrowOne.Post 8 16)) : S168 k := by
  intro m hpre hx i d0 s st h0 hX
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  have hB := hX.xb
  have hs := hX.lt
  have hlen : lenAt st.data.dmem (SP m + BitVec.ofNat 64 824) = s := by
    have := congrArg List.length hX.vw.2.1
    rwa [vecV_len, lxWin_len (by omega)] at this
  have hle := hX.vw.1.le
  rw [hlen] at hle
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 174)).toBitVec
  have hwf : E.WF := env0 hpre hB.cf.kept _
  have hm : Match E I153 st.data := by
    have h0' : Match E (init [3392] [(.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0'.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  obtain ⟨hmR, -⟩ := mapR hpre hB.cf.kept
  have hld : ∀ o, o + 8 ≤ 3376 → E.load 0 (16 + o) 8 = word st.data.dmem (SP m + BitVec.ofNat 64 o) :=
    fun o ho => by rw [load_eq (r := 0) rfl hmR (by omega), sp_r]
  have hl840 : E.load 0 856 8 = BitVec.ofNat 64 s := by
    rw [hld 840 (by decide), ← hlen, lenAt, BitVec.add_assoc, ← BitVec.ofNat_add, ← toN]
  have hc824 : (E.load 0 840 8).toNat = capAt st.data.dmem (SP m + BitVec.ofNat 64 824) := by
    rw [hld 824 (by decide)]; rfl
  ok_split w168_ok with mem0 sp0 kp0 bx0 bp0 rg0 kp1 bx1 bp1 di1 sp1 ra1 ww1 rg1
  walk_open hp w168 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- Room: to 174.
    walk_conds at hc1
    replace hc1 : ¬E.load 0 856 8 = E.load 0 840 8 := hc1
    rw [hl840] at hc1
    have hroom : s < capAt st.data.dmem (SP m + BitVec.ofNat 64 824) := by
      refine Nat.lt_of_le_of_ne hle fun h => hc1 ?_
      rw [h, ← hc824, ← toN]
    have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem0
    have hsp : rspOf st1.data = SP m := (reg_of hm1 sp0).trans (eval_ptr rfl 16)
    have hr : ∀ q ∈ [Reg64.rax, .r12, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => reg_all hm1 kp0 hq
    refine .done _ (.inr (.inl ⟨hpc1, xb_dmem hB he hm1.df hsp, hs, by rw [he]; exact hX.ws, ?_,
      (reg_of hm1 bp0).trans hl840, (hr .r12 (by simp)).trans hX.r12, by rw [hr .r13 (by simp), he]; exact hX.r13,
      by rw [hr .r14 (by simp), he]; exact hX.r14, (hr .r15 (by simp)).trans hX.r15, by rw [he]; exact hX.vi,
      by rw [he]; exact hX.vw, by rw [he]; exact hroom, by rw [he]; exact hX.vfit, by rw [he]; exact hX.vsep⟩))
    rw [(reg_of hm1 bx0 : st1.data.regs.get64 .rbx = st.data.regs.get64 .rax)]
    exact hX.rax
  · -- Full: `grow_one`, back at 174.
    walk_conds at hc1
    replace hc1 : E.load 0 856 8 = E.load 0 840 8 := hc1
    rw [hl840] at hc1
    have hfull : capAt st.data.dmem (SP m + BitVec.ofNat 64 824) = s := by
      rw [← hc824, ← hc1, BitVec.toNat_ofNat]
      omega
    refine gr_call hg hpre hB (ov := 824) (ow := 848) (.inl ⟨rfl, rfl⟩) hX.vw hX.vi (vsep_symm hX.vsep)
      (by rw [hlen, hfull]) (by rw [hfull]; exact hs) (frR hm1 hwf ww1 (r := 0) rfl (by decide)) (hm1.kept hwf)
      hm1.df ((reg_of hm1 sp1).trans (eval_ptr rfl 8))
      ((reg_of hm1 di1).trans ((eval_ptr rfl 840).trans (sp_r m 824).symm))
      hpc1 fun st2 hpc2 hB2 hcs hV2 hcap2 hW2 hcw2 hS2 hfk => .done _ (.inr (.inl ?_))
    have hr : ∀ q ∈ [Reg64.rax, .r12, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => reg_all hm1 kp1 hq
    have hnc : ncap 16 s ≤ 8 := ncap_le hs
    have hnc' : s + 1 ≤ ncap 16 s := by unfold ncap; omega
    rw [hfull] at hcap2
    have hwk : ∀ o, o + 8 ≤ 824 ∨ 840 ≤ o → o + 8 ≤ 3376 →
        word st2.data.dmem (SP m + BitVec.ofNat 64 o) = word st.data.dmem (SP m + BitVec.ofNat 64 o) :=
      fun o h2 h3 => word_congr fun j hj => by
        rw [sp_add]
        exact hfk _ (by omega) (by omega) (by omega)
    refine ⟨hpc2, hB2, hs, ws_keep hX.ws fun p hp j hj => ?_, ?_,
      (hcs .rbp rfl).trans ((reg_of hm1 bp1).trans hl840),
      (hcs .r12 rfl).trans ((hr .r12 (by simp)).trans hX.r12),
      (hcs .r13 rfl).trans ((hr .r13 (by simp)).trans (hX.r13.trans (hwk 848 (by decide) (by decide)).symm)),
      (hcs .r14 rfl).trans ((hr .r14 (by simp)).trans (hX.r14.trans (hwk 856 (by decide) (by decide)).symm)),
      (hcs .r15 rfl).trans ((hr .r15 (by simp)).trans hX.r15), hW2, hV2, by rw [hcap2]; omega,
      ⟨by rw [hcw2]; exact hX.vfit.1, by rw [hcap2]; omega⟩, vsep_symm hS2⟩
    · have hp1 : p.1 = 16 ∨ p.1 = 24 := by
        simp only [tbT, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> simp
      exact hfk _ (by omega) (by omega) (by omega)
    · show 0#64 ++ reg st2.data .rbx = cnt m.dmem (idxN m.dmem (xT m i) >>> (8 * s) % 256)
      rw [hcs .rbx rfl, show reg st1.data .rbx = st1.data.regs.get64 .rbx from rfl,
        (reg_of hm1 bx1 : st1.data.regs.get64 .rbx = st.data.regs.get64 .rax)]
      exact hX.rax

end

end X86.Pilot.NewCall0XSteps19
