module

public import X86.Pilot.NewCall0XSteps17

/-!
# `__aggregate_with`'s witness task (`New_call`): a leanXMSS slot's index loop head

`from160`: 160 to 168 by the walk of the shift (`from160g`). `s153`: the index vector with room, to 160; full,
`grow_one` (`gr_call`), back at 158. `s158`: its header reloaded, to 160.
-/

namespace X86.Pilot.NewCall0XSteps18

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.PushKit
  X86.Pilot.ADCallees X86.Pilot.NewCall0Model X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel
  X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XComp X86.Pilot.NewCall0XKit X86.Pilot.NewCall0XKit21
  X86.Pilot.NewCall0XKit11 X86.Pilot.NewCall0XSteps1 X86.Pilot.NewCall0XSteps17 X86.Pilot.NewCall0XW153

@[expose] public section

variable [AllocModel] [XHost]

/-- **From 160 to 168**. -/
theorem from160 {k : Nat} (hp : Placed code k)
    (hgp : Spec (Labels.label X86.Code.F.Field_g_pow.sym) GPow.Pre GPow.Post) {m : MachineData} (hpre : Pre m)
    (hx : PX m) {i : Nat} {d0 : DataMem} (h0 : M0 m i d0) {s : Nat} {st : MachineState} (hX : X160 k m i d0 s st) :
    Eventually (stepX) (X168 k m i d0 s) st := by
  have hs := hX.lt
  obtain rfl | rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
  · exact from160g hp hgp w160a w160a_ok hpre hx h0 hX
  · exact from160g hp hgp w160b w160b_ok hpre hx h0 hX
  · exact from160g hp hgp w160c w160c_ok hpre hx h0 hX
  · exact from160g hp hgp w160d w160d_ok hpre hx h0 hX

/-- **The index vector's growth if full** (153 to 158 or 168). -/
theorem s153 {k : Nat} (hp : Placed code k)
    (hg : Spec (Labels.label X86.Code.F.Grow_one_12.sym) (GrowOne.PreNN 8 16) (GrowOne.Post 8 16))
    (hgp : Spec (Labels.label X86.Code.F.Field_g_pow.sym) GPow.Pre GPow.Post) : S153 k := by
  intro m hpre hx i d0 s st h0 hX
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  have hB := hX.xb
  have hs := hX.lt
  have hlen : lenAt st.data.dmem (SP m + BitVec.ofNat 64 848) = s := by
    have := congrArg List.length hX.vi.2.1
    rwa [vecV_len, lxIdx_len (by omega)] at this
  have hle := hX.vi.1.le
  rw [hlen] at hle
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 158)).toBitVec
  have hwf : E.WF := env0 hpre hB.cf.kept _
  have hm : Match E I153 st.data := by
    have h0' : Match E (init [3392] [(.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0'.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w153_ok with mem0 sp0 kp0 rg0 kp1 di1 sp1 ra1 ww1 rg1
  walk_open hp w153 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- Room: to 160.
    walk_conds at hc1
    replace hc1 : ¬st.data.regs.get64 .r15 = st.data.regs.get64 .r13 := hc1
    rw [hX.r15, hX.r13] at hc1
    have hroom : s < capAt st.data.dmem (SP m + BitVec.ofNat 64 848) := by
      refine Nat.lt_of_le_of_ne hle fun h => hc1 ?_
      rw [h, capAt, ← toN]
    have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem0
    have hsp : rspOf st1.data = SP m := (reg_of hm1 sp0).trans (eval_ptr rfl 16)
    have hr : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => reg_all hm1 kp0 hq
    refine Eventually.mono (from160 hp hgp hpre hx h0 (st := st1) ⟨hpc1, xb_dmem hB he hm1.df hsp, hs,
      by rw [he]; exact hX.ws, (hr .r12 (by simp)).trans hX.r12, by rw [hr .r13 (by simp), he]; exact hX.r13,
      by rw [hr .r14 (by simp), he]; exact hX.r14, (hr .r15 (by simp)).trans hX.r15,
      (hr .rbp (by simp)).trans hX.rbp, by rw [he]; exact hX.vi, by rw [he]; exact hroom, by rw [he]; exact hX.vw,
      by rw [he]; exact hX.vfit, by rw [he]; exact hX.vsep⟩) fun _ h => .inr h
  · -- Full: `grow_one`, back at 158.
    walk_conds at hc1
    replace hc1 : st.data.regs.get64 .r15 = st.data.regs.get64 .r13 := hc1
    rw [hX.r15, hX.r13] at hc1
    have hfull : capAt st.data.dmem (SP m + BitVec.ofNat 64 848) = s := by
      unfold capAt
      rw [← hc1, BitVec.toNat_ofNat]
      omega
    refine gr_call hg hpre hB (ov := 848) (ow := 824) (.inr ⟨rfl, rfl⟩) hX.vi hX.vw hX.vsep (by rw [hlen, hfull])
      (by rw [hfull]; exact hs) (frR hm1 hwf ww1 (r := 0) rfl (by decide)) (hm1.kept hwf) hm1.df
      ((reg_of hm1 sp1).trans (eval_ptr rfl 8)) ((reg_of hm1 di1).trans ((eval_ptr rfl 864).trans (sp_r m 848).symm))
      hpc1 fun st2 hpc2 hB2 hcs hV2 hcap2 hW2 hcw2 hS2 hfk => .done _ (.inl ?_)
    have hr : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => reg_all hm1 kp1 hq
    have hnc : ncap 16 s ≤ 8 := ncap_le hs
    have hnc' : s + 1 ≤ ncap 16 s := by unfold ncap; omega
    rw [hfull] at hcap2
    refine ⟨hpc2, hB2, hs, ws_keep hX.ws fun p hp j hj => ?_, (hcs .r12 rfl).trans ((hr .r12 (by simp)).trans hX.r12),
      (hcs .r15 rfl).trans ((hr .r15 (by simp)).trans hX.r15), (hcs .rbp rfl).trans ((hr .rbp (by simp)).trans hX.rbp),
      hV2, by rw [hcap2]; omega, hW2, ⟨by rw [hcap2]; omega, by rw [hcw2]; exact hX.vfit.2⟩, hS2⟩
    have hp1 : p.1 = 16 ∨ p.1 = 24 := by
      simp only [tbT, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp
    exact hfk _ (by omega) (by omega) (by omega)

/-- **The index entry, `g_pow`** (158 to 168). -/
theorem s158 {k : Nat} (hp : Placed code k)
    (hgp : Spec (Labels.label X86.Code.F.Field_g_pow.sym) GPow.Pre GPow.Post) : S158 k := by
  intro m hpre hx i d0 s st h0 hX
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  have hB := hX.xb
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) 0
  have hwf : E.WF := env0 hpre hB.cf.kept 0
  have hm : Match E I153 st.data := by
    have h0' : Match E (init [3392] [(.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0'.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  obtain ⟨hmR, -⟩ := mapR hpre hB.cf.kept
  ok_split w158_ok with mem0 sp0 kp0 r13 r14 rg0
  walk_open hp w158 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem0
  have hsp : rspOf st1.data = SP m := (reg_of hm1 sp0).trans (eval_ptr rfl 16)
  have hr : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => reg_all hm1 kp0 hq
  have hld : ∀ o, o + 8 ≤ 3376 → E.load 0 (16 + o) 8 = word st.data.dmem (SP m + BitVec.ofNat 64 o) :=
    fun o ho => by rw [load_eq (r := 0) rfl hmR (by omega), sp_r]
  exact from160 hp hgp hpre hx h0 (st := st1) ⟨hpc1, xb_dmem hB he hm1.df hsp, hX.lt,
    by rw [he]; exact hX.ws, (hr .r12 (by simp)).trans hX.r12,
    by rw [he]; exact (reg_of hm1 r13).trans (hld 848 (by decide)),
    by rw [he]; exact (reg_of hm1 r14).trans (hld 856 (by decide)), (hr .r15 (by simp)).trans hX.r15,
    (hr .rbp (by simp)).trans hX.rbp, by rw [he]; exact hX.vi, by rw [he]; exact hX.room, by rw [he]; exact hX.vw,
    by rw [he]; exact hX.vfit, by rw [he]; exact hX.vsep⟩

end

end X86.Pilot.NewCall0XSteps18
