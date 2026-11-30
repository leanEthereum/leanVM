module

public import X86.Pilot.NewCall0XKit11
public import X86.Pilot.NewCall0XKit12
public import X86.Pilot.NewCall0XSteps1
public import X86.Code.F.Wots_codeword
import all X86.Pilot.NewCall0W5
import all X86.Pilot.NewCall0W0

/-!
# `__aggregate_with`'s witness task (`New_call`): a leanXMSS slot's codewords

`s212`: `codeword` of the bottom digest (frame 2240) into frame 1216. `s1438`: `codeword` of the top digest (frame
576) into frame 2240, the bottom digits' copies kept. Each: the tag, and the digits after it when a codeword.
-/

namespace X86.Pilot.NewCall0XSteps11

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XComp
  X86.Pilot.NewCall0XKit X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0XKit4 X86.Pilot.NewCall0XKit11
  X86.Pilot.NewCall0XKit12 X86.Pilot.NewCall0XSteps1 X86.Pilot.NewCall0W5 X86.Pilot.NewCall0W0

@[expose] public section

variable [AllocModel] [XHost]

/-- **The bottom codeword** (212 to 217). -/
theorem s212 {k : Nat} (hp : Placed code k)
    (hcw : Spec (Labels.label X86.Code.F.Wots_codeword.sym) WotsCodeword.Pre WotsCodeword.Post) : S212 k := by
  intro m hpre hx i d0 _ st h0 hX
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  have hB := hX.xh.xb
  obtain ⟨hmR, -⟩ := mapR hpre hB.cf.kept
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 217)).toBitVec
  have hwf : E.WF := env0 hpre hB.cf.kept _
  have hm : Match E NewCall0W0.S212 st.data := by
    have h0' : Match E (init [3392] [(.rbx, .ptr 0 192), (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨(hX.rbx.trans (sp_r m 176)).trans (eval_ptr rfl 192).symm,
        hB.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0'.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w212_ok with kp bx dx si di sp r12 ra ww rg
  walk_open hp w212 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hf1 := frR hm1 hwf ww (r := 0) rfl (by decide)
  have hdg : WotsCodeword.dOf st1.data = dgB m.dmem (xT m i) := by
    unfold WotsCodeword.dOf
    rw [reg_of hm1 dx, reg_of hm1 si]
    show E.load 0 2264 8 ++ E.load 0 2256 8 = dgB m.dmem (xT m i)
    rw [load_eq (r := 0) rfl hmR (by decide), load_eq (r := 0) rfl hmR (by decide), ← hX.dg]
    unfold word128
    rw [sp_add, sp_r]
  refine NewCall0XKit12.cw_call hcw hpre hB hX.xh.h hf1 (hm1.kept hwf) hm1.df
    ((reg_of hm1 sp).trans (eval_ptr rfl 8)) (oo := 1216) (by decide) (by decide)
    ((reg_of hm1 di).trans ((eval_ptr rfl 1232).trans (sp_r m 1216).symm)) hdg hpc1
    fun st2 hpc2 hB2 H2 hcs hkf htag hcw1 => ?_
  refine .done _ ⟨hpc2, ⟨hB2, H2⟩, fun p hp' => ?_, htag, hcw1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hX.ws p hp']
    refine word_congr fun j hj => ?_
    have hp1 : p.1 = 16 ∨ p.1 = 24 := by
      simp only [tbT, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl <;> simp
    rw [sp_add]
    refine (hkf _ (by omega) (by omega) (by omega)).trans (hf1 _ ?_)
    rintro ⟨q, hq, q1, q2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    rw [r_off hpre (by omega)] at q1 q2
    dsimp only at q1 q2
    omega
  · exact (hcs .r12 rfl).trans ((reg_of hm1 r12).trans ((eval_ptr rfl 1232).trans (sp_r m 1216).symm))
  · exact (hcs .r13 rfl).trans ((reg_all hm1 kp (q := .r13) (by simp)).trans hX.r13)
  · exact (hcs .r14 rfl).trans ((reg_all hm1 kp (q := .r14) (by simp)).trans hX.r14)
  · exact (hcs .r15 rfl).trans ((reg_all hm1 kp (q := .r15) (by simp)).trans hX.r15)
  · exact (hcs .rbx rfl).trans ((reg_of hm1 bx).trans ((eval_ptr rfl 192).trans (sp_r m 176).symm))

/-- **The top codeword** (1438 to 1442). -/
theorem s1438 {k : Nat} (hp : Placed code k)
    (hcw : Spec (Labels.label X86.Code.F.Wots_codeword.sym) WotsCodeword.Pre WotsCodeword.Post) : S1438 k := by
  intro m hpre hx i d0 _ st h0 hX
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  have hB := hX.xh.xb
  obtain ⟨hmR, -⟩ := mapR hpre hB.cf.kept
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1442)).toBitVec
  have hwf : E.WF := env0 hpre hB.cf.kept _
  have hm : Match E NewCall0W5.S1438 st.data := by
    have h0' : Match E (init [3392] [(.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0'.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w1438_ok with cs kp dx si di sp ra ww rg
  walk_open hp w1438 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hf1 := frR hm1 hwf ww (r := 0) rfl (by decide)
  have hdg : WotsCodeword.dOf st1.data = dgT m.dmem (xT m i) := by
    unfold WotsCodeword.dOf
    rw [reg_of hm1 dx, reg_of hm1 si]
    show E.load 0 600 8 ++ E.load 0 592 8 = dgT m.dmem (xT m i)
    rw [load_eq (r := 0) rfl hmR (by decide), load_eq (r := 0) rfl hmR (by decide), ← hX.dg]
    unfold word128
    rw [sp_add, sp_r]
  refine NewCall0XKit12.cw_call hcw hpre hB hX.xh.h hf1 (hm1.kept hwf) hm1.df
    ((reg_of hm1 sp).trans (eval_ptr rfl 8)) (oo := 2240) (by decide) (by decide)
    ((reg_of hm1 di).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm)) hdg hpc1
    fun st2 hpc2 hB2 H2 hcs hkf htag hcw1 => ?_
  have hK2 : ∀ o, 16 ≤ o → o < 2256 →
      st2.data.dmem.get? (R m + BitVec.ofNat 64 o) = st.data.dmem.get? (R m + BitVec.ofNat 64 o) :=
    fun o h1 h2 => by
      refine (hkf o h1 (by omega) (by omega)).trans (hf1 _ ?_)
      rintro ⟨p, hp', q1, q2⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      subst hp'
      rw [r_off hpre (by omega)] at q1 q2
      dsimp only at q1 q2
      omega
  have hseg : ∀ {o s n : Nat} {x : BitVec 128}, o + n ≤ 2240 →
      CwSeg st.data.dmem (SP m + BitVec.ofNat 64 o) x s n → CwSeg st2.data.dmem (SP m + BitVec.ofNat 64 o) x s n :=
    fun hn hc j hj => by
      rw [← hc j hj, sp_add]
      exact hK2 _ (by omega) (by omega)
  have hrg : ∀ q, calleeSaved q = true → st2.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => (hcs q hq).trans (reg_cs hm1 cs hq)
  refine .done _ ⟨hpc2, ⟨hB2, H2⟩, ws_keep hX.ws fun p hp j hj => ?_, hX.ok, htag, hcw1, hseg (by decide) hX.cw,
    hseg (by decide) hX.t784, ?_, hseg (by decide) hX.t1008, hseg (by decide) hX.t960,
    (hrg .r12 rfl).trans hX.r12, (hrg .r13 rfl).trans hX.r13⟩
  · have := tbF_off p hp
    exact hK2 _ (by omega) (by omega)
  · rw [hrg .rbx rfl]
    exact hX.rbx

end

end X86.Pilot.NewCall0XSteps11
