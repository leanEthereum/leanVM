module

public import X86.Pilot.WitPH357

/-!
# `Witness::prove`'s head: cut 357 to 368 (walks `w357a`, `w357b`)
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts X86.Pilot.WitPWalks X86.Pilot.WitPWalksKit
  X86.Code.F.Prove
open X86.Pilot.StackOpenDefs (at' esAt vecE eAt)
open X86.Pilot.WitPChal (G Geo geo stackPart stack_in bd_stk bd_gone aG mapped_get none_of_kept seg8)

@[expose] public section

theorem cmp64 (x y : BitVec 64) : CmpOp.apply .ult .W64 x y = x.ult y ∧ CmpOp.apply .eq .W64 x y = (x == y) := by
  simp [CmpOp.apply, low, Width.bits]

/-- The zero value's lanes from XMM0. -/
theorem vz [Labels] (E : Env) (h : E.zmms .mm0 = 0#512) :
    Sym.eval E (.vlane (.un .low .W128 (.reg .mm0)) 0) = 0#64 ∧
      Sym.eval E (.vlane (.un .low .W128 (.reg .mm0)) 1) = 0#64 := by
  simp only [Sym.eval, VSym.eval, h]
  decide +kernel

theorem tbs_eq [XHost] {m : MachineData} {d d' : DataMem} {i : Nat} (h0 : fw m d' 8224 = fw m d 8224)
    (h8 : fw m d' 8232 = fw m d 8232) : tbs m d' i = tbs m d i := by
  unfold tbs ab
  rw [vb_fw h0 h8]

section
variable [XHost] [AllocModel]

/-- **Cut 368** from cut 357 and its walk's facts. -/
theorem toM368 {C : Callees} {R : Rep C} {K k : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {seg rl : List V} {i : Nat} {st st1 : MachineState} (a : L357 C R K k m seg rl i st) (hw : WS m 59488 16 st st1)
    (hpc : st1.pc = Host.addrOf (k + 368))
    (hr : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r15], st1.data.regs.get64 r = st.data.regs.get64 r)
    (h14 : reg st1.data .r14 = fw m st.data.dmem (3040 + 8 * i))
    (hdi : reg st1.data .rdi = BinOp.apply .shl .W64 (fw m st.data.dmem (3040 + 8 * i)) (BitVec.ofNat 64 4))
    (z0 : fw m st1.data.dmem 59456 = 0#64) (z8 : fw m st1.data.dmem 59464 = 0#64) :
    M368 C R K k m seg rl i st1 := by
  have lt := a.t.lt
  have hs := szOk hpre lt
  have hl : fw m st.data.dmem (3040 + 8 * i) = BitVec.ofNat 64 (tl m i) := by
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact a.t.l0
    · exact a.t.l1
  have q1 := qWS hK hpre a.q hw (.inr (.inr (.inr (by decide)))) (.inr (.inr (.inr (by decide))))
    (hr .rbp (by simp))
  have e : tbs m st1.data.dmem i = tbs m st.data.dmem i :=
    tbs_eq (hwFw hK hpre hw (by decide) (by decide)) (hwFw hK hpre hw (by decide) (by decide))
  have lr : LR m i st1 := by
    refine ⟨(hr .r15 (by simp)).trans a.lr.r15, ?_⟩
    rw [show reg st1.data .r12 = reg st.data .r12 from hr .r12 (by simp)]
    exact a.lr.r12
  refine ⟨hpc, e ▸ q1, tWS hK hpre a.t hw (.inr (by decide)) (fun _ => .inr (by decide)), lr,
    (hr .rbx (by simp)).trans a.rbx, h14.trans hl, ?_, z0, z8⟩
  rw [hdi, hl]
  exact hs.2.2.1

/-- **Cut 357 to 368 at turn 0.** -/
theorem s357a {C : Callees} {R : Rep C} {K k : Nat} (hp : Placed code k) (hK : 400 ≤ K) {m : MachineData}
    (hpre : Pre C R K m) {seg rl : List V} {st : MachineState} (a : L357 C R K k m seg rl 0 st) :
    Eventually stepX (M368 C R K k m seg rl 0) st := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have a1 := gm.al1
  have a2 := gm.al2
  have h0 := gm.h0
  have h8 := gm.h8
  have hga := gm.ga
  have bd := a.q.hk.bd
  obtain ⟨gM, gN, -⟩ := bd_stk hpre (by omega) bd (b := G m) (n := 87936) (by omega) (by omega)
  let E := Env.ofMachine st.data [(G m, 87936)] (fun _ => 0) (Host.addrOf (k + 368)).toBitVec
  have hwf : E.WF := by env_with [⟨gM, gN⟩] [hg, h0, h8, a1, a2]
  have hBG : B m = G m + BitVec.ofNat 64 32 := (below_add _ _).symm
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := bd.rsp.trans hBG
  have hrbx : st.data.regs.get64 .rbx = G m + BitVec.ofNat 64 3072 := a.rbx.trans (aG m _)
  have hm : Match E S357a st.data := by match_with using [S357a] [hrsp, hrbx] [hg, h0, h8, a1, a2, hga]
  have hld : ∀ o, o + 8 ≤ 87936 → E.load 0 o 8 = word st.data.dmem (G m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 0) rfl gM ho
  have hfw : E.load 0 3072 8 = fw m st.data.dmem (3040 + 8 * 0) := by
    rw [hld 3072 (by decide)]; unfold fw; rw [aG]
  have hl : E.load 0 3072 8 = BitVec.ofNat 64 (tl m 0) := hfw.trans a.t.l0
  have hs := szOk hpre (show 0 < 2 by decide)
  have hrcx : E.regs .rcx = 9223372036854775800#64 := a.rcx
  have hrdx : E.regs .rdx = 1152921504606846975#64 := a.rdx
  have hz : E.zmms .mm0 = 0#512 := a.mm0
  walk_keep hp w357a hwf a.pc hm as st1 hm1 hc1 hpc1
  · exfalso
    simp only [CondsOk, AllOf, and_true] at hc1
    rw [cond357] at hc1
    have e1 : SBool.eval E (.or (.cmp .ult .W64 (.load 0 3072 8) (.reg .rdx)) (.cmp .eq .W64 (.load 0 3072 8)
        (.reg .rdx))) = true := by
      simp only [SBool.eval, Sym.eval, hl, hrdx, cmp64]
      exact hs.1
    have e2 : SBool.eval E (.or (.cmp .ult .W64 (.bin .shl .W64 (.load 0 3072 8) (.lit 4)) (.reg .rcx))
        (.cmp .eq .W64 (.bin .shl .W64 (.load 0 3072 8) (.lit 4)) (.reg .rcx))) = true := by
      simp only [SBool.eval, Sym.eval, hl, hrcx, cmp64]
      exact hs.2.1
    rw [e1, e2] at hc1
    exact absurd hc1 (by decide)
  · ok_split w357a_ok with kp bx sp di r14 l59496 l59488 ww rg
    have hw : WS m 59488 16 st st1 :=
      ⟨((reg_of hm1 sp).trans (eval_ptr rfl 32)).trans hBG.symm, hm1.kept hwf,
        hm1.sameOutside_range hwf ww (r := 0) (sz := 87936) (lo := 59488) (hi := 59504) rfl (gN.mono (by decide))
          (by decide), hm1.df, by decide, by decide⟩
    have hr : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r15], st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr' => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl | rfl | rfl
      · exact (reg_of hm1 bx).trans ((eval_ptr rfl 3072).trans hrbx.symm)
      · exact reg_all hm1 kp (by simp)
      · exact reg_all hm1 kp (by simp)
      · exact reg_all hm1 kp (by simp)
    obtain ⟨v0, v1⟩ := vz E hz
    refine .done _ (toM368 hK hpre a hw hpc1 hr ((reg_of hm1 r14).trans hfw) ?_ ?_ ?_)
    · refine (reg_of hm1 di).trans ?_
      show BinOp.apply .shl .W64 (E.load 0 3072 8) (BitVec.ofNat 64 4) = _
      rw [hfw]
    · unfold fw
      rw [aG, hm1.word hwf (r := 0) (by rw [rg]; rfl) rfl (by decide), l59488]
      exact v0
    · unfold fw
      rw [aG, hm1.word hwf (r := 0) (by rw [rg]; rfl) rfl (by decide), l59496]
      exact v1

/-- **Cut 357 to 368 at turn 1.** -/
theorem s357b {C : Callees} {R : Rep C} {K k : Nat} (hp : Placed code k) (hK : 400 ≤ K) {m : MachineData}
    (hpre : Pre C R K m) {seg rl : List V} {st : MachineState} (a : L357 C R K k m seg rl 1 st) :
    Eventually stepX (M368 C R K k m seg rl 1) st := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have a1 := gm.al1
  have a2 := gm.al2
  have h0 := gm.h0
  have h8 := gm.h8
  have hga := gm.ga
  have bd := a.q.hk.bd
  obtain ⟨gM, gN, -⟩ := bd_stk hpre (by omega) bd (b := G m) (n := 87936) (by omega) (by omega)
  let E := Env.ofMachine st.data [(G m, 87936)] (fun _ => 0) (Host.addrOf (k + 368)).toBitVec
  have hwf : E.WF := by env_with [⟨gM, gN⟩] [hg, h0, h8, a1, a2]
  have hBG : B m = G m + BitVec.ofNat 64 32 := (below_add _ _).symm
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := bd.rsp.trans hBG
  have hrbx : st.data.regs.get64 .rbx = G m + BitVec.ofNat 64 3080 := a.rbx.trans (aG m _)
  have hm : Match E S357b st.data := by match_with using [S357b] [hrsp, hrbx] [hg, h0, h8, a1, a2, hga]
  have hld : ∀ o, o + 8 ≤ 87936 → E.load 0 o 8 = word st.data.dmem (G m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 0) rfl gM ho
  have hfw : E.load 0 3080 8 = fw m st.data.dmem (3040 + 8 * 1) := by
    rw [hld 3080 (by decide)]; unfold fw; rw [aG]
  have hl : E.load 0 3080 8 = BitVec.ofNat 64 (tl m 1) := hfw.trans a.t.l1
  have hs := szOk hpre (show 1 < 2 by decide)
  have hrcx : E.regs .rcx = 9223372036854775800#64 := a.rcx
  have hrdx : E.regs .rdx = 1152921504606846975#64 := a.rdx
  have hz : E.zmms .mm0 = 0#512 := a.mm0
  walk_keep hp w357b hwf a.pc hm as st1 hm1 hc1 hpc1
  · exfalso
    simp only [CondsOk, AllOf, and_true] at hc1
    rw [cond357] at hc1
    have e1 : SBool.eval E (.or (.cmp .ult .W64 (.load 0 3080 8) (.reg .rdx)) (.cmp .eq .W64 (.load 0 3080 8)
        (.reg .rdx))) = true := by
      simp only [SBool.eval, Sym.eval, hl, hrdx, cmp64]
      exact hs.1
    have e2 : SBool.eval E (.or (.cmp .ult .W64 (.bin .shl .W64 (.load 0 3080 8) (.lit 4)) (.reg .rcx))
        (.cmp .eq .W64 (.bin .shl .W64 (.load 0 3080 8) (.lit 4)) (.reg .rcx))) = true := by
      simp only [SBool.eval, Sym.eval, hl, hrcx, cmp64]
      exact hs.2.1
    rw [e1, e2] at hc1
    exact absurd hc1 (by decide)
  · ok_split w357b_ok with kp bx sp di r14 l59496 l59488 ww rg
    have hw : WS m 59488 16 st st1 :=
      ⟨((reg_of hm1 sp).trans (eval_ptr rfl 32)).trans hBG.symm, hm1.kept hwf,
        hm1.sameOutside_range hwf ww (r := 0) (sz := 87936) (lo := 59488) (hi := 59504) rfl (gN.mono (by decide))
          (by decide), hm1.df, by decide, by decide⟩
    have hr : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r15], st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr' => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl | rfl | rfl
      · exact (reg_of hm1 bx).trans ((eval_ptr rfl 3080).trans hrbx.symm)
      · exact reg_all hm1 kp (by simp)
      · exact reg_all hm1 kp (by simp)
      · exact reg_all hm1 kp (by simp)
    obtain ⟨v0, v1⟩ := vz E hz
    refine .done _ (toM368 hK hpre a hw hpc1 hr ((reg_of hm1 r14).trans hfw) ?_ ?_ ?_)
    · refine (reg_of hm1 di).trans ?_
      show BinOp.apply .shl .W64 (E.load 0 3080 8) (BitVec.ofNat 64 4) = _
      rw [hfw]
    · unfold fw
      rw [aG, hm1.word hwf (r := 0) (by rw [rg]; rfl) rfl (by decide), l59488]
      exact v0
    · unfold fw
      rw [aG, hm1.word hwf (r := 0) (by rw [rg]; rfl) rfl (by decide), l59496]
      exact v1

/-- **Cut 357 to 368.** -/
theorem s357 {C : Callees} {R : Rep C} {K k : Nat} (hp : Placed code k) (hK : 400 ≤ K) {m : MachineData}
    (hpre : Pre C R K m) {seg rl : List V} {i : Nat} {st : MachineState} (a : L357 C R K k m seg rl i st) :
    Eventually stepX (M368 C R K k m seg rl i) st := by
  have lt := a.t.lt
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · exact s357a hp hK hpre a
  · exact s357b hp hK hpre a

end

end

end X86.Pilot.WitPHead
