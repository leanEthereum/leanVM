module

public import X86.Pilot.NewCall0SKit5
public import X86.Pilot.NewCall0SKit15
import all X86.Pilot.NewCall0W4
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `__aggregate_with`'s witness task (`New_call`): to the digits' pushes

`s1029`: from `digit_hints`' vector (22 entries) to the pushes' loop, its capacity at 24, R13 its pointer, R14 its
end.
-/

namespace X86.Pilot.NewCall0SSteps11

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model X86.Pilot.ADCallees
  X86.Pilot.PushKit X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XKit
  X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0SModel X86.Pilot.NewCall0SCuts X86.Pilot.NewCall0SComp
  X86.Pilot.NewCall0SKit X86.Pilot.NewCall0SKit4 X86.Pilot.NewCall0SKit5 X86.Pilot.NewCall0W4

@[expose] public section

variable [AllocModel] [XHost]

/-- **To the digits' pushes** (1029 to 1038). -/
theorem s1029 {k : Nat} (hp : Placed code k) : S1029 k := by
  intro m hpre _ i d0 l st hX
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  obtain ⟨hmR, -⟩ := mapR hpre hX.sh.sb.cf.kept
  have hlen : lenAt st.data.dmem (SP m + BitVec.ofNat 64 2240) = 22 := by
    have := congrArg List.length hX.v.2.1
    simpa [vecV, elV, digS] using this
  have hcap : 22 ≤ capAt st.data.dmem (SP m + BitVec.ofNat 64 2240) := hlen ▸ hX.v.1.le
  have e16 : R m + BitVec.ofNat 64 2272 = SP m + BitVec.ofNat 64 2240 + BitVec.ofNat 64 16 := by
    rw [sp_r, BitVec.add_assoc, ← BitVec.ofNat_add]
  have e8 : R m + BitVec.ofNat 64 2264 = SP m + BitVec.ofNat 64 2240 + BitVec.ofNat 64 8 := by
    rw [sp_r, BitVec.add_assoc, ← BitVec.ofNat_add]
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1063)).toBitVec
  have hwf : E.WF := env0 hpre hX.sh.sb.cf.kept _
  have hm : Match E S1029 st.data := by
    have h0 : Match E (init [3392] [(.r12, .ptr 0 1232), (.r13, .ptr 0 1247), (.r14, .ptr 0 2256),
        (.r15, .ptr 0 192), (.rbx, .ptr 0 2256), (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨(hX.pr.r12.trans (sp_r m 1216)).trans (eval_ptr rfl 1232).symm,
        (hX.pr.r13.trans (sp_r m 1231)).trans (eval_ptr rfl 1247).symm,
        (hX.pr.r14.trans (sp_r m 2240)).trans (eval_ptr rfl 2256).symm,
        (hX.pr.r15.trans (sp_r m 176)).trans (eval_ptr rfl 192).symm,
        (hX.rbx.trans (sp_r m 2240)).trans (eval_ptr rfl 2256).symm,
        hX.sh.sb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  have hl8 : E.load 0 2272 8 = BitVec.ofNat 64 22 := by
    rw [load_eq (r := 0) rfl hmR (by decide), e16]
    exact (toN _).trans (congrArg (BitVec.ofNat 64) hlen)
  have hp8 : E.load 0 2264 8 = ptrAt st.data.dmem (SP m + BitVec.ofNat 64 2240) := by
    rw [load_eq (r := 0) rfl hmR (by decide), e8]
    rfl
  have hc8 : E.load 0 2256 8 = word st.data.dmem (SP m + BitVec.ofNat 64 2240) := by
    rw [load_eq (r := 0) rfl hmR (by decide), ← sp_r m 2240]
  ok_split w1029_ok with kp0 ax0 bx0 sp0 r120 r130 r140 r150 l400 ww0 rg0 kp1 ax1 bx1 di1 sp1 r121 r131 r141 r151 ra1
    l401 ww1 rg1 kp ax bx sp r12 r13 r14 r15 l40 ww rg
  walk_open hp w1029 hwf hX.pc hm [hl8] [] as st1 hm1 hc1 hpc1
  have hf1 : SameOutside st.data.dmem st1.data.dmem (WY m [(0, 40, 48)]) := frR hm1 hwf ww (r := 0) rfl (by decide)
  have hk1 := hm1.kept hwf
  have hsp : rspOf st1.data = SP m := (reg_of hm1 sp).trans (eval_ptr rfl 16)
  have hp13 : st1.data.regs.get64 .r13 = ptrAt st.data.dmem (SP m + BitVec.ofNat 64 2240) := (reg_of hm1 r13).trans hp8
  have hw24 : word st1.data.dmem (SP m + BitVec.ofNat 64 24) = word st.data.dmem (SP m + BitVec.ofNat 64 2240) := by
    rw [sp_r, hm1.word hwf (r := 0) (o := 40) (sz := 3392) (by rw [rg]; rfl) rfl (by decide), l40]
    exact hc8
  have hFB := hX.v.2.2 (by omega)
  refine .done _ ⟨hpc1, sh_walk hpre hX.sh hm1 hwf ww (by decide) hsp,
    ⟨pk_walk hpre hf1 (by decide) hX.pk (reg_all hm1 kp (q := .rbp) (by simp)), by decide,
      by rw [hw24]; exact hcap, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hp13, elV_walk hpre hX.sh.sb hf1 (by decide) hFB (by omega), ← hX.v.2.1, vecV, hlen]
  · rw [hp13, hw24]
    exact fb_walk hpre hf1 (by decide) hk1 hFB
  · rw [reg_of hm1 r14, hp13]
    show BinOp.apply .add .W64 (E.load 0 2264 8) (BinOp.apply .shl .W64 (E.load 0 2272 8) (BitVec.ofNat 64 4)) = _
    rw [hp8, hl8, show BinOp.apply .shl .W64 (BitVec.ofNat 64 22) (BitVec.ofNat 64 4) = BitVec.ofNat 64 352 by decide,
      add_r]
  · rw [reg_of hm1 bx, hp13]
    show E.load 0 2264 8 = _
    rw [hp8, Nat.mul_zero, BitVec.add_zero]
  · intro x hx hx0
    rw [NewCall0SKit15.blks_walk hpre hX.sh.sb hX.sh.h hf1 (by decide) (live_walk hpre hf1 (by decide))] at hx
    rw [hp13, hw24]
    have hc0 : capAt st.data.dmem (SP m + BitVec.ofNat 64 2240) ≠ 0 := by omega
    exact hX.dsep x hx hx0 hc0

end

end X86.Pilot.NewCall0SSteps11
