module

public import X86.Pilot.NC39BKit
public import X86.Pilot.NC39BW
public import X86.Pilot.NC39Iface

/-!
# `eq_sums`' fold block task: a fold index's end

The frame's registers after a walk (`rg_of`), the frame's match at a body cut (`match_SB`); a fold index's end: the
store after the last, else the next fold index's head (`e79Ok`).
-/

namespace X86.Pilot.NC39BE79

open X86.Sym X86.Cfg X86.Code.F.New_call_08289a04 X86.Pilot.NC39Walks X86.Pilot.NC39Model X86.Pilot.NC39BKit
open X86.Pilot.NC39BW X86.Alloc X86.AllocModel

@[expose] public section

variable [AllocModel]

omit [AllocModel] in
/-- The frame's registers after a walk from a point that had them. -/
theorem rg_of [Labels] {m d : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {S : SState} {st : MachineState} (hm : Match (Env.ofMachine d R vars ret) S st.data) (hr : R[0]? = some (G m, 336))
    (h : regsAre S ptrs = true) : Rg m st.data := by
  have hR : (Env.ofMachine d R vars ret).regions[0]? = some (G m, 336) := hr
  exact ⟨(hm.regs .rsp _ (regs_of h (by simp [ptrs]))).trans (eval_ptr hR 16),
    (hm.regs .r12 _ (regs_of h (by simp [ptrs]))).trans (eval_ptr hR 264),
    (hm.regs .r13 _ (regs_of h (by simp [ptrs]))).trans (eval_ptr hR 80)⟩

omit [AllocModel] in
/-- The frame's pointers at a body cut, as `init`'s known registers. -/
theorem ptrs_ok [Labels] {m : MachineData} {d : MachineData} {R : List (BitVec 64 × Nat)}
    (hr : R[0]? = some (G m, 336)) (hrg : Rg m d) :
    AllOf (fun p => d.regs.get64 p.1 = p.2.eval (Env.ofMachine d R (fun _ => 0) 0)) ptrs := by
  have hR : (Env.ofMachine d R (fun _ => 0) 0).regions[0]? = some (G m, 336) := hr
  exact ⟨hrg.r12.trans (eval_ptr hR 264).symm, hrg.r13.trans (eval_ptr hR 80).symm,
    hrg.rsp.trans (eval_ptr hR 16).symm, trivial⟩

variable [XHostV]

/-- **A fold index's end**: the store after the last fold index, else the next one's head. -/
theorem e79Ok {k : Nat} (hp : Placed code k) : NC39Iface.E79Ok k := by
  intro m hpre b i p st hE
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  have hRw := hE.rw
  have hBk := hRw.bk
  have hB := hBk.bs
  obtain ⟨hmG, hnG⟩ := mapG hpre hB.cf.kept
  let E := Env.ofMachine st.data [(G m, 336)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E S79 st.data := by
    have h0 : Match E (init [336] ptrs) st.data := match_ofMachine ⟨rfl, trivial⟩ (ptrs_ok rfl hBk.rg) trivial
      trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := G m) (n := 336) rfl]; omega_only [g3])
  have hld : ∀ o, o + 8 ≤ 336 → E.load 0 o 8 = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmG ho
  have hi2 := hE.i2
  have hhi : hiB m b < 2 ^ 64 := (hiBW m b).isLt
  have hcond : ∀ c : Bool, (SBool.cmp .eq .W64 (.load 0 168 8) (.load 0 160 8)).eval E = c →
      (c = true ↔ i + 1 = hiB m b) := by
    intro c hc
    simp only [SBool.eval, CmpOp.apply, low_W64] at hc
    rw [← hc, show (Sym.load 0 168 8).eval E = E.load 0 168 8 from rfl,
      show (Sym.load 0 160 8).eval E = E.load 0 160 8 from rfl, hld 168 (by decide), hld 160 (by decide),
      show word st.data.dmem (G m + BitVec.ofNat 64 168) = _ from hE.w168,
      show word st.data.dmem (G m + BitVec.ofNat 64 160) = _ from hRw.w160, beq_iff_eq]
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      rwa [ofNat_toNat_lt (by omega)] at this
    · intro h
      rw [h]
      exact (toN _).symm
  ok_split w79_0 with hpt hkp hrg hww hrr
  refine walk_then hp w79 hwf (by walk_ret) hE.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ ?_, trivial⟩
  · have he := (hcond _ hc1.1).mp rfl
    have hf := frL_walk (m := m) hm1 hwf hww rfl rfl
    refine ⟨.inl ?_, NC39Iface.Lv.all (live_frL hpre hf (by decide))⟩
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    refine ⟨hpc1, bk_keepF hpre hBk hf (by decide) (by decide) (by decide) hm1.df hk1 (rg_of hm1 rfl hpt),
      (word_keepL g4 hf (by decide) (by decide)).trans hRw.w112, ?_, ?_⟩
    · exact (hm1.regs .rsi _ (kp_of hkp (by simp))).trans hE.rsi
    · have hv := vi_keepF hpre hBk.acc.blk hE.vals hf (by decide)
      rw [he] at hv
      exact hv
  · have hne : i + 1 ≠ hiB m b := by
      have := hcond _ hc1.1
      simp only [Bool.false_eq_true, false_iff] at this
      exact this
    have hf := frL_walk (m := m) hm1 hwf hww rfl rfl
    refine ⟨.inr ?_, NC39Iface.Lv.all (live_frL hpre hf (by decide))⟩
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    refine ⟨hpc1, rw_keepF hpre hRw hf (by decide) (by decide) (by decide) (by decide) hm1.df hk1 (rg_of hm1 rfl hpt),
      by have := hE.i1; omega, by omega, ?_, ?_, ?_, vi_keepF hpre hBk.acc.blk hE.vals hf (by decide)⟩
    · rw [hm1.regs .rax _ (regs_of hrg (s := .load 0 168 8) (by simp))]
      exact (hld 168 (by decide)).trans hE.w168
    · exact (hm1.regs .rsi _ (kp_of hkp (by simp))).trans hE.rsi
    · exact (hm1.regs .r14 _ (kp_of hkp (by simp))).trans hE.r14

end

end X86.Pilot.NC39BE79
