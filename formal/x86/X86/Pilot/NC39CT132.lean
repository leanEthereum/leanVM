module

public import X86.Pilot.NC39CKit
public import X86.Pilot.NC39CVals
public import X86.Pilot.NC39Iface

/-!
# `eq_sums`' fold block task: a column's test

Past the last column (`t = nz`), the fold index's end (79, the last row) or the next row's head (109); else the
column's turn (135). The walk writes nothing (`t132Ok`).
-/

namespace X86.Pilot.NC39CT132

open X86.Sym X86.Cfg X86.Code.F.New_call_08289a04 X86.Pilot.NC39Walks X86.Pilot.NC39CWalks X86.Pilot.NC39Model
open X86.Pilot.NC39CKit X86.Pilot.NC39CVals X86.Alloc X86.AllocModel

@[expose] public section

variable [AllocModel] [XHostV]

/-- A column point through a walk that keeps its registers and writes nothing. -/
theorem tc_keep {m : MachineData} {b i h t : Nat} {p : BitVec 64} {d d' : MachineData} (hT : Tc m b i h t p d)
    (hd : d'.dmem = d.dmem) (hdf : d'.df = d.df) (hrg : Rg m d')
    (hr : ∀ q ∈ kp132, d'.regs.get64 q = d.regs.get64 q) : Tc m b i h t p d' :=
  ⟨hc_eqd hT.hc hd hdf hrg, (fwd_eqd hd _).trans hT.w216, (hr .rdi (by simp [kp132])).trans hT.rdi,
    (hr .rbp (by simp [kp132])).trans hT.rbp, (hr .r8 (by simp [kp132])).trans hT.r8,
    (hr .r9 (by simp [kp132])).trans hT.r9, (hr .r10 (by simp [kp132])).trans hT.r10,
    (hr .r11 (by simp [kp132])).trans hT.r11, (hr .rsi (by simp [kp132])).trans hT.rsi,
    (hr .r14 (by simp [kp132])).trans hT.r14, (hr .rbx (by simp [kp132])).trans hT.rbx, hd ▸ hT.vals⟩

omit [AllocModel] [XHostV] in
theorem nz_lt (m : MachineData) : nz m < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (colLW m).isLt

/-- **A column's test**. -/
theorem t132Ok {k : Nat} (hp : Placed code k) : NC39Iface.T132Ok k := by
  intro m hpre b i h t p st hT
  have hc := hT.tc.hc
  obtain ⟨hmG, hnG⟩ := mapG hpre hc.rw.bk.bs.cf.kept
  let E := Env.ofMachine st.data [(G m, 336)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E S132 st.data := by
    have h0 : Match E (init [336] ptrs) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hc.rw.bk.rg.r12.trans (eval_ptr rfl 264).symm,
        hc.rw.bk.rg.r13.trans (eval_ptr rfl 80).symm, hc.rw.bk.rg.rsp.trans (eval_ptr rfl 16).symm, trivial⟩
        trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := G m) (n := 336) rfl]; exact (gp hpre).2.2.1)
  have hnz := nz_lt m
  have ht2 := hT.t2
  have hh1 : h1 m i < 2 ^ 64 := (h1W m i).isLt
  have hlt := hc.hlt
  have hge := hc.hge
  have heq : ∀ c : Bool, (SBool.cmp .eq .W64 (.reg .rdx) (.reg .rbx)).eval E = c → (c = true ↔ t = nz m) := by
    intro c hc'
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval] at hc'
    rw [show E.regs .rdx = _ from hT.rdx, show E.regs .rbx = _ from hT.tc.rbx] at hc'
    rw [← hc', beq_iff_eq]
    constructor
    · intro e
      have := congrArg BitVec.toNat e
      rw [ofNat_toNat_lt hnz, ofNat_toNat_lt (by omega)] at this
      omega
    · intro e; rw [e]
  have hult : ∀ c : Bool, (SBool.not (SBool.cmp .ult .W64 (.reg .rdi) (.load 0 208 8))).eval E = c →
      (c = true ↔ h1 m i ≤ h + 1) := by
    intro c hc'
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval] at hc'
    rw [show E.regs .rdi = _ from hT.tc.rdi, show E.load 0 208 8 = _ from
      (load_eq (r := 0) rfl hmG (by decide)).trans hc.w208] at hc'
    rw [← hc']
    simp only [BitVec.ult, ofNat_toNat_lt (show h + 1 < 2 ^ 64 by omega), Bool.not_eq_true', decide_eq_false_iff_not]
    unfold h1
    omega
  ok_split w132_0 with hkp0 hpt0 hmem0 hrr0
  ok_split w132_1 with hkp1 hpt1 hmem1 hrr1
  have after : ∀ {S : SState} (st1 : MachineState), Match E S st1.data → kp S kp132 = true →
      regsAre S ptrs = true → S.mem = [] → Tc m b i h t p st1.data ∧ st1.data.dmem = st.data.dmem ∧
        ∀ q ∈ kp132, st1.data.regs.get64 q = st.data.regs.get64 q := by
    intro S st1 hm1 hkp hpt hmem
    have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf hmem
    have hr : ∀ q ∈ kp132, st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq => hm1.regs q _ (kp_of hkp hq)
    exact ⟨tc_keep hT.tc hd hm1.df (rg_of hm1 rfl hpt) hr, hd, hr⟩
  refine walk_then hp w132 hwf (by walk_ret) hT.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ ?_, fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ ?_, trivial⟩
  · have hte := (heq _ hc1.2.1).mp rfl
    have he := (hult _ hc1.1).mp rfl
    obtain ⟨hT1, hd1, -⟩ := after st1 hm1 hkp0 hpt0 hmem0
    refine ⟨.inl ?_, fun q _ => by rw [hd1]⟩
    subst hte
    exact ⟨hpc1, hT1.hc.rw, hc.i1, hc.i2, hT1.hc.w168, hT1.rsi, hT1.r14,
      vt_end hT1.vals hc.hge (by omega) hc.i1⟩
  · have hte := (heq _ hc1.2.1).mp rfl
    have hne : ¬h1 m i ≤ h + 1 := fun h' => absurd ((hult _ hc1.1).mpr h') (by decide)
    obtain ⟨hT1, hd1, -⟩ := after st1 hm1 hkp0 hpt0 hmem0
    refine ⟨.inr (.inl ?_), fun q _ => by rw [hd1]⟩
    subst hte
    exact ⟨hpc1, { hT1.hc with hge := by omega, hlt := by omega }, hT1.rdi, hT1.r8, hT1.rsi, hT1.r14,
      vt_next hT1.vals hc.hge⟩
  · have hne : t ≠ nz m := fun h' => absurd ((heq _ hc1.1).mpr h') (by decide)
    obtain ⟨hT1, hd1, hr⟩ := after st1 hm1 hkp1 hpt1 hmem1
    refine ⟨.inr (.inr ?_), fun q _ => by rw [hd1]⟩
    exact ⟨hpc1, hT1, by omega, (hr .rdx (by simp [kp132])).trans hT.rdx,
      (hr .rax (by simp [kp132])).trans hT.rax⟩

end

end X86.Pilot.NC39CT132
