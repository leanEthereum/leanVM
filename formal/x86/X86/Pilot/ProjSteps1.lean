module

public import X86.Pilot.ProjEntry
public import X86.Pilot.ProjKit
public meta import X86.Code.F.Project
public meta import X86.Sym

/-!
# `Terms::project`: between the divisions

`w26`: `ceil(128 / max(n s, 1))` (nonzero: its trap never runs), the result's pointer stored, to the division at 34
(`step26`). `w35`: `per = ceil(n_blocks / ..)` (nonzero), stored, to the division at 43 (`step35`). Shared: what a walk
writing a part of the frame keeps (`fx_walk`), a `div_ceil` trap refuted (`trapRef`).
-/

namespace X86.Pilot.Proj

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Project
open X86.Pilot.ProjWalks

@[expose] public section

theorem trapRef [Labels] {E : Env} {s : Sym} {n : Nat} (hs : s.eval E = BitVec.ofNat 64 n) (h0 : 0 < n)
    (h64 : n < 2 ^ 64) (hc : CmpOp.apply .eq .W64 (s.eval E) (BitVec.ofNat 64 0) = true) : False := by
  rw [hs, eqN, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64] at hc
  simp only [Nat.zero_mod, decide_eq_true_eq] at hc
  omega

section
variable [AllocModel] [XHost]

/-- No byte of the registry is the stack's. -/
theorem notK {D : Nat} {X : PIx} {m : MachineData} (h : Pre D X m) {i : Nat} (hi : i < size) :
    ¬InRange (K D X m) (Z D X) (base + BitVec.ofNat 64 i) := by
  have hA : Apart (K D X m) (Z D X) base size := by
    have := h.wG
    unfold Apart at *
    omega
  exact not_inRange_of_apart hA.symm base_nw (h.wNw.mono (by omega)) hi

/-- **A walk writing a part of the frame below the return address**: the frame and the registry carried. -/
theorem fx_walk {D : Nat} {X : PIx} {m : MachineData} (h : Pre D X m) {lo hi : Nat} (hh : hi ≤ 160)
    {d d' : DataMem} (hf0 : SameOutside m.dmem d (Fr D X m))
    (hl0 : ∀ p, (m.dmem.get? p).isSome → live d p = live m.dmem p)
    (hw : SameOutside d d' (InRange (B m + BitVec.ofNat 64 lo) (hi - lo))) :
    SameOutside m.dmem d' (Fr D X m) ∧ ∀ p, (m.dmem.get? p).isSome → live d' p = live m.dmem p := by
  refine ⟨(hf0.trans hw).mono fun q hq => hq.elim id fun h' => .inl (inK0 h hh h'), fun p hp => ?_⟩
  rw [live_eq hw (fun i hi hx => notK h hi (inK0 h hh hx)) p]
  exact hl0 p hp

/-- **From the first division to the second.** -/
theorem step26 {D k : Nat} {X : PIx} (hp : Placed code k) {m : MachineData} (h : Pre D X m) {st : MachineState}
    (hq : Dq D k X m (ws0 m) 25 128 (max (nSeq m) 1) st) :
    Eventually stepX (Dv D k X m (ws1 m) 34 (nB m) (tpb m)) st := by
  obtain ⟨b0m, b0n, -, -, -⟩ := reg0 h
  have hk := hq.fx.cf.kept
  let E := Env.ofMachine st.data [(B m, 168)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨b0m.of_kept hk, b0n⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = B m + BitVec.ofNat 64 8 := hq.fx.rsp
  have hm : Match E S26 st.data := by match_with using [S26] [hrsp] []
  have hcd : cdS.eval E = BitVec.ofNat 64 (tpb m) := cdS_eval (a := 128) (by decide) hq.b0 hq.rax hq.rdx
  have t0 := tpb_pos m
  have t1 := tpb_le m
  ok_split s26_ok with c_cs c_k c_ax c_cx c_dx c_sp c_sy c_ww c_rg
  walk_open hp w26 hwf hq.pc hm [] [] as st1 hm1 hc1 hpc1
  · exact (trapRef hcd t0 (by omega) hc1.1).elim
  · have hww : SameOutside st.data.dmem st1.data.dmem (InRange (B m + BitVec.ofNat 64 16) (24 - 16)) :=
      hm1.sameOutside_range hwf c_ww (r := 0) (sz := 168) (lo := 16) (hi := 24) rfl (b0n.mono (by decide))
        (by decide)
    obtain ⟨hf1, hl1⟩ := fx_walk h (by decide) hq.fx.f hq.fx.lv hww
    have hcf := hq.fx.cf.walk hm1 hwf c_ww (r := 0) (sz := 168) rfl rfl fun q hq hne => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      subst hq
      exact absurd rfl hne
    have hW := words_walk hm1 hwf (r := 0) (sz' := 168) (by rw [c_rg]; rfl) rfl c_sy
    refine .done _ ⟨hpc1, ⟨(reg_of hm1 c_sp).trans (eval_ptr rfl 8), ⟨fun w hw => ?_, hcf.df, hcf.kept⟩, hf1, hl1⟩,
      ⟨(reg_cs hm1 c_cs rfl).trans hq.rg.rbx, (reg_cs hm1 c_cs rfl).trans hq.rg.rbp,
        (reg_cs hm1 c_cs rfl).trans hq.rg.r13, (reg_all hm1 c_k (by simp)).trans hq.rg.r8,
        (reg_all hm1 c_k (by simp)).trans hq.rg.rsi, (reg_all hm1 c_k (by simp)).trans hq.rg.rdi⟩,
      (reg_of hm1 c_ax).trans hq.rg.rsi, (reg_of hm1 c_cx).trans hcd, reg_of hm1 c_dx, nB_lt m, t0, by omega⟩
    rcases List.mem_cons.mp hw with rfl | hw
    · exact (hW _ List.mem_cons_self).trans hq.rg.rdi
    · exact hcf.words w hw

/-- **From the second division to the third.** -/
theorem step35 {D k : Nat} {X : PIx} (hp : Placed code k) {m : MachineData} (h : Pre D X m) {st : MachineState}
    (hq : Dq D k X m (ws1 m) 34 (nB m) (tpb m) st) :
    Eventually stepX (Dv D k X m (ws2 m) 43 (nB m) (per m)) st := by
  obtain ⟨b0m, b0n, -, -, -⟩ := reg0 h
  have hk := hq.fx.cf.kept
  let E := Env.ofMachine st.data [(B m, 168)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨b0m.of_kept hk, b0n⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = B m + BitVec.ofNat 64 8 := hq.fx.rsp
  have hm : Match E S35 st.data := by match_with using [S35] [hrsp] []
  have hcd : cdS.eval E = BitVec.ofNat 64 (per m) := cdS_eval (nB_lt m) hq.b0 hq.rax hq.rdx
  have t0 := per_pos m
  have t1 := per_le m
  have t2 := nB_lt m
  ok_split s35_ok with c_cs c_k c_ax c_cx c_dx c_sp c_sy c_ww c_rg
  walk_open hp w35 hwf hq.pc hm [] [] as st1 hm1 hc1 hpc1
  · exact (trapRef hcd t0 (by omega) hc1.1).elim
  · have hww : SameOutside st.data.dmem st1.data.dmem (InRange (B m + BitVec.ofNat 64 48) (56 - 48)) :=
      hm1.sameOutside_range hwf c_ww (r := 0) (sz := 168) (lo := 48) (hi := 56) rfl (b0n.mono (by decide))
        (by decide)
    obtain ⟨hf1, hl1⟩ := fx_walk h (by decide) hq.fx.f hq.fx.lv hww
    have hcf := hq.fx.cf.walk hm1 hwf c_ww (r := 0) (sz := 168) rfl rfl fun q hq hne => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      subst hq
      exact absurd rfl hne
    have hW := words_walk hm1 hwf (r := 0) (sz' := 168) (by rw [c_rg]; rfl) rfl c_sy
    refine .done _ ⟨hpc1, ⟨(reg_of hm1 c_sp).trans (eval_ptr rfl 8), ⟨fun w hw => ?_, hcf.df, hcf.kept⟩, hf1, hl1⟩,
      ⟨(reg_cs hm1 c_cs rfl).trans hq.rg.rbx, (reg_cs hm1 c_cs rfl).trans hq.rg.rbp,
        (reg_cs hm1 c_cs rfl).trans hq.rg.r13, (reg_all hm1 c_k (by simp)).trans hq.rg.r8,
        (reg_all hm1 c_k (by simp)).trans hq.rg.rsi, (reg_all hm1 c_k (by simp)).trans hq.rg.rdi⟩,
      (reg_of hm1 c_ax).trans hq.rg.rsi, (reg_of hm1 c_cx).trans hcd, reg_of hm1 c_dx, t2, t0, by omega⟩
    rcases List.mem_cons.mp hw with rfl | hw
    · exact (hW _ List.mem_cons_self).trans hcd
    · exact hcf.words w hw

end

end

end X86.Pilot.Proj
