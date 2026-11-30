module

public import X86.Cfg.SpecWNC35Kit2
public import X86.Cfg.SpecWNC35Walks
public import X86.Cfg.SpecWNC35Div
public import X86.Pilot.NC35TurnRingT537
public import X86.Cfg.SpecWNC35BodyPre2
public import X86.Cfg.SpecWNC35BodyPre4
public import X86.Cfg.SpecWNC35BodyPre5
public import X86.Cfg.SpecWNC35BodyPre6
public import X86.Cfg.SpecWNC35BodyPre8
public import X86.Cfg.SpecWNC35BodyPre9
public import X86.Cfg.SpecWNC35BodyTask
public import X86.Cfg.SpecWNC35TurnRingT471
import all X86.Pilot.NC35TurnRingTWF

/-!
# `Terms::project`'s pool task, every step's writes confined: `NC35TurnRingT537`

`step537` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC35TurnRingT537

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyWalks X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre2
open X86.Pilot.NC35TurnDefs X86.Pilot.NC35TurnKit X86.Pilot.NC35TurnRingTDefs X86.Pilot.NC35TurnRingTWF
open X86.Pilot.NC35TurnRingTFD X86.Pilot.NC35TurnRingT471
open X86.Cfg

section
variable [AllocModel] [XHost]

/-- **Into the fold** (537 to 542). -/
theorem step537W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hP : BP m) {t h : Nat}
    {d0 : DataMem} {A : Alc} {b : Nat} (st : MachineState) (hR : R537 k m t h d0 A b st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (L542 k m t h d0 A b 0) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hG := hR.rg
  have hF := hG.fx
  have hD := hF.fd hR.r12
  have hB := hF.bd
  have hk := hB.cf.kept
  have hb := hG.lt
  have hh := h_eh hP hb hF.hi
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨⟨m1, n1⟩, -, a01, -, -⟩ := ringRegions hpre hP hk hb hh
  let E := Env.ofMachine st.data [(F m, 5920), (rng m b, 88)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, ⟨m1, n1⟩, trivial⟩ (List.pairwise_pair.mpr a01)
  have hrsp : st.data.regs.get64 .rsp = F m + BitVec.ofNat 64 32 := by rw [rsp_fold, hB.rsp, f32]
  have hal : (F m).toNat % 2 ^ 5 = 0 := by omega_only [f0, g2, g3]
  have h14 : st.data.regs.get64 .r14 = rng m b + BitVec.ofNat 64 0 := by rw [BitVec.add_zero]; exact hR.r14
  have hm : Match E S537 st.data := by match_with using [S537] [hrsp, h14] [hal]
  have l116 : E.load 1 16 8 = BitVec.ofNat 64 (tbN m b) := by
    rw [load_eq (r := 1) rfl m1 (by decide), rng_w hpre hP hB hb (by decide)]
    exact toN _
  have l18 : E.load 1 8 8 = tbP m b := by
    rw [load_eq (r := 1) rfl m1 (by decide)]
    exact rng_w hpre hP hB hb (by decide)
  have h8 := hP.tb8 b hb
  ok_split w537_ok with aax acx adx asp akp aww arg
  walk_openWX hp w537 hwf (allWithin_box w537 w537_w (r := 0) (lo := 0) (hi := 5920) rfl (by decide) (covF hpre)) hR.pc
      hm [l116, h8] [] as st1 hm1 hc1 hpc1
  · exfalso
    have hc := hc1
    simp only [CondsOk, AllOf] at hc
    have h1 := hc.1
    rw [show (SBool.not (.cmp .eq .W64 (.load 1 16 8) (.lit 8))).eval E =
      !(CmpOp.apply .eq .W64 (E.load 1 16 8) (BitVec.ofNat 64 8)) from rfl, l116, h8, eqN] at h1
    simp at h1
  have hf1 := frR hm1 hwf aww (r := 0) rfl (by decide)
  have hX : ∀ q : BitVec 64, (∃ p ∈ ([] : List (Nat × Nat × Nat)), (F m).toNat + p.2.1 ≤ q.toNat ∧
      q.toNat < (F m).toNat + p.2.2) → False := fun q ⟨p, hp, _⟩ => absurd hp (List.not_mem_nil)
  have hkr : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => reg_all hm1 akp hq
  have hD1 := fd_stk hpre hD hf1 (fun q h => (hX q h).elim) [] (fun q h => (hX q h).elim) (by decide +kernel)
    (by decide +kernel) (hm1.kept hwf) hm1.df ((reg_of hm1 asp).trans ((eval_ptr rfl 32).trans (f32 m)))
    ((hkr .rbp (by simp)).trans hB.rbp) ((hkr .r15 (by simp)).trans hB.r15) ((hkr .r12 (by simp)).trans hR.r12)
  have hfw : ∀ o, o + 8 ≤ 5888 → fwd m st1.data.dmem o = fwd m st.data.dmem o := fun o ho =>
    fwd_keep hpre hf1 (lo := 0) (hi := 5888) (by decide) (fun q h => (hX q h).elim) (Nat.zero_le _) ho
  refine .done _ ⟨hpc1, ⟨Fd.fdR hD1, hb, (hkr .rbx (by simp)).trans hG.rbx, (hfw 96 (by decide)).trans hG.w96,
    (hfw 128 (by decide)).trans hG.w128, (hfw 176 (by decide)).trans hG.w176⟩, (hkr .r12 (by simp)).trans hR.r12,
    (hkr .r13 (by simp)).trans hR.r13, hR.nz, hR.untag,
    ps_stk hpre hB.k0 hB.heap hf1 (fun q h => (hX q h).elim) hR.ps, fun j hj n hn => ?_, by decide,
    (reg_of hm1 aax).trans l18, (reg_of hm1 acx).trans ((eval_ptr rfl 4800).trans (f_g m 4768)), reg_of hm1 adx,
    fun i' hi' => absurd hi' (Nat.not_lt_zero _)⟩
  rw [← hR.col j hj n hn]
  unfold VecBytes.memByte
  rw [hf1 _ fun hx => (hX _ hx).elim]

end

end X86.Pilot.NC35TurnRingT537

end
