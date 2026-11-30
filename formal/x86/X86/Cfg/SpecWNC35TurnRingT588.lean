module

public import X86.Cfg.SpecWNC35Kit2
public import X86.Cfg.SpecWNC35Walks
public import X86.Cfg.SpecWNC35Div
public import X86.Pilot.NC35TurnRingT588
public import X86.Cfg.SpecWNC35BodyPre2
public import X86.Cfg.SpecWNC35BodyPre4
public import X86.Cfg.SpecWNC35BodyPre5
public import X86.Cfg.SpecWNC35BodyPre6
public import X86.Cfg.SpecWNC35BodyPre8
public import X86.Cfg.SpecWNC35BodyPre9
public import X86.Cfg.SpecWNC35BodyTask
import all X86.Pilot.NC35TurnRingTW

/-!
# `Terms::project`'s pool task, every step's writes confined: `NC35TurnRingT588`

`step588` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC35TurnRingT588

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyWalks X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre2
open X86.Pilot.NC35TurnDefs X86.Pilot.NC35TurnKit X86.Pilot.NC35TurnWalks X86.Pilot.NC35TurnRingTDefs
open X86.Pilot.NC35TurnRingTW
open X86.Cfg

section
variable [AllocModel] [XHost]

/-- **The back edge.** -/
theorem step588W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {t h : Nat} {d0 : DataMem}
    {A : Alc} {b : Nat} (st : MachineState) (hR : R588 k m t h d0 A b st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => L471 k m t h d0 A (b + 1) st' ∨ A592 k m t h d0 A st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hG := hR.rg
  have hD := hG.fx.fd hR.r12
  have hB := hD.tk.bd
  have hk := hB.cf.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  let E := Env.ofMachine st.data [(F m, 5920)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = F m + BitVec.ofNat 64 32 := by rw [rsp_fold, hB.rsp, f32]
  have hal : (F m).toNat % 2 ^ 5 = 0 := by omega_only [f0, g2, g3]
  have hm : Match E S588 st.data := by match_with using [S588] [hrsp] [hal]
  have hlt := hG.lt
  have hrg64 : rgN m < 2 ^ 64 := (ew m (tmP m) 64).isLt
  have hbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 b := hG.rbx
  have hr8 : st.data.regs.get64 .r8 = BitVec.ofNat 64 (rgN m) := hR.r8.trans (toN _)
  ok_split w588_ok with abx asp akp avk aww
  have hf1 := fun st1 (hm1 : Match E w588.S0 st1) => frR hm1 hwf aww (r := 0) rfl (by decide)
  have hX : ∀ q : BitVec 64, (∃ p ∈ ([] : List (Nat × Nat × Nat)), (F m).toNat + p.2.1 ≤ q.toNat ∧
      q.toNat < (F m).toNat + p.2.2) → False := fun q ⟨p, hp, _⟩ => absurd hp (List.not_mem_nil)
  have hrbx : ∀ st1 : MachineData, Match E w588.S0 st1 → st1.regs.get64 .rbx = BitVec.ofNat 64 (b + 1) :=
    fun st1 hm1 => by rw [reg_of hm1 abx, eval_add_lit]; exact (congrArg (· + _) hbx).trans (BitVec.ofNat_add b 1).symm
  have hfd : ∀ st1 : MachineState, Match E w588.S0 st1.data → Fd m t h d0 A st1 := fun st1 hm1 =>
    fd_stk hpre hD (hf1 st1.data hm1) (fun q h => (hX q h).elim) [] (fun q h => (hX q h).elim) (by decide +kernel)
      (by decide +kernel) (hm1.kept hwf) hm1.df ((reg_of hm1 asp).trans ((eval_ptr rfl 32).trans (f32 m)))
      ((reg_all hm1 akp (q := .rbp) (.head _)).trans hB.rbp)
      ((reg_all hm1 akp (q := .r15) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))).trans hB.r15)
      ((reg_all hm1 akp (q := .r12) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))).trans hR.r12)
  have hps : ∀ st1 : MachineState, Match E w588.S0 st1.data → PsMem m t st1.data.dmem A (pr m t h (b + 1)) :=
    fun st1 hm1 => ps_stk hpre hB.k0 hB.heap (hf1 st1.data hm1) (fun q h => (hX q h).elim) hR.ps
  have hfw : ∀ st1 : MachineState, Match E w588.S0 st1.data → ∀ o, o + 8 ≤ 5888 →
      fwd m st1.data.dmem o = fwd m st.data.dmem o := fun st1 hm1 o ho =>
    fwd_keep hpre (hf1 st1.data hm1) (lo := 0) (hi := 5888) (by decide) (fun q h => (hX q h).elim)
      (Nat.zero_le _) ho
  walk_openWX hp w588 hwf (allWithin_box w588 w588_w (r := 0) (lo := 0) (hi := 5920) rfl (by decide) (covF hpre)) hR.pc
      hm [hbx, hr8] [hlt, hrg64] as st1 hm1 hc1 hpc1
  · have hne : b + 1 ≠ rgN m := by leaf_only hc1 [hbx, hr8] [hlt, hrg64]
    have hv : ∀ r ∈ [RegMm.mm4, .mm5, .mm6, .mm7], st1.data.zmms.get512 r = st.data.zmms.get512 r :=
      fun r hr => hm1.vregs r (.reg r) (beq_iff_eq.mp (List.all_eq_true.mp avk r hr))
    refine .done _ (.inl ⟨hpc1, hfd st1 hm1,
      vk_keep hR.vk hv (reg_all hm1 akp (q := .r11) (.tail _ (.tail _ (.tail _ (.head _))))),
      by omega_only [hlt, hne], hrbx st1.data hm1,
      (reg_all hm1 akp (q := .r8) (.tail _ (.head _))).trans hR.r8,
      (reg_all hm1 akp (q := .r9) (.tail _ (.tail _ (.head _)))).trans hR.r9,
      (reg_all hm1 akp (q := .rdi) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))).trans hR.rdi,
      (reg_all hm1 akp (q := .rsi)
        (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))).trans hR.rsi,
      (hfw st1 hm1 96 (by decide)).trans hG.w96, (hfw st1 hm1 128 (by decide)).trans hG.w128,
      (hfw st1 hm1 176 (by decide)).trans hG.w176,
      hps st1 hm1⟩)
  · have heq : b + 1 = rgN m := by leaf_only hc1 [hbx, hr8] [hlt, hrg64]
    refine .done _ (.inr ⟨hpc1, hfd st1 hm1,
      (reg_all hm1 akp (q := .rdi) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))).trans hR.rdi,
      (reg_all hm1 akp (q := .rsi)
        (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))).trans hR.rsi, ?_⟩)
    rw [← heq]
    exact hps st1 hm1

end

end X86.Pilot.NC35TurnRingT588

end
