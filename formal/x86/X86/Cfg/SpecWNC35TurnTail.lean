module

public import X86.Cfg.SpecWNC35Kit2
public import X86.Cfg.SpecWNC35Walks
public import X86.Cfg.SpecWNC35Div
public import X86.Pilot.NC35TurnTail
public import X86.Cfg.SpecWNC35BodyPre2
public import X86.Cfg.SpecWNC35BodyPre4
public import X86.Cfg.SpecWNC35BodyPre5
public import X86.Cfg.SpecWNC35BodyPre6
public import X86.Cfg.SpecWNC35BodyPre8
public import X86.Cfg.SpecWNC35BodyPre9
public import X86.Cfg.SpecWNC35BodyTask
import all X86.Pilot.NC35TurnWalks

/-!
# `Terms::project`'s pool task, every step's writes confined: `NC35TurnTail`

`tailOk` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC35TurnTail

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyWalks X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre2
open X86.Pilot.NC35TurnDefs X86.Pilot.NC35TurnKit X86.Pilot.NC35TurnWalks
open X86.Cfg

section
variable [AllocModel] [XHost]

/-- **The turn's end.** -/
theorem tailOkW {k : Nat} (hp : Placed code k) : TailOkW k := by
  intro m hpre hP t h d0 A st hA
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hT := hA.fd.tk
  have hB := hT.bd
  have hk := hB.cf.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  let E := Env.ofMachine st.data [(F m, 5920)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = F m + BitVec.ofNat 64 32 := by rw [rsp_fold, hB.rsp, f32]
  have hal : (F m).toNat % 2 ^ 5 = 0 := by omega_only [f0, g2, g3]
  have hm : Match E SF st.data := by match_with using [SF] [hrsp] [hal]
  have hld : ∀ o, o + 8 ≤ 5888 → E.load 0 (o + 32) 8 = fwd m st.data.dmem o := fun o ho => by
    unfold fwd; rw [load_eq (r := 0) rfl hmF (by omega_only [ho]), f_g]
  have l104 : E.load 0 104 8 = BitVec.ofNat 64 (bE m t) :=
    (hld 72 (by decide)).trans (hB.ws _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  have hbe : bE m t < 2 ^ 64 := by have := (nbW m).isLt; unfold bE; omega_only [this]
  have hlt := hT.hi
  have hlo := hT.lo
  have hr12 := hT.r12
  ok_split w592_ok with a12 a8 asp akp aww b12 bbx bsp bkp bww
  walk_openWX hp w592 hwf (allWithin_box w592 w592_w (r := 0) (lo := 0) (hi := 5920) rfl (by decide) (covF hpre)) hA.pc
      hm [hr12, l104] [hlt, hbe] as st1 hm1 hc1 hpc1
  · have hlt1 : h + 1 < bE m t := by leaf_only hc1 [hr12, l104] [hlt, hbe]
    have hf1 := frR hm1 hwf aww (r := 0) rfl (by decide)
    have hX : ∀ q : BitVec 64, (∃ p ∈ ([] : List (Nat × Nat × Nat)), (F m).toNat + p.2.1 ≤ q.toNat ∧
        q.toNat < (F m).toNat + p.2.2) → False := fun q ⟨p, hp, _⟩ => absurd hp (List.not_mem_nil)
    have hk1 := hm1.kept hwf
    have hB1 := bd_stk hpre hB hf1 (fun q h => (hX q h).elim) [] (fun q h => (hX q h).elim) (by decide +kernel) hk1
      hm1.df ((reg_of hm1 asp).trans ((eval_ptr rfl 32).trans (f32 m)))
      ((reg_all hm1 akp (q := .rbp) (.head _)).trans hB.rbp)
      ((reg_all hm1 akp (q := .r15) (.tail _ (.head _))).trans hB.r15)
    have h12 : st1.data.regs.get64 .r12 = BitVec.ofNat 64 (h + 1) := by
      rw [reg_of hm1 a12]
      show BinOp.apply .add .W64 (E.regs .r12) (BitVec.ofNat 64 1) = _
      rw [show E.regs .r12 = _ from hr12, addN]
    have h592 : fwd m st1.data.dmem 592 = 0 := by
      rw [fwd_keep hpre hf1 (lo := 592) (hi := 600) (by decide) (fun q h => (hX q h).elim) (Nat.le_refl _)
        (Nat.le_refl _)]
      exact hT.w592
    refine .done _ (.inl ⟨hpc1, hB1, by omega_only [hlo], hlt1, h12, ?_, ?_, h592, ?_, ?_⟩)
    · rw [reg_of hm1 a8]
      show (BinOp.apply .merge .W8 (E.regs .r8) (BitVec.ofNat 64 1)).getLsbD 0 = _
      rw [merge1_bit0]
      simp only [show bS m t < h + 1 by omega_only [hlo], decide_true]
    · rw [fwd_keep hpre hf1 (lo := 168) (hi := 176) (by decide) (fun q h => (hX q h).elim) (Nat.le_refl _)
        (Nat.le_refl _), hA.fd.w168]
      simp only [show bS m t < h + 1 by omega_only [hlo], ↓reduceIte]
      rfl
    · rw [← pr_all hlo]
      exact ps_stk hpre hB.k0 hB.heap hf1 (fun q h => (hX q h).elim) hA.ps
    · intro l hl x hx
      rw [← pr_all hlo, pr_last] at hl
      rw [fwd_keep hpre hf1 (lo := 600) (hi := 1112) (by decide) (fun q h => (hX q h).elim) (by omega_only [])
        (by omega_only [hx]), hA.fd.wl x hx, st1_last hl x hx]
  · have hge : bE m t ≤ h + 1 := by leaf_only hc1 [hr12, l104] [hlt, hbe]
    have hf1 := frR hm1 hwf bww (r := 0) rfl (by decide)
    have hk1 := hm1.kept hwf
    have hin : ∀ q : BitVec 64, (∃ p ∈ [(0, 624, 632)], (F m).toNat + p.2.1 ≤ q.toNat ∧
        q.toNat < (F m).toNat + p.2.2) → (F m).toNat + 624 ≤ q.toNat ∧ q.toNat < (F m).toNat + 632 :=
      fun q h => inLim (by decide) h
    have hB1 := bd_stk hpre hB hf1 (fun q h => by have := hin q h; omega_only [this, f1, f2]) [(592, 600)]
      (fun q h => .inl ⟨(592, 600), .head _, by have := hin q h; omega_only [this, f0, g3],
        by have := hin q h; omega_only [this, f0, g3]⟩) (by decide +kernel) hk1 hm1.df
      ((reg_of hm1 bsp).trans ((eval_ptr rfl 32).trans (f32 m)))
      ((reg_all hm1 bkp (q := .rbp) (.head _)).trans hB.rbp)
      ((reg_all hm1 bkp (q := .r15) (.tail _ (.head _))).trans hB.r15)
    refine .done _ (.inr ⟨hpc1, hB1, ?_, ?_, ?_, ?_⟩)
    · rw [reg_of hm1 bbx]
      show E.load 0 (16 + 32) 8 = _
      rw [hld 16 (by decide)]
      exact hB.cst.c16
    · rw [show bL m t = h + 1 - bS m t by unfold bL; omega_only [hge, hlt], ← pr_all hlo]
      exact ps_stk hpre hB.k0 hB.heap hf1 (fun q h => by have := hin q h; omega_only [this, f1, f2]) hA.ps
    · exact (reg_all hm1 bkp (q := .rdi) (.tail _ (.tail _ (.head _)))).trans hA.rdi
    · exact (reg_all hm1 bkp (q := .rsi) (.tail _ (.tail _ (.tail _ (.head _))))).trans hA.rsi

end

end X86.Pilot.NC35TurnTail

end
