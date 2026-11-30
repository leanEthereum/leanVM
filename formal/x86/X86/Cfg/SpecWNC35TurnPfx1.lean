module

public import X86.Cfg.SpecWNC35Kit2
public import X86.Cfg.SpecWNC35Walks
public import X86.Cfg.SpecWNC35Div
public import X86.Pilot.NC35TurnPfx1
public import X86.Cfg.SpecWNC35BodyPre2
public import X86.Cfg.SpecWNC35BodyPre4
public import X86.Cfg.SpecWNC35BodyPre5
public import X86.Cfg.SpecWNC35BodyPre6
public import X86.Cfg.SpecWNC35BodyPre8
public import X86.Cfg.SpecWNC35BodyPre9
public import X86.Cfg.SpecWNC35BodyTask
import all X86.Pilot.NC35TurnWalks

/-!
# `Terms::project`'s pool task, every step's writes confined: `NC35TurnPfx1`

`step234` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC35TurnPfx1

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyWalks X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre2
open X86.Pilot.NC35TurnDefs X86.Pilot.NC35TurnKit X86.Pilot.NC35TurnWalks
open X86.Cfg

section
variable [AllocModel] [XHost]

/-- **From the block built.** -/
theorem step234W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {t h : Nat} {d0 : DataMem}
    {A : Alc} (st : MachineState) (hA : B234 k m t h d0 A st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => L238 k m t h d0 A 0 st' ∨ N251 k m t h d0 A st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hT := hA.tk
  have hB := hT.bd
  have hk := hB.cf.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  let E := Env.ofMachine st.data [(F m, 5920)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = F m + BitVec.ofNat 64 32 := by rw [rsp_fold, hB.rsp, f32]
  have hal : (F m).toNat % 2 ^ 5 = 0 := by omega_only [f0, g2, g3]
  have hm : Match E SF st.data := by match_with using [SF] [hrsp] [hal]
  have hcnd : CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (E.load 0 288 1) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) =
      !decide (bS m t < h) := by
    rw [load_eqN (r := 0) rfl hmF (by decide), show F m + BitVec.ofNat 64 288 = G m + BitVec.ofNat 64 256 from
      f_g m 256, hA.w256]
    by_cases hb : bS m t < h <;> simp only [hb, ↓reduceIte, decide_true, decide_false] <;> decide
  ok_split w234_ok with asp akp aww bcx bsp bkp bww
  walk_openWX hp w234 hwf (allWithin_box w234 w234_w (r := 0) (lo := 0) (hi := 5920) rfl (by decide) (covF hpre)) hA.pc
      hm [hcnd] [] as st1 hm1 hc1 hpc1
  all_goals have hk1 := hm1.kept hwf
  · have hb : ¬bS m t < h := by leaf_only hc1 [hcnd] []
    have hf1 := frR hm1 hwf aww (r := 0) rfl (by decide)
    have hX : ∀ q : BitVec 64, (∃ p ∈ ([] : List (Nat × Nat × Nat)), (F m).toNat + p.2.1 ≤ q.toNat ∧
        q.toNat < (F m).toNat + p.2.2) → False := fun q ⟨p, hp, _⟩ => absurd hp (List.not_mem_nil)
    refine .done _ (.inr ⟨hpc1, tk_stk hpre hT hf1 (fun q h => (hX q h).elim) [] (fun q h => (hX q h).elim)
      (by decide +kernel) hk1 hm1.df ((reg_of hm1 asp).trans ((eval_ptr rfl 32).trans (f32 m)))
      ((reg_all hm1 akp (q := .rbp) (.head _)).trans hB.rbp)
      ((reg_all hm1 akp (q := .r15) (.tail _ (.tail _ (.head _)))).trans hB.r15)
      ((reg_all hm1 akp (q := .r12) (.tail _ (.head _))).trans hT.r12) (fun q h => (hX q h).elim),
      sm_false0 hT.lo hb, fun x hx => ?_, ps_stk hpre hB.k0 hB.heap hf1 (fun q h => (hX q h).elim) hA.ps⟩)
    rw [fwd_keep hpre hf1 (lo := 1184) (hi := 1696) (by decide) (fun q h => (hX q h).elim) (by omega_only [])
      (by omega_only [hx])]
    exact hA.wd x hx
  · have hb : bS m t < h := by leaf_only hc1 [hcnd] []
    have hf1 := frR hm1 hwf bww (r := 0) rfl (by decide)
    have hX : ∀ q : BitVec 64, (∃ p ∈ ([] : List (Nat × Nat × Nat)), (F m).toNat + p.2.1 ≤ q.toNat ∧
        q.toNat < (F m).toNat + p.2.2) → False := fun q ⟨p, hp, _⟩ => absurd hp (List.not_mem_nil)
    have kp : ∀ o, o + 8 ≤ 5888 → fwd m st1.data.dmem o = fwd m st.data.dmem o := fun o ho =>
      fwd_keep hpre hf1 (lo := 0) (hi := 5888) (by decide) (fun q h => (hX q h).elim) (Nat.zero_le _) ho
    refine .done _ (.inl ⟨hpc1, tk_stk hpre hT hf1 (fun q h => (hX q h).elim) [] (fun q h => (hX q h).elim)
      (by decide +kernel) hk1 hm1.df ((reg_of hm1 bsp).trans ((eval_ptr rfl 32).trans (f32 m)))
      ((reg_all hm1 bkp (q := .rbp) (.head _)).trans hB.rbp)
      ((reg_all hm1 bkp (q := .r15) (.tail _ (.tail _ (.head _)))).trans hB.r15)
      ((reg_all hm1 bkp (q := .r12) (.tail _ (.head _))).trans hT.r12) (fun q h => (hX q h).elim),
      hb, by decide, by rw [reg_of hm1 bcx]; rfl, ?_, fun x hx => ?_,
      ps_stk hpre hB.k0 hB.heap hf1 (fun q h => (hX q h).elim) hA.ps, fun l hl x hx => ?_,
      fun x hx => absurd hx (Nat.not_lt_zero _)⟩)
    · rw [kp 168 (by decide), hA.w168]; simp only [hb, ↓reduceIte]; rfl
    · rw [kp _ (by omega_only [hx])]; exact hA.wd x hx
    · rw [kp _ (by omega_only [hx])]; exact hA.last l hl x hx

end

end X86.Pilot.NC35TurnPfx1

end
