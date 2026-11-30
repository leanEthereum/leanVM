module

public import X86.Cfg.SpecWNC35Kit2
public import X86.Cfg.SpecWNC35Walks
public import X86.Cfg.SpecWNC35Div
public import X86.Pilot.NC35TurnRingT578
public import X86.Cfg.SpecWNC35BodyPre2
public import X86.Cfg.SpecWNC35BodyPre4
public import X86.Cfg.SpecWNC35BodyPre5
public import X86.Cfg.SpecWNC35BodyPre6
public import X86.Cfg.SpecWNC35BodyPre8
public import X86.Cfg.SpecWNC35BodyPre9
public import X86.Cfg.SpecWNC35BodyTask
public import X86.Cfg.SpecWNC35TurnRingTT
import all X86.Pilot.NC35TurnRingTW6

/-!
# `Terms::project`'s pool task, every step's writes confined: `NC35TurnRingT578`

`step578` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC35TurnRingT578

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyWalks X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre2
open X86.Pilot.NC35TurnDefs X86.Pilot.NC35TurnKit X86.Pilot.NC35TurnWalks X86.Pilot.NC35TurnConst
open X86.Pilot.NC35TurnRingTDefs X86.Pilot.NC35TurnRingTW6 X86.Pilot.NC35TurnRingTT
open X86.Cfg

section
variable [AllocModel] [XHost]

/-- **The registers reloaded** (578 to 588). -/
theorem step578W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hP : BP m) {t h : Nat}
    {d0 : DataMem} {A : Alc} {b : Nat} (st : MachineState) (hR : R578 k m t h d0 A b st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (R588 k m t h d0 A b) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hG := hR.rg
  have hB := hG.fx.bd
  have hk := hB.cf.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hm1, hn1⟩ := ro_map hP (o := .k4) trivial hk
  obtain ⟨hm2, hn2⟩ := ro_map hP (o := .k5) trivial hk
  obtain ⟨hm3, hn3⟩ := ro_map hP (o := .k6) trivial hk
  obtain ⟨hm4, hn4⟩ := ro_map hP (o := .k7) trivial hk
  have z1 := (hP.ro .k4 trivial).2.2.1
  have z2 := (hP.ro .k5 trivial).2.2.1
  have z3 := (hP.ro .k6 trivial).2.2.1
  have z4 := (hP.ro .k7 trivial).2.2.1
  dsimp only [oAt] at z1 z2 z3 z4
  unfold Apart at z1 z2 z3 z4
  have a12 := hP.ap .k4 .k5 trivial trivial (by decide)
  have a13 := hP.ap .k4 .k6 trivial trivial (by decide)
  have a14 := hP.ap .k4 .k7 trivial trivial (by decide)
  have a23 := hP.ap .k5 .k6 trivial trivial (by decide)
  have a24 := hP.ap .k5 .k7 trivial trivial (by decide)
  have a34 := hP.ap .k6 .k7 trivial trivial (by decide)
  dsimp only [oAt] at a12 a13 a14 a23 a24 a34 hm1 hn1 hm2 hn2 hm3 hn3 hm4 hn4
  let E := Env.ofMachine st.data [(F m, 5920), ((Labels.label k4L).toBitVec, 16), ((Labels.label k5L).toBitVec, 16),
    ((Labels.label k6L).toBitVec, 8), ((Labels.label k7L).toBitVec, 8)] (fun _ => 0) 0
  have hwf : E.WF := by
    refine Env.wf_of ⟨⟨hmF, hnF⟩, ⟨hm1, hn1⟩, ⟨hm2, hn2⟩, ⟨hm3, hn3⟩, ⟨hm4, hn4⟩, trivial⟩
      (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons (fun _ h => absurd h List.not_mem_nil) .nil)))))
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · unfold Apart; omega_only [z1, f1, f2, g0, g1]
      · unfold Apart; omega_only [z2, f1, f2, g0, g1]
      · unfold Apart; omega_only [z3, f1, f2, g0, g1]
      · unfold Apart; omega_only [z4, f1, f2, g0, g1]
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact a12
      · exact a13
      · exact a14
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact a23
      · exact a24
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl
      exact a34
  have hrsp : st.data.regs.get64 .rsp = F m + BitVec.ofNat 64 32 := by rw [rsp_fold, hB.rsp, f32]
  have hal : (F m).toNat % 2 ^ 5 = 0 := by omega_only [f0, g2, g3]
  have hm : Match E S578 st.data := by
    match_with using [S578] [hrsp] [hal]
    all_goals exact Env.base_eq rfl
  have hld : ∀ o, o + 8 ≤ 5888 → E.load 0 (o + 32) 8 = fwd m st.data.dmem o := fun o ho => by
    unfold fwd; rw [load_eq (r := 0) rfl hmF (by omega_only [ho]), f_g]
  have kl1 := (k_loads (E := E) (r := 1) (Env.base_eq rfl)).1 ((ob_bytes hpre hP (o := .k4) trivial hB).trans hP.k4)
  have kl2 := (k_loads (E := E) (r := 2) (Env.base_eq rfl)).2.1
    ((ob_bytes hpre hP (o := .k5) trivial hB).trans hP.k5)
  have kl3 := (k_loads (E := E) (r := 3) (Env.base_eq rfl)).2.2.1
    ((ob_bytes hpre hP (o := .k6) trivial hB).trans hP.k6)
  have kl4 := (k_loads (E := E) (r := 4) (Env.base_eq rfl)).2.2.2
    ((ob_bytes hpre hP (o := .k7) trivial hB).trans hP.k7)
  obtain ⟨v4, v5, v6, v7⟩ := vk_eval kl1.1 kl1.2 kl2.1 kl2.2 kl3 kl4
  ok_split w578_ok with adi asi a8 a9 a11 a12 asp akp avk aww arg
  walk_openWX hp w578 hwf (allWithin_box w578 w578_w (r := 0) (lo := 0) (hi := 5920) rfl (by decide) (covF hpre)) hR.pc
      hm [] [] as st1 hm1 hc1 hpc1
  have hf1 := frR hm1 hwf aww (r := 0) rfl (by decide)
  have hX : ∀ q : BitVec 64, (∃ p ∈ ([] : List (Nat × Nat × Nat)), (F m).toNat + p.2.1 ≤ q.toNat ∧
      q.toNat < (F m).toNat + p.2.2) → False := fun q ⟨p, hp, _⟩ => absurd hp (List.not_mem_nil)
  have hkr : ∀ q ∈ [Reg64.rbx, .rbp, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => reg_all hm1 akp hq
  have hsp1 : rspOf st1.data = G m := (reg_of hm1 asp).trans ((eval_ptr rfl 32).trans (f32 m))
  have hFx := fdR_stk hpre hG.fx hf1 (fun q h => (hX q h).elim) [] (fun q h => (hX q h).elim) (by decide +kernel)
    (by decide +kernel) (hm1.kept hwf) hm1.df hsp1 ((hkr .rbp (by simp)).trans hB.rbp)
    ((hkr .r15 (by simp)).trans hB.r15)
  have hfw : ∀ o, o + 8 ≤ 5888 → fwd m st1.data.dmem o = fwd m st.data.dmem o := fun o ho =>
    fwd_keep hpre hf1 (lo := 0) (hi := 5888) (by decide) (fun q h => (hX q h).elim) (Nat.zero_le _) ho
  simp only [vkS, Bool.and_eq_true, beq_iff_eq] at avk
  obtain ⟨⟨⟨q4, q5⟩, q6⟩, q7⟩ := avk
  refine .done _ ⟨hpc1, ⟨hFx, hG.lt, (hkr .rbx (by simp)).trans hG.rbx, (hfw 96 (by decide)).trans hG.w96,
    (hfw 128 (by decide)).trans hG.w128, (hfw 176 (by decide)).trans hG.w176⟩,
    (reg_of hm1 a12).trans ((hld 176 (by decide)).trans hG.w176),
    ⟨(hm1.vregs _ _ q4).trans v4, (hm1.vregs _ _ q5).trans v5, (hm1.vregs _ _ q6).trans v6,
      (hm1.vregs _ _ q7).trans v7, (reg_of hm1 a11).trans ((eval_ptr rfl 224).trans (f_g m 192))⟩,
    (reg_of hm1 a8).trans ((hld 96 (by decide)).trans hG.w96),
    (reg_of hm1 a9).trans ((hld 128 (by decide)).trans hG.w128),
    (reg_of hm1 adi).trans ((hld 24 (by decide)).trans (hB.ws _ (.head _))),
    (reg_of hm1 asi).trans ((hld 32 (by decide)).trans (hB.ws _ (.tail _ (.head _)))),
    ps_stk hpre hB.k0 hB.heap hf1 (fun q h => (hX q h).elim) hR.ps⟩

end

end X86.Pilot.NC35TurnRingT578

end
