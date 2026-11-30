module

public import X86.Cfg.SpecWNC35Kit2
public import X86.Cfg.SpecWNC35Walks
public import X86.Cfg.SpecWNC35Div
public import X86.Pilot.NC35TurnPatT7
public import X86.Cfg.SpecWNC35BodyPre2
public import X86.Cfg.SpecWNC35BodyPre4
public import X86.Cfg.SpecWNC35BodyPre5
public import X86.Cfg.SpecWNC35BodyPre6
public import X86.Cfg.SpecWNC35BodyPre8
public import X86.Cfg.SpecWNC35BodyPre9
public import X86.Cfg.SpecWNC35BodyTask
public import X86.Cfg.SpecWNC35TurnPat0
public import X86.Cfg.SpecWNC35TurnPatT0
public import X86.Cfg.SpecWNC35TurnPatT1
public import X86.Cfg.SpecWNC35TurnPatT2
public import X86.Cfg.SpecWNC35TurnPatT3
public import X86.Cfg.SpecWNC35TurnPatT4
public import X86.Cfg.SpecWNC35TurnPatT6
public import X86.Cfg.SpecWNC35TurnPfx1
import all X86.Pilot.NC35TurnWalks
import all X86.Pilot.NC35TurnPatTW

/-!
# `Terms::project`'s pool task, every step's writes confined: `NC35TurnPatT7`

`step371` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC35TurnPatT7

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyWalks X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre1
open X86.Pilot.NC35BodyPre2 X86.Pilot.NC35BodyPre3 X86.Pilot.NC35TurnDefs X86.Pilot.NC35TurnKit
open X86.Pilot.NC35TurnKit2 X86.Pilot.NC35TurnWalks X86.Pilot.NC35TurnConst X86.Pilot.NC35TurnPatTM
open X86.Pilot.NC35TurnPatTC X86.Pilot.NC35TurnPatTW X86.Pilot.NC35TurnPatT0 X86.Pilot.NC35TurnPatT1
open X86.Pilot.NC35TurnPatT2 X86.Pilot.NC35TurnPatT3 X86.Pilot.NC35TurnPatT4 X86.Pilot.NC35TurnPatT5
open X86.Pilot.NC35TurnPatT6
open X86.Cfg

section
variable [AllocModel] [XHost]

/-- **`dot_block`'s accumulation** (371). -/
theorem step371W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hP : BP m) {t h : Nat}
    {d0 : DataMem} {A : Alc} {p j : Nat} (st : MachineState) (hM : M371 k m t h d0 A p j st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => L349 k m t h d0 A p (j + 1) st' ∨ Gl k m t h d0 A p st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hK := hM.pk
  have hB := hK.fb.bd
  have hk := hB.cf.kept
  have hlt := hK.lt
  have hj := hM.lt
  have hH := hB.heap
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmF0, hnF0⟩ := mapF hpre hB.k0
  obtain ⟨hm1, hn1⟩ := ro_map hP (o := .k4) trivial hk
  obtain ⟨hm2, hn2⟩ := ro_map hP (o := .k5) trivial hk
  obtain ⟨hm3, hn3⟩ := ro_map hP (o := .k6) trivial hk
  obtain ⟨hm4, hn4⟩ := ro_map hP (o := .k7) trivial hk
  obtain ⟨hm10, -⟩ := ro_map hP (o := .k4) trivial hB.k0
  obtain ⟨hm20, -⟩ := ro_map hP (o := .k5) trivial hB.k0
  obtain ⟨hm30, -⟩ := ro_map hP (o := .k6) trivial hB.k0
  obtain ⟨hm40, -⟩ := ro_map hP (o := .k7) trivial hB.k0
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
  dsimp only [oAt] at a12 a13 a14 a23 a24 a34 hm1 hn1 hm2 hn2 hm3 hn3 hm4 hn4 hm10 hm20 hm30 hm40
  have hinq := qi_lt hlt hK.fb.lo hK.fb.hi
  obtain ⟨m5, n5, e5⟩ := qEl hH hinq
  let E := Env.ofMachine st.data [(F m, 5920), ((Labels.label k4L).toBitVec, 16), ((Labels.label k5L).toBitVec, 16),
    ((Labels.label k6L).toBitVec, 8), ((Labels.label k7L).toBitVec, 8), (A.qp + BitVec.ofNat 64 (16 * qi m t h p), 16)]
    (fun _ => 0) 0
  have hwf : E.WF := by
    refine Env.wf_of ⟨⟨hmF, hnF⟩, ⟨hm1, hn1⟩, ⟨hm2, hn2⟩, ⟨hm3, hn3⟩, ⟨hm4, hn4⟩, ⟨m5, n5⟩, trivial⟩
      (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons (fun _ h => absurd h List.not_mem_nil) .nil))))))
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      · unfold Apart; omega_only [z1, f1, f2, g0, g1]
      · unfold Apart; omega_only [z2, f1, f2, g0, g1]
      · unfold Apart; omega_only [z3, f1, f2, g0, g1]
      · unfold Apart; omega_only [z4, f1, f2, g0, g1]
      · exact q_apart hH hinq hmF0 hnF0 (by simp)
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact a12
      · exact a13
      · exact a14
      · exact q_apart hH hinq hm10 hn1 (by simp)
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact a23
      · exact a24
      · exact q_apart hH hinq hm20 hn2 (by simp)
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact a34
      · exact q_apart hH hinq hm30 hn3 (by simp)
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl
      exact q_apart hH hinq hm40 hn4 (by simp)
  have hrsp : st.data.regs.get64 .rsp = F m + BitVec.ofNat 64 32 := by rw [rsp_fold, hB.rsp, f32]
  have hal : (F m).toNat % 2 ^ 5 = 0 := by omega_only [f0, g2, g3]
  have hwd0 : ∀ o, o + 8 ≤ 5888 → E.load 0 (o + 32) 8 = fwd m st.data.dmem o := fun o ho => by
    unfold fwd; rw [load_eq (r := 0) rfl hmF (by omega_only [ho]), f_g]
  have l88 : E.load 0 88 8 = A.qp := (hwd0 56 (by decide)).trans (hB.ws _ (.tail _ (.tail _ (.head _))))
  have l216 : E.load 0 216 8 = BitVec.ofNat 64 (qi m t h p) := (hwd0 184 (by decide)).trans hM.w184
  have l120 : E.load 0 120 8 = BitVec.ofNat 64 (nq m t) :=
    (hwd0 88 (by decide)).trans (hB.ws _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
  have hm : Match E S371 st.data := by
    match_with using [S371] [hrsp] [hal]
    all_goals first
      | exact Env.base_eq rfl
      | (show BinOp.apply .add .W64 (E.load 0 88 8) (BinOp.apply .shl .W64 (E.load 0 216 8) (BitVec.ofNat 64 4)) = _
         rw [l88, l216, shl4, Env.base_eq rfl, BitVec.ofInt_ofNat, BitVec.add_zero]
         rfl)
  have hq64 : nq m t < 2 ^ 64 := by
    have := hP.q16 t hB.lo hB.hi
    omega_only [this]
  have hrbx := hM.rbx
  -- The accumulators' lanes: the sums over the turns up to `j`.
  have hxu : ∀ u < 8, ∀ L < 4, (xu u L).eval E = dA m t h p (j + 1) (4 * u + L) := fun u hu L hL => by
    have hs : spO u ≤ 544 := by
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 := by omega
      all_goals decide
    show E.load 0 (spO u + 8 * L) 8 ^^^ E.load 0 (1728 + 32 * u + 8 * L) 8 = _
    rw [load_eq (r := 0) rfl hmF (by omega_only [hs, hL]), load_eq (r := 0) rfl hmF (by omega_only [hu, hL]),
      hM.sp u hu L hL, hM.out u hu L hL, dA_succ]
  ok_split w371_ok with abx asp akp avx aww cax cbx c10 c12 c14 c11 csp ckp cvk c50 c58 cww crg
  walk_openWX hp w371 hwf (allWithin_box w371 w371_w (r := 5) (lo := 0) (hi := 16) rfl (by decide) (qCov hB.k0 hH hinq
      e5)) hM.pc hm [l216, l120, hrbx] [hinq, hq64, hj] as st1 hm1 hc1 hpc1
  · -- More turns: on to turn `j + 1`.
    have hj1 : j + 1 < 8 := by leaf_only hc1 [hrbx] [hj]
    have hf1 := frR hm1 hwf aww (r := 0) rfl (by decide)
    have hsp1 : st1.data.regs.get64 .rsp = G m := (reg_of hm1 asp).trans ((eval_ptr rfl 32).trans (f32 m))
    have hkr : ∀ q ∈ [Reg64.r12, .r13, .r14, .rbp, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => reg_all hm1 akp hq
    have hK1 := pk_none hpre hK hf1 (hm1.kept hwf) hm1.df hsp1 ((hkr .rbp (by simp)).trans hB.rbp)
      ((hkr .r15 (by simp)).trans hB.r15)
    have kw : ∀ o, o + 8 ≤ 5888 → fwd m st1.data.dmem o = fwd m st.data.dmem o := fun o ho =>
      fwd_keep hpre hf1 (lo := 0) (hi := 5888) (by decide) (fun q ⟨p, hp, _⟩ => absurd hp List.not_mem_nil)
        (Nat.zero_le _) ho
    refine .done _ (.inl ⟨hpc1, hK1, (kw 184 (by decide)).trans hM.w184, (kw 400 (by decide)).trans hM.w400, hM.act,
      hM.dot, (hkr .r13 (by simp)).trans hM.r13, (hkr .r12 (by simp)).trans hM.r12, (hkr .r14 (by simp)).trans hM.r14,
      ?_, hj1, fun u hu => ?_⟩)
    · rw [reg_of hm1 abx]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 64) (E.regs .rbx) = _
      rw [show E.regs .rbx = _ from hrbx, addN, show 64 + 64 * j = 64 * (j + 1) by omega]
    · rw [hm1.vregs _ _ (beq_iff_eq.mp (List.all_eq_true.mp avx u (List.mem_range.mpr hu)))]
      show v4 ((xu u 0).eval E) ((xu u 1).eval E) ((xu u 2).eval E) ((xu u 3).eval E) = _
      rw [hxu u hu 0 (by decide), hxu u hu 1 (by decide), hxu u hu 2 (by decide), hxu u hu 3 (by decide)]
      rfl
  all_goals
    -- The last turn: `dot_block`'s result stored at `q[i]`, the turn's end.
    have hj7 : j = 7 := by leaf_only hc1 [hrbx, l216, l120] [hj, hinq, hq64]
    subst hj7
    obtain ⟨r0, r1⟩ := r_eval (m := m) (t := t) (h := h) (p := p) hxu
    have hf1 := frR hm1 hwf cww (r := 5) rfl (by decide)
    have hsp1 : rspOf st1.data = G m := (reg_of hm1 csp).trans ((eval_ptr rfl 32).trans (f32 m))
    have hkr : ∀ q ∈ [Reg64.r13, .rbp, .r15], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
      reg_all hm1 ckp hq
    have hw5 : ∀ o, o + 8 ≤ 16 → word st1.data.dmem (A.qp + BitVec.ofNat 64 (16 * qi m t h p) + BitVec.ofNat 64 o) =
        (loadSym w371.S2.mem 5 o 8).eval E := fun o ho => hm1.word hwf (r := 5) (sz := 16) (by rw [crg]; rfl) rfl ho
    have kb := ob_bytes hpre hP (o := .k4) trivial hB
    have kl1 := (k_loads (E := E) (r := 1) (Env.base_eq rfl)).1 (kb.trans hP.k4)
    have kl2 := (k_loads (E := E) (r := 2) (Env.base_eq rfl)).2.1
      ((ob_bytes hpre hP (o := .k5) trivial hB).trans hP.k5)
    have kl3 := (k_loads (E := E) (r := 3) (Env.base_eq rfl)).2.2.1
      ((ob_bytes hpre hP (o := .k6) trivial hB).trans hP.k6)
    have kl4 := (k_loads (E := E) (r := 4) (Env.base_eq rfl)).2.2.2
      ((ob_bytes hpre hP (o := .k7) trivial hB).trans hP.k7)
    obtain ⟨v4e, v5e, v6e, v7e⟩ := vk_eval kl1.1 kl1.2 kl2.1 kl2.2 kl3 kl4
    simp only [vkS, Bool.and_eq_true, beq_iff_eq] at cvk
    obtain ⟨⟨⟨q4, q5⟩, q6⟩, q7⟩ := cvk
    have hvk : VK m st1 := ⟨(hm1.vregs _ _ q4).trans v4e, (hm1.vregs _ _ q5).trans v5e, (hm1.vregs _ _ q6).trans v6e,
      (hm1.vregs _ _ q7).trans v7e, (reg_of hm1 c11).trans ((eval_ptr rfl 224).trans (f_g m 192))⟩
    have hc := hc1
    simp only [CondsOk, AllOf] at hc
    refine .done _ (.inr (finStore (k := k) hpre hK hvk ((reg_of hm1 c12).trans ((hwd0 176 (by decide)).trans hK.w176))
      ((reg_of hm1 c14).trans ((hwd0 376 (by decide)).trans hK.w376))
      ((reg_of hm1 c10).trans ((hwd0 384 (by decide)).trans hK.w384))
      ((reg_of hm1 cbx).trans ((hwd0 400 (by decide)).trans hM.w400))
      ((reg_of hm1 cax).trans ((hwd0 408 (by decide)).trans hK.w408)) hf1 (fun q ⟨p, hp, a, b⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp
        dsimp only at a b
        rw [e5] at a b
        exact ⟨by omega_only [a], by omega_only [b]⟩) (hm1.kept hwf) hm1.df hsp1
      ((hkr .rbp (by simp)).trans hB.rbp) ((hkr .r15 (by simp)).trans hB.r15) (qs_dot hM.act hM.dot) ?_ ?_ ?_))
    · have h0' := hw5 0 (by decide)
      rw [BitVec.add_zero, c50] at h0'
      exact h0'.trans r0
    · rw [← add_off, hw5 8 (by decide), c58]
      exact r1
    · first
      | (have hne : ¬(pat m (p + 1)).toNat = (pat m (paN m)).toNat := by
          have h3 : (E.load 0 432 8).toNat ≠ (E.load 0 416 8).toNat := neT hc.1
          rwa [show E.load 0 432 8 = _ from (hwd0 400 (by decide)).trans hM.w400,
            show E.load 0 416 8 = _ from (hwd0 384 (by decide)).trans hK.w384] at h3
         exact .inl ⟨hpc1, by
          have : p + 1 ≠ paN m := fun e => hne ((pat_eq hP hlt).mpr e)
          omega_only [this, hlt]⟩)
      | (have heq : (pat m (p + 1)).toNat = (pat m (paN m)).toNat := by
          have h3 : (E.load 0 432 8).toNat = (E.load 0 416 8).toNat := neF hc.1
          rwa [show E.load 0 432 8 = _ from (hwd0 400 (by decide)).trans hM.w400,
            show E.load 0 416 8 = _ from (hwd0 384 (by decide)).trans hK.w384] at h3
         exact .inr ⟨hpc1, (pat_eq hP hlt).mp heq⟩)

end

end X86.Pilot.NC35TurnPatT7

end
