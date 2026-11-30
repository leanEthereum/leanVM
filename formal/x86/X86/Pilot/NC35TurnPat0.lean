module

public import X86.Pilot.NC35TurnConst
import all X86.Pilot.NC35TurnWalks

/-!
# `Terms::project`'s pool task (`New_call_35`): into the patterns' loop

From 262 (`PatInOk`): `transpose_bits`' constants loaded, `h` saved at 176, to the patterns' loop head (284) at
pattern 0 with its bounds (the patterns' end at 384, `h - 1` in R14 and at 376, `h - start` at 392), or to 457
without patterns.
-/

namespace X86.Pilot.NC35TurnPat0

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyWalks X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre2
open X86.Pilot.NC35TurnDefs X86.Pilot.NC35TurnKit X86.Pilot.NC35TurnWalks X86.Pilot.NC35TurnConst

@[expose] public section

/-- `x + (2 ^ 64 - 1)` is `x - 1`. -/
theorem addM1 (x : BitVec 64) : BinOp.apply .add .W64 x (BitVec.ofNat 64 18446744073709551615) = x - 1 := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show BitVec.ofNat 64 18446744073709551615 = -1 by decide, ← BitVec.sub_eq_add_neg]

section
variable [XHost]

theorem pr_zero {m : MachineData} {t h : Nat} : pr m t h 0 = pq m t h (paN m) := by
  unfold pr pq
  simp only [Nat.not_lt_zero, false_and, ↓reduceIte]

end

variable [AllocModel] [XHost]

/-- **Into the patterns' loop.** -/
theorem patInOk {k : Nat} (hp : Placed code k) : PatInOk k := by
  intro m hpre hP t h d0 A st hA
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hD := hA.fd
  have hB := hD.tk.bd
  have hk := hB.cf.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hm1, hn1⟩ := ro_map hP (o := .k4) trivial hk
  obtain ⟨hm2, hn2⟩ := ro_map hP (o := .k5) trivial hk
  obtain ⟨hm3, hn3⟩ := ro_map hP (o := .k6) trivial hk
  obtain ⟨hm4, hn4⟩ := ro_map hP (o := .k7) trivial hk
  obtain ⟨hm5, hn5⟩ := ro_map hP (o := .terms) trivial hk
  have z1 := (hP.ro .k4 trivial).2.2.1
  have z2 := (hP.ro .k5 trivial).2.2.1
  have z3 := (hP.ro .k6 trivial).2.2.1
  have z4 := (hP.ro .k7 trivial).2.2.1
  have z5 := (hP.ro .terms trivial).2.2.1
  dsimp only [oAt] at z1 z2 z3 z4 z5
  unfold Apart at z1 z2 z3 z4 z5
  have a12 := hP.ap .k4 .k5 trivial trivial (by decide)
  have a13 := hP.ap .k4 .k6 trivial trivial (by decide)
  have a14 := hP.ap .k4 .k7 trivial trivial (by decide)
  have a15 := hP.ap .k4 .terms trivial trivial (by decide)
  have a23 := hP.ap .k5 .k6 trivial trivial (by decide)
  have a24 := hP.ap .k5 .k7 trivial trivial (by decide)
  have a25 := hP.ap .k5 .terms trivial trivial (by decide)
  have a34 := hP.ap .k6 .k7 trivial trivial (by decide)
  have a35 := hP.ap .k6 .terms trivial trivial (by decide)
  have a45 := hP.ap .k7 .terms trivial trivial (by decide)
  dsimp only [oAt] at a12 a13 a14 a15 a23 a24 a25 a34 a35 a45 hm1 hn1 hm2 hn2 hm3 hn3 hm4 hn4 hm5 hn5
  let E := Env.ofMachine st.data [(F m, 5920), ((Labels.label k4L).toBitVec, 16), ((Labels.label k5L).toBitVec, 16),
    ((Labels.label k6L).toBitVec, 8), ((Labels.label k7L).toBitVec, 8), (tmP m, 72)] (fun _ => 0) 0
  have hwf : E.WF := by
    refine Env.wf_of
      ⟨⟨hmF, hnF⟩, ⟨hm1, hn1⟩, ⟨hm2, hn2⟩, ⟨hm3, hn3⟩, ⟨hm4, hn4⟩, ⟨hm5, hn5⟩, trivial⟩
      (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons (fun _ h => absurd h List.not_mem_nil) .nil))))))
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      · unfold Apart; omega_only [z1, f1, f2, g0, g1]
      · unfold Apart; omega_only [z2, f1, f2, g0, g1]
      · unfold Apart; omega_only [z3, f1, f2, g0, g1]
      · unfold Apart; omega_only [z4, f1, f2, g0, g1]
      · unfold Apart; omega_only [z5, f1, f2, g0, g1]
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact a12
      · exact a13
      · exact a14
      · exact a15
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact a23
      · exact a24
      · exact a25
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact a34
      · exact a35
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl
      exact a45
  have hrsp : st.data.regs.get64 .rsp = F m + BitVec.ofNat 64 32 := by rw [rsp_fold, hB.rsp, f32]
  have hal : (F m).toNat % 2 ^ 5 = 0 := by omega_only [f0, g2, g3]
  have hm : Match E S262 st.data := by
    match_with using [S262] [hrsp] [hal]
    all_goals first
      | exact alias_ld (r0 := 0) (r := 5) rfl hmF (by decide) rfl
          (by rw [show F m + BitVec.ofNat 64 48 = G m + BitVec.ofNat 64 16 from f_g m 16]; exact hB.cst.c16)
      | exact Env.base_eq rfl
  have hld : ∀ o, o + 8 ≤ 5888 → E.load 0 (o + 32) 8 = fwd m st.data.dmem o := fun o ho => by
    unfold fwd; rw [load_eq (r := 0) rfl hmF (by omega_only [ho]), f_g]
  have l096 : E.load 0 96 8 = BitVec.ofNat 64 (bS m t) :=
    (hld 64 (by decide)).trans (hB.ws _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have l532 : E.load 5 32 8 = paP m := by
    rw [load_eq (r := 5) rfl hm5 (show 32 + 8 ≤ 72 by decide)]
    exact ro_w hpre hP (o := .terms) trivial hB (j := 32) (show 32 + 8 ≤ 72 by decide)
  have l540 : E.load 5 40 8 = ew m (tmP m) 40 := by
    rw [load_eq (r := 5) rfl hm5 (show 40 + 8 ≤ 72 by decide)]
    exact ro_w hpre hP (o := .terms) trivial hB (j := 40) (show 40 + 8 ≤ 72 by decide)
  have hpa64 : paN m < 2 ^ 64 := (ew m (tmP m) 40).isLt
  have n540 : E.load 5 40 8 = BitVec.ofNat 64 (paN m) := l540.trans (toN _)
  have kb := ob_bytes hpre hP (o := .k4) trivial hB
  have kl1 := (k_loads (E := E) (r := 1) (Env.base_eq rfl)).1 (kb.trans hP.k4)
  have kl2 := (k_loads (E := E) (r := 2) (Env.base_eq rfl)).2.1
    ((ob_bytes hpre hP (o := .k5) trivial hB).trans hP.k5)
  have kl3 := (k_loads (E := E) (r := 3) (Env.base_eq rfl)).2.2.1
    ((ob_bytes hpre hP (o := .k6) trivial hB).trans hP.k6)
  have kl4 := (k_loads (E := E) (r := 4) (Env.base_eq rfl)).2.2.2
    ((ob_bytes hpre hP (o := .k7) trivial hB).trans hP.k7)
  obtain ⟨v4, v5, v6, v7⟩ := vk_eval kl1.1 kl1.2 kl2.1 kl2.2 kl3 kl4
  have hr12 := hD.tk.r12
  ok_split w262_ok with asp akp avk a11 a208 aww arg bax bbx b10 bsp bkp bvk b11 b208 b408 b416 b424 bww brg b14
  walk_open hp w262 hwf hA.pc hm [n540, andZ] [hpa64] as st1 hm1 hc1 hpc1
  · have h0 : paN m = 0 := by leaf_only hc1 [n540, andZ] [hpa64]
    have hk1 := hm1.kept hwf
    have hsp1 : st1.data.regs.get64 .rsp = G m := (reg_of hm1 asp).trans ((eval_ptr rfl 32).trans (f32 m))
    have hf1 := frR hm1 hwf aww (r := 0) rfl (by decide)
    have hin : ∀ q : BitVec 64, (∃ p ∈ [(0, 208, 216)], (F m).toNat + p.2.1 ≤ q.toNat ∧
        q.toNat < (F m).toNat + p.2.2) → (F m).toNat + 208 ≤ q.toNat ∧ q.toNat < (F m).toNat + 216 :=
      fun q h => inLim (by decide) h
    have hX : ∀ q : BitVec 64, (∃ p ∈ [(0, 208, 216)], (F m).toNat + p.2.1 ≤ q.toNat ∧
        q.toNat < (F m).toNat + p.2.2) → (Z m).toNat ≤ q.toNat ∧ q.toNat < (SA m).toNat := fun q h => by
      have := hin q h; omega_only [this, f1, f2]
    have hw : ∀ q : BitVec 64, (∃ p ∈ [(0, 208, 216)], (F m).toNat + p.2.1 ≤ q.toNat ∧
        q.toNat < (F m).toNat + p.2.2) → (∃ w ∈ [(176, 184)], (G m).toNat + w.1 ≤ q.toNat ∧
        q.toNat < (G m).toNat + w.2) ∨ q.toNat < (G m).toNat ∨ (G m).toNat + 5888 ≤ q.toNat := fun q h => by
      have := hin q h
      exact .inl ⟨(176, 184), .head _, by omega_only [this, f0, g3], by omega_only [this, f0, g3]⟩
    have hwd : ∀ o, o + 8 ≤ 5920 → word st1.data.dmem (F m + BitVec.ofNat 64 o) =
        (loadSym w262.S0.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 5920) (by rw [arg]; rfl) rfl ho
    simp only [vkS, Bool.and_eq_true, beq_iff_eq] at avk
    obtain ⟨⟨⟨q4, q5⟩, q6⟩, q7⟩ := avk
    refine .done _ (.inr ⟨hpc1, fd_stk hpre hD hf1 hX [(176, 184)] hw (by decide +kernel) (by decide +kernel) hk1
      hm1.df hsp1 ((reg_all hm1 akp (q := .rbp) (.head _)).trans hB.rbp)
      ((reg_all hm1 akp (q := .r15) (.tail _ (.tail _ (.head _)))).trans hB.r15)
      ((reg_all hm1 akp (q := .r12) (.tail _ (.head _))).trans hr12),
      ⟨(hm1.vregs _ _ q4).trans v4, (hm1.vregs _ _ q5).trans v5, (hm1.vregs _ _ q6).trans v6,
        (hm1.vregs _ _ q7).trans v7, (reg_of hm1 a11).trans ((eval_ptr rfl 224).trans (f_g m 192))⟩, ?_, ?_⟩)
    · show word _ (G m + BitVec.ofNat 64 176) = _
      rw [← f_g m 176, hwd _ (by decide), show 176 + 32 = 208 from rfl, a208]
      exact hr12
    · rw [pr_zero, h0]
      exact ps_stk hpre hB.k0 hB.heap hf1 hX hA.ps
  · have hlt : 0 < paN m := by leaf_only hc1 [n540, andZ] [hpa64]
    have hk1 := hm1.kept hwf
    have hsp1 : st1.data.regs.get64 .rsp = G m := (reg_of hm1 bsp).trans ((eval_ptr rfl 32).trans (f32 m))
    have hf1 := frR hm1 hwf bww (r := 0) rfl (by decide)
    have hin : ∀ q : BitVec 64, (∃ p ∈ [(0, 208, 216), (0, 408, 432)], (F m).toNat + p.2.1 ≤ q.toNat ∧
        q.toNat < (F m).toNat + p.2.2) → (F m).toNat + 208 ≤ q.toNat ∧ q.toNat < (F m).toNat + 432 :=
      fun q h => inLim (by decide) h
    have hX : ∀ q : BitVec 64, (∃ p ∈ [(0, 208, 216), (0, 408, 432)], (F m).toNat + p.2.1 ≤ q.toNat ∧
        q.toNat < (F m).toNat + p.2.2) → (Z m).toNat ≤ q.toNat ∧ q.toNat < (SA m).toNat := fun q h => by
      have := hin q h; omega_only [this, f1, f2]
    have hw : ∀ q : BitVec 64, (∃ p ∈ [(0, 208, 216), (0, 408, 432)], (F m).toNat + p.2.1 ≤ q.toNat ∧
        q.toNat < (F m).toNat + p.2.2) → (∃ w ∈ [(176, 184), (376, 400)], (G m).toNat + w.1 ≤ q.toNat ∧
        q.toNat < (G m).toNat + w.2) ∨ q.toNat < (G m).toNat ∨ (G m).toNat + 5888 ≤ q.toNat := fun q h => by
      obtain ⟨p, hp, a, b⟩ := h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact .inl ⟨(176, 184), .head _, by omega_only [a, f0, g3], by omega_only [b, f0, g3]⟩
      · exact .inl ⟨(376, 400), .tail _ (.head _), by omega_only [a, f0, g3], by omega_only [b, f0, g3]⟩
    have hwd : ∀ o, o + 8 ≤ 5920 → word st1.data.dmem (F m + BitVec.ofNat 64 o) =
        (loadSym w262.S1.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 5920) (by rw [brg]; rfl) rfl ho
    simp only [vkS, Bool.and_eq_true, beq_iff_eq] at bvk
    obtain ⟨⟨⟨q4, q5⟩, q6⟩, q7⟩ := bvk
    have hr10 : r10S.eval E = pat m (paN m) := by
      show BinOp.apply .add .W64 (E.load 5 32 8) (BinOp.apply .mul .W64 (E.load 5 40 8) (BitVec.ofNat 64 1048)) = _
      rw [l532, l540, mulXN]
      simp only [BinOp.apply, low_W64, ext_W64]
      unfold pat paN
      rw [Nat.mul_comm]
    refine .done _ (.inl ⟨hpc1, fd_stk hpre hD hf1 hX [(176, 184), (376, 400)] hw (by decide +kernel)
      (by decide +kernel) hk1 hm1.df hsp1 ((reg_all hm1 bkp (q := .rbp) (.head _)).trans hB.rbp)
      ((reg_all hm1 bkp (q := .r15) (.tail _ (.tail _ (.head _)))).trans hB.r15)
      ((reg_all hm1 bkp (q := .r12) (.tail _ (.head _))).trans hr12),
      ⟨(hm1.vregs _ _ q4).trans v4, (hm1.vregs _ _ q5).trans v5, (hm1.vregs _ _ q6).trans v6,
        (hm1.vregs _ _ q7).trans v7, (reg_of hm1 b11).trans ((eval_ptr rfl 224).trans (f_g m 192))⟩, hlt,
      by rw [reg_of hm1 bax]; rfl, ?_, (reg_of hm1 b10).trans hr10, ?_, ?_, ?_, ?_, ?_, ?_⟩)
    · rw [reg_of hm1 bbx]
      show E.load 5 32 8 = _
      rw [l532]
      unfold pat
      rw [Nat.mul_zero]
      exact (BitVec.add_zero _).symm
    · rw [reg_of hm1 b14]
      show BinOp.apply .add .W64 (E.regs .r12) (BitVec.ofNat 64 18446744073709551615) = _
      rw [show E.regs .r12 = _ from hr12, addM1]
    · show word _ (G m + BitVec.ofNat 64 384) = _
      rw [← f_g m 384, hwd _ (by decide), show 384 + 32 = 416 from rfl, b416]
      exact hr10
    · show word _ (G m + BitVec.ofNat 64 392) = _
      rw [← f_g m 392, hwd _ (by decide), show 392 + 32 = 424 from rfl, b424]
      show BinOp.apply .sub .W64 (E.regs .r12) (E.load 0 96 8) = _
      rw [show E.regs .r12 = _ from hr12, l096, subN hD.tk.lo]
    · show word _ (G m + BitVec.ofNat 64 376) = _
      rw [← f_g m 376, hwd _ (by decide), show 376 + 32 = 408 from rfl, b408]
      show BinOp.apply .add .W64 (E.regs .r12) (BitVec.ofNat 64 18446744073709551615) = _
      rw [show E.regs .r12 = _ from hr12, addM1]
    · show word _ (G m + BitVec.ofNat 64 176) = _
      rw [← f_g m 176, hwd _ (by decide), show 176 + 32 = 208 from rfl, b208]
      exact hr12
    · exact ps_stk hpre hB.k0 hB.heap hf1 hX hA.ps

end

end X86.Pilot.NC35TurnPat0
