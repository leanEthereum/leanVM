module

public import X86.Pilot.NewCall0CW40
public import X86.Pilot.NewCall0CSteps3
public import X86.Pilot.NewCall0CMc
import all X86.Pilot.NewCall0CW102
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`: a child slot's announced scalars, after the eighth `next_scalar` (102)

`s102_7`: the tag zero, the eighth scalar stored, then the high limbs tested: all zero, `malloc(48)` for the table
rows (1193), the transcript in state 8 and the announced limbs in the frame; one nonzero, or the tag one (the stream
short), the error. `s102`: the step from 102, by the iteration.
-/

namespace X86.Pilot.NewCall0CSteps4

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0CCuts X86.Pilot.NewCall0CComp X86.Pilot.NewCall0CKit
  X86.Pilot.NewCall0CW102 X86.Pilot.NewCall0CModel X86.Pilot.NewCall0CSteps3

@[expose] public section

theorem tag0 : CmpOp.apply .eq .W8 (BitVec.ofNat 64 0) (BitVec.ofNat 64 0) = true := by decide
theorem tag1 : CmpOp.apply .eq .W8 (BitVec.ofNat 64 1) (BitVec.ofNat 64 0) = false := by decide

/-- `tag_off hc [rws]`: a leaf whose conditions (rewritten by `rws`) are false. -/
macro "tag_off " h:ident " [" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  exfalso
  have hc' := $h
  simp only [CondsOk, AllOf, SBool.eval, Sym.eval, and_true, $ts,*] at hc'
  all_goals simp only [Bool.not_true, Bool.not_false, Bool.true_eq_false, Bool.false_eq_true, false_and, and_false]
    at hc'))

variable [AllocModel] [XHost]

/-- **The eighth iteration** after `next_scalar` (102). -/
theorem s102_7 {k : Nat} (hp : Placed code k) (hmal : Spec (Labels.label "malloc") MallocPre (Success MallocPost))
    {m : MachineData} (hpre : Pre m) {i : Nat} {d0 : DataMem} {st : MachineState} (hX : X102 k m i d0 7 st) :
    Eventually (stepX) (fun st => JC k m i d0 st ∨ X97 k m i d0 (7 + 1) st ∨ X1193 k m i d0 st) st := by
  obtain ⟨g0, -, -, -, -, g5, g6⟩ := geo hpre
  obtain ⟨hmR, -⟩ := mapR hpre hX.cb.cf.kept
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1193)).toBitVec
  have hwf : E.WF := env0 hpre hX.cb.cf.kept _
  have hm : Match E S102_7 st.data := by
    have h0 : Match E (init [3392] [(.rbx, .lit 112), (.r12, .ptr 0 1232), (.r13, .ptr 0 1247), (.r15, .ptr 0 592),
        (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hX.rbx.trans (by rfl), hX.r12.trans (eval_ptr rfl 1232).symm,
        hX.r13.trans (eval_ptr rfl 1247).symm, hX.r15.trans (eval_ptr rfl 592).symm,
        hX.cb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w102_7_ok with kp0 bx0 sp0 r80 r90 r120 r130 r140 r150 mem0 rg0 kp1 ax1 bx1 cx1 di1 sp1 r121 r131 r151 ra1
    la1 lb1 ww1 rg1 kp2 bx2 sp2 r82 r92 r122 r132 r142 r152 ax2 cx2 ww2 rg2 kp3 bx3 sp3 r83 r93 r123 r133 r143 r153
    ax3 cx3 ww3 rg3 kp4 bx4 sp4 r84 r94 r124 r134 r144 r154 ax4 cx4 ww4 rg4 kp5 bx5 sp5 r85 r95 r125 r135 r145 r155
    ax5 cx5 ww5 rg5 kp6 bx6 sp6 r86 r96 r126 r136 r146 r156 ax6 cx6 ww6 rg6 kp7 bx7 sp7 r87 r97 r127 r137 r147 r157
    ax7 cx7 ww7 rg7 kp8 bx8 sp8 r88 r98 r128 r138 r148 r158 ax8 cx8 ww8 rg8 kp9 bx9 sp9 r89 r99 r129 r139 r149 r159
    ax9 cx9 ww9 rg9
  have hl0 : E.load 0 2264 8 = BitVec.ofNat 64 (RVKc.c1 (cIn m i).z 0).toNat := by
    rw [load_eq (r := 0) rfl hmR (by decide), ← NewCall0Steps1.toN]
    exact (hX.an 0 (by decide)).2
  have hl1 : E.load 0 2280 8 = BitVec.ofNat 64 (RVKc.c1 (cIn m i).z 1).toNat := by
    rw [load_eq (r := 0) rfl hmR (by decide), ← NewCall0Steps1.toN]
    exact (hX.an 1 (by decide)).2
  have hl2 : E.load 0 2296 8 = BitVec.ofNat 64 (RVKc.c1 (cIn m i).z 2).toNat := by
    rw [load_eq (r := 0) rfl hmR (by decide), ← NewCall0Steps1.toN]
    exact (hX.an 2 (by decide)).2
  have hl3 : E.load 0 2312 8 = BitVec.ofNat 64 (RVKc.c1 (cIn m i).z 3).toNat := by
    rw [load_eq (r := 0) rfl hmR (by decide), ← NewCall0Steps1.toN]
    exact (hX.an 3 (by decide)).2
  have hl4 : E.load 0 2328 8 = BitVec.ofNat 64 (RVKc.c1 (cIn m i).z 4).toNat := by
    rw [load_eq (r := 0) rfl hmR (by decide), ← NewCall0Steps1.toN]
    exact (hX.an 4 (by decide)).2
  have hl5 : E.load 0 2344 8 = BitVec.ofNat 64 (RVKc.c1 (cIn m i).z 5).toNat := by
    rw [load_eq (r := 0) rfl hmR (by decide), ← NewCall0Steps1.toN]
    exact (hX.an 5 (by decide)).2
  have hl6 : E.load 0 2360 8 = BitVec.ofNat 64 (RVKc.c1 (cIn m i).z 6).toNat := by
    rw [load_eq (r := 0) rfl hmR (by decide), ← NewCall0Steps1.toN]
    exact (hX.an 6 (by decide)).2
  have b0 := (RVKc.c1 (cIn m i).z 0).isLt
  have b1 := (RVKc.c1 (cIn m i).z 1).isLt
  have b2 := (RVKc.c1 (cIn m i).z 2).isLt
  have b3 := (RVKc.c1 (cIn m i).z 3).isLt
  have b4 := (RVKc.c1 (cIn m i).z 4).isLt
  have b5 := (RVKc.c1 (cIn m i).z 5).isLt
  have b6 := (RVKc.c1 (cIn m i).z 6).isLt
  have b7 := (RVKc.c1 (cIn m i).z 7).isLt
  by_cases hL : 7 < (cIn m i).z.L
  · obtain ⟨t0, tc0, tc1, tT⟩ := hX.ok hL
    have hbE : E.load 0 592 1 = BitVec.ofNat 64 0 := by
      rw [load_eqN (r := 0) rfl hmR (by decide)]
      exact wordN1_of_word (hmR.shift (by decide)) (by decide) t0
    have hl7 : E.load 0 608 8 = BitVec.ofNat 64 (RVKc.c1 (cIn m i).z 7).toNat := by
      rw [load_eq (r := 0) rfl hmR (by decide), ← NewCall0Steps1.toN]
      exact tc1
    walk_open hp w102_7 hwf hX.pc hm [hbE, tag0, hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7] [b0, b1, b2, b3, b4, b5,
        b6, b7] as st1 hm1 hc1 hpc1
    · tag_off hc1 [hbE, tag0]
    · -- every high limb zero: `malloc(48)`
      have z0 : (RVKc.c1 (cIn m i).z 0).toNat = 0 := by leaf_only hc1 [hbE, tag0, hl0, hl1, hl2, hl3, hl4, hl5, hl6,
          hl7] [b0, b1, b2, b3, b4, b5, b6, b7]
      have z1 : (RVKc.c1 (cIn m i).z 1).toNat = 0 := by leaf_only hc1 [hbE, tag0, hl0, hl1, hl2, hl3, hl4, hl5, hl6,
          hl7] [b0, b1, b2, b3, b4, b5, b6, b7]
      have z2 : (RVKc.c1 (cIn m i).z 2).toNat = 0 := by leaf_only hc1 [hbE, tag0, hl0, hl1, hl2, hl3, hl4, hl5, hl6,
          hl7] [b0, b1, b2, b3, b4, b5, b6, b7]
      have z3 : (RVKc.c1 (cIn m i).z 3).toNat = 0 := by leaf_only hc1 [hbE, tag0, hl0, hl1, hl2, hl3, hl4, hl5, hl6,
          hl7] [b0, b1, b2, b3, b4, b5, b6, b7]
      have z4 : (RVKc.c1 (cIn m i).z 4).toNat = 0 := by leaf_only hc1 [hbE, tag0, hl0, hl1, hl2, hl3, hl4, hl5, hl6,
          hl7] [b0, b1, b2, b3, b4, b5, b6, b7]
      have z5 : (RVKc.c1 (cIn m i).z 5).toNat = 0 := by leaf_only hc1 [hbE, tag0, hl0, hl1, hl2, hl3, hl4, hl5, hl6,
          hl7] [b0, b1, b2, b3, b4, b5, b6, b7]
      have z6 : (RVKc.c1 (cIn m i).z 6).toNat = 0 := by leaf_only hc1 [hbE, tag0, hl0, hl1, hl2, hl3, hl4, hl5, hl6,
          hl7] [b0, b1, b2, b3, b4, b5, b6, b7]
      have z7 : (RVKc.c1 (cIn m i).z 7).toNat = 0 := by leaf_only hc1 [hbE, tag0, hl0, hl1, hl2, hl3, hl4, hl5, hl6,
          hl7] [b0, b1, b2, b3, b4, b5, b6, b7]
      have hf1 := frR hm1 hwf ww1 (r := 0) rfl (by decide)
      have hr : w102_7.S1.regions[0]? = some 3392 := by rw [rg1]; rfl
      have hY1 : ∀ q : BitVec 64, (∃ p ∈ [((0 : Nat), (8 : Nat), (16 : Nat)), ((0 : Nat), (2368 : Nat), (2384 : Nat))],
          (R m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (R m).toNat + p.2.2) →
          q.toNat < (R m).toNat + 16 ∨ (R m).toNat + 2368 ≤ q.toNat ∧ q.toNat < (R m).toNat + 2384 :=
        fun q ⟨p, hp, h1, h2⟩ => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl <;> dsimp only at h1 h2 <;> omega
      have hA1 : Ann m i 8 st1.data.dmem := hX.an.snoc hpre (by decide) hf1
        (fun q hq => by have := hY1 q hq; omega) (by
          show word st1.data.dmem (R m + BitVec.ofNat 64 2368) = _
          rw [Sym.Match.word hm1 hwf hr rfl (by decide), la1]
          show E.load 0 600 8 = _
          rw [load_eq (r := 0) rfl hmR (by decide)]
          exact tc0) (by
          show word st1.data.dmem (R m + BitVec.ofNat 64 2376) = _
          rw [Sym.Match.word hm1 hwf hr rfl (by decide), lb1]
          show E.load 0 608 8 = _
          rw [load_eq (r := 0) rfl hmR (by decide)]
          exact tc1)
      have hT1 : TM m i (annS m i 8, 8, 0) st1.data.dmem := tT.keep hpre hf1 fun q hq => by have := hY1 q hq; omega
      have hr15 : st1.data.regs.get64 .r15 = RVKc.c0 (cIn m i).z 0 := by
        rw [reg_of hm1 r151]
        show E.load 0 2256 8 = _
        rw [load_eq (r := 0) rfl hmR (by decide)]
        exact (hX.an 0 (by decide)).1
      refine mc_call hmal hpre hX.cb (lim := [(0, 8, 16), (0, 2368, 2384)]) (by decide) hf1 (hm1.kept hwf) hm1.df
        ((reg_of hm1 sp1).trans (eval_ptr rfl 8)) (n := 48) (by decide) (by decide) ((reg_of hm1 di1).trans (by rfl))
        hpc1 fun st2 hpc2 hB2 hcs hFB hnz hf2 => .done _ (.inr (.inr ⟨hpc2, hB2,
          (hcs .r12 rfl).trans ((reg_of hm1 r121).trans (eval_ptr rfl 1232)),
          (hcs .r13 rfl).trans ((reg_of hm1 r131).trans (eval_ptr rfl 1247)),
          (hcs .rbp rfl).trans ((reg_all hm1 kp1 (q := .rbp) (by simp)).trans hX.rbp),
          (hcs .r14 rfl).trans ((reg_all hm1 kp1 (q := .r14) (by simp)).trans hX.r14), by omega,
          hT1.keep hpre hf2 (fun q hq => by omega), hA1.keep hpre (by decide) hf2 (fun q hq => by omega),
          fun k hk => BitVec.eq_of_toNat_eq (by
            show _ = 0
            rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega) with
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption),
          (hcs .r15 rfl).trans hr15, hFB, hnz, (w40_keep hpre hf2 fun q hq => by omega).trans
            ((w40_keep hpre hf1 fun q hq => by have := hY1 q hq; omega).trans hX.w40)⟩))
    · -- the high limb 7 nonzero
      have hne : (RVKc.c1 (cIn m i).z 7).toNat ≠ 0 := by leaf_only hc1 [hbE, tag0, hl0, hl1, hl2, hl3, hl4, hl5,
          hl6, hl7] [b0, b1, b2, b3, b4, b5, b6, b7]
      have hsp : rspOf st1.data = SP m := (reg_of hm1 sp2).trans (eval_ptr rfl 16)
      exact .done _ (.inl (toJ hpc1 (cb_walk hpre hX.cb hm1 hwf ww2 rfl (by decide) hsp)
        ((reg_of hm1 r122).trans (eval_ptr rfl 1232)) ((reg_of hm1 r132).trans (eval_ptr rfl 1247))
        ((reg_all hm1 kp2 (q := .rbp) (by simp)).trans hX.rbp) ((reg_of hm1 r152).trans (by rfl))
        ((reg_of hm1 r82).trans (by rfl)) (chRes_none (rpl_hi (by omega) fun hall => hne (by
          rw [hall 7 (by simp)]; rfl)))))
    · -- the high limb 6 nonzero
      have hne : (RVKc.c1 (cIn m i).z 6).toNat ≠ 0 := by leaf_only hc1 [hbE, tag0, hl0, hl1, hl2, hl3, hl4, hl5,
          hl6, hl7] [b0, b1, b2, b3, b4, b5, b6, b7]
      have hsp : rspOf st1.data = SP m := (reg_of hm1 sp3).trans (eval_ptr rfl 16)
      exact .done _ (.inl (toJ hpc1 (cb_walk hpre hX.cb hm1 hwf ww3 rfl (by decide) hsp)
        ((reg_of hm1 r123).trans (eval_ptr rfl 1232)) ((reg_of hm1 r133).trans (eval_ptr rfl 1247))
        ((reg_all hm1 kp3 (q := .rbp) (by simp)).trans hX.rbp) ((reg_of hm1 r153).trans (by rfl))
        ((reg_of hm1 r83).trans (by rfl)) (chRes_none (rpl_hi (by omega) fun hall => hne (by
          rw [hall 6 (by simp)]; rfl)))))
    · -- the high limb 5 nonzero
      have hne : (RVKc.c1 (cIn m i).z 5).toNat ≠ 0 := by leaf_only hc1 [hbE, tag0, hl0, hl1, hl2, hl3, hl4, hl5,
          hl6, hl7] [b0, b1, b2, b3, b4, b5, b6, b7]
      have hsp : rspOf st1.data = SP m := (reg_of hm1 sp4).trans (eval_ptr rfl 16)
      exact .done _ (.inl (toJ hpc1 (cb_walk hpre hX.cb hm1 hwf ww4 rfl (by decide) hsp)
        ((reg_of hm1 r124).trans (eval_ptr rfl 1232)) ((reg_of hm1 r134).trans (eval_ptr rfl 1247))
        ((reg_all hm1 kp4 (q := .rbp) (by simp)).trans hX.rbp) ((reg_of hm1 r154).trans (by rfl))
        ((reg_of hm1 r84).trans (by rfl)) (chRes_none (rpl_hi (by omega) fun hall => hne (by
          rw [hall 5 (by simp)]; rfl)))))
    · -- the high limb 4 nonzero
      have hne : (RVKc.c1 (cIn m i).z 4).toNat ≠ 0 := by leaf_only hc1 [hbE, tag0, hl0, hl1, hl2, hl3, hl4, hl5,
          hl6, hl7] [b0, b1, b2, b3, b4, b5, b6, b7]
      have hsp : rspOf st1.data = SP m := (reg_of hm1 sp5).trans (eval_ptr rfl 16)
      exact .done _ (.inl (toJ hpc1 (cb_walk hpre hX.cb hm1 hwf ww5 rfl (by decide) hsp)
        ((reg_of hm1 r125).trans (eval_ptr rfl 1232)) ((reg_of hm1 r135).trans (eval_ptr rfl 1247))
        ((reg_all hm1 kp5 (q := .rbp) (by simp)).trans hX.rbp) ((reg_of hm1 r155).trans (by rfl))
        ((reg_of hm1 r85).trans (by rfl)) (chRes_none (rpl_hi (by omega) fun hall => hne (by
          rw [hall 4 (by simp)]; rfl)))))
    · -- the high limb 3 nonzero
      have hne : (RVKc.c1 (cIn m i).z 3).toNat ≠ 0 := by leaf_only hc1 [hbE, tag0, hl0, hl1, hl2, hl3, hl4, hl5,
          hl6, hl7] [b0, b1, b2, b3, b4, b5, b6, b7]
      have hsp : rspOf st1.data = SP m := (reg_of hm1 sp6).trans (eval_ptr rfl 16)
      exact .done _ (.inl (toJ hpc1 (cb_walk hpre hX.cb hm1 hwf ww6 rfl (by decide) hsp)
        ((reg_of hm1 r126).trans (eval_ptr rfl 1232)) ((reg_of hm1 r136).trans (eval_ptr rfl 1247))
        ((reg_all hm1 kp6 (q := .rbp) (by simp)).trans hX.rbp) ((reg_of hm1 r156).trans (by rfl))
        ((reg_of hm1 r86).trans (by rfl)) (chRes_none (rpl_hi (by omega) fun hall => hne (by
          rw [hall 3 (by simp)]; rfl)))))
    · -- the high limb 2 nonzero
      have hne : (RVKc.c1 (cIn m i).z 2).toNat ≠ 0 := by leaf_only hc1 [hbE, tag0, hl0, hl1, hl2, hl3, hl4, hl5,
          hl6, hl7] [b0, b1, b2, b3, b4, b5, b6, b7]
      have hsp : rspOf st1.data = SP m := (reg_of hm1 sp7).trans (eval_ptr rfl 16)
      exact .done _ (.inl (toJ hpc1 (cb_walk hpre hX.cb hm1 hwf ww7 rfl (by decide) hsp)
        ((reg_of hm1 r127).trans (eval_ptr rfl 1232)) ((reg_of hm1 r137).trans (eval_ptr rfl 1247))
        ((reg_all hm1 kp7 (q := .rbp) (by simp)).trans hX.rbp) ((reg_of hm1 r157).trans (by rfl))
        ((reg_of hm1 r87).trans (by rfl)) (chRes_none (rpl_hi (by omega) fun hall => hne (by
          rw [hall 2 (by simp)]; rfl)))))
    · -- the high limb 1 nonzero
      have hne : (RVKc.c1 (cIn m i).z 1).toNat ≠ 0 := by leaf_only hc1 [hbE, tag0, hl0, hl1, hl2, hl3, hl4, hl5,
          hl6, hl7] [b0, b1, b2, b3, b4, b5, b6, b7]
      have hsp : rspOf st1.data = SP m := (reg_of hm1 sp8).trans (eval_ptr rfl 16)
      exact .done _ (.inl (toJ hpc1 (cb_walk hpre hX.cb hm1 hwf ww8 rfl (by decide) hsp)
        ((reg_of hm1 r128).trans (eval_ptr rfl 1232)) ((reg_of hm1 r138).trans (eval_ptr rfl 1247))
        ((reg_all hm1 kp8 (q := .rbp) (by simp)).trans hX.rbp) ((reg_of hm1 r158).trans (by rfl))
        ((reg_of hm1 r88).trans (by rfl)) (chRes_none (rpl_hi (by omega) fun hall => hne (by
          rw [hall 1 (by simp)]; rfl)))))
    · -- the high limb 0 nonzero
      have hne : (RVKc.c1 (cIn m i).z 0).toNat ≠ 0 := by leaf_only hc1 [hbE, tag0, hl0, hl1, hl2, hl3, hl4, hl5,
          hl6, hl7] [b0, b1, b2, b3, b4, b5, b6, b7]
      have hsp : rspOf st1.data = SP m := (reg_of hm1 sp9).trans (eval_ptr rfl 16)
      exact .done _ (.inl (toJ hpc1 (cb_walk hpre hX.cb hm1 hwf ww9 rfl (by decide) hsp)
        ((reg_of hm1 r129).trans (eval_ptr rfl 1232)) ((reg_of hm1 r139).trans (eval_ptr rfl 1247))
        ((reg_all hm1 kp9 (q := .rbp) (by simp)).trans hX.rbp) ((reg_of hm1 r159).trans (by rfl))
        ((reg_of hm1 r89).trans (by rfl)) (chRes_none (rpl_hi (by omega) fun hall => hne (by
          rw [hall 0 (by simp)]; rfl)))))
  · have hbE : E.load 0 592 1 = BitVec.ofNat 64 1 := by
      rw [load_eqN (r := 0) rfl hmR (by decide)]
      exact wordN1_of_word (hmR.shift (by decide)) (by decide) (hX.er (by omega))
    walk_open hp w102_7 hwf hX.pc hm [hbE, tag1] [] as st1 hm1 hc1 hpc1
    all_goals try (tag_off hc1 [hbE, tag1]; done)
    have hsp : rspOf st1.data = SP m := (reg_of hm1 sp0).trans (eval_ptr rfl 16)
    exact .done _ (.inl (toJ hpc1 (cb_dmem hX.cb (hm1.dmem_eq hwf mem0) hm1.df hsp)
      ((reg_of hm1 r120).trans (eval_ptr rfl 1232)) ((reg_of hm1 r130).trans (eval_ptr rfl 1247))
      ((reg_all hm1 kp0 (q := .rbp) (by simp)).trans hX.rbp) ((reg_of hm1 r150).trans (by rfl))
      ((reg_of hm1 r80).trans (by rfl)) (chRes_none (rpl_short (by omega)))))

/-- **From 102**: the step by the iteration. -/
theorem s102 {k : Nat} (hp : Placed code k) (hmal : Spec (Labels.label "malloc") MallocPre (Success MallocPost)) :
    S102 k := by
  intro m hpre _ i d0 j st _ hX
  have hj := hX.j8
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s102_0 hp hpre hX
  · exact s102_1 hp hpre hX
  · exact s102_2 hp hpre hX
  · exact s102_3 hp hpre hX
  · exact s102_4 hp hpre hX
  · exact s102_5 hp hpre hX
  · exact s102_6 hp hpre hX
  · exact s102_7 hp hmal hpre hX

end

end X86.Pilot.NewCall0CSteps4
