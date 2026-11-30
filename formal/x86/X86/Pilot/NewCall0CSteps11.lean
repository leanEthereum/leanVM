module

public import X86.Pilot.NewCall0CSteps10
import all X86.Pilot.NewCall0CW1296
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`: the stack's words (1296), the loop's exit

`s1296_5`: the last table added, `stack_log = max(16, log2_ceil(words))`; above 30 the replay fails (`rpl_sl`), to
the heights' free (1615); else the heights, `stack_log` and `heights[5]` in the frame and `skip_scalars(2)` (the
root), to 1323. `s1296`: the step by the iteration.
-/

namespace X86.Pilot.NewCall0CSteps11

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0CCuts X86.Pilot.NewCall0CComp X86.Pilot.NewCall0CKit
  X86.Pilot.NewCall0CW1296 X86.Pilot.NewCall0CModel X86.Pilot.NewCall0XKit X86.Pilot.NewCall0CSteps10

@[expose] public section

variable [AllocModel] [XHost]

omit [AllocModel] [XHost] in
/-- The walk's frame writes before `skip_scalars`. -/
theorem inLim4 {m : MachineData} {q : BitVec 64}
    (h : InLim m [(0, 8, 16), (0, 32, 40), (0, 48, 56), (0, 96, 104)] q) :
    (R m).toNat + 8 ≤ q.toNat ∧ q.toNat < (R m).toNat + 16 ∨ (R m).toNat + 32 ≤ q.toNat ∧ q.toNat < (R m).toNat + 40 ∨
      (R m).toNat + 48 ≤ q.toNat ∧ q.toNat < (R m).toNat + 56 ∨
      (R m).toNat + 96 ≤ q.toNat ∧ q.toNat < (R m).toNat + 104 := by
  obtain ⟨p, hp, h1, h2⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> dsimp only at h1 h2 <;> omega

/-- **Iteration 5**: the loop's exit, the range check, `skip_scalars(2)`. -/
theorem s1296_5 {k : Nat} (hp : Placed code k)
    (hsk : Spec (Labels.label X86.Code.F.Skip_scalars.sym) SkipScalars.PreImg SkipScalars.Post) {m : MachineData}
    (hpre : Pre m) (hc : PC m) {i : Nat} {d0 : DataMem} {st : MachineState} (h0 : M0 m i d0)
    (hX : X1296 k m i d0 5 st) :
    Eventually (stepX) (fun st => X1296 k m i d0 (5 + 1) st ∨ X1615 k m i d0 st ∨ X1323 k m i d0 st) st := by
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  let E := Env.ofMachine st.data [(R m, 3392), (st.data.regs.get64 .rdi, 48), (KeccakF.tbl swL, 48)] (fun _ => 0)
    (Host.addrOf (k + 1323)).toBitVec
  have hwf : E.WF := env1296 hpre hc hX _
  have hm : Match E S1296_5 st.data := m1296 hpre hX _
  have ha : (accS 40).eval E = BitVec.ofNat 64 (wsum (cIn m i) 6) := acc1296 hpre hc h0 hX _
  have hW : wsum (cIn m i) 6 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (wsum_le (by have := hX.lm; omega) hX.lb.2 hX.ck (by decide)) (by decide)
  ok_split w1296_5_ok with kp0 sp0 r130 mem0 rg0 kp1 cx1 si1 di1 sp1 r131 r141 ra1 w32 w48 w96 ww1 rg1
  walk_open hp w1296_5 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- `stack_log` above 30: the replay fails, to the heights' free
    have h := hc1.1
    change (ckS (accS 40)).eval E = true at h
    rw [ckS_eval, ha, ofNat_lt hW] at h
    have hsl : 30 < lc (wsum (cIn m i) 6) := of_decide_eq_true h
    have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem0
    have hsp : rspOf st1.data = SP m := (reg_of hm1 sp0).trans (eval_ptr rfl 16)
    have hbx : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx := reg_all hm1 kp0 (q := .rbx) (by simp)
    have hdi : st1.data.regs.get64 .rdi = st.data.regs.get64 .rdi := reg_all hm1 kp0 (q := .rdi) (by simp)
    exact .done _ (.inr (.inl ⟨hpc1, cb_dmem hX.cb he hm1.df hsp, (reg_of hm1 r130).trans (eval_ptr rfl 1247),
      (reg_all hm1 kp0 (q := .rbp) (by simp)).trans hX.rbp,
      chRes_none (rpl_sl hX.l8 hX.hi0 hX.rt hX.pw hX.lm hX.ck hX.lb hsl), by rw [he, hbx]; exact hX.blk,
      by rw [he, hdi]; exact hX.hb, by rw [hbx, hdi]; exact hX.ap⟩))
  · -- `stack_log` 16 to 30: `skip_scalars(2)`
    have h := hc1.1
    change (ckS (accS 40)).eval E = false at h
    rw [ckS_eval, ha, ofNat_lt hW] at h
    have hsl : lc (wsum (cIn m i) 6) ≤ 30 := by
      have := of_decide_eq_false h
      omega
    have hf1 := frR hm1 hwf ww1 (r := 0) rfl (by decide)
    have hr0 : w1296_5.S1.regions[0]? = some 3392 := by rw [rg1]; rfl
    have ww : ∀ o, o + 8 ≤ 3392 → word st1.data.dmem (R m + BitVec.ofNat 64 o) =
        (loadSym w1296_5.S1.mem 0 o 8).eval E := fun o ho => Sym.Match.word hm1 hwf hr0 rfl ho
    have hbx1 : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx := reg_all hm1 kp1 (q := .rbx) (by simp)
    refine sk_call hsk hpre hc h0 hX.cb hX.tm (lim := [(0, 8, 16), (0, 32, 40), (0, 48, 56), (0, 96, 104)])
      (by decide) hf1 (hm1.kept hwf) hm1.df ((reg_of hm1 sp1).trans (eval_ptr rfl 8))
      ((reg_of hm1 di1).trans (eval_ptr rfl 1232)) ((reg_of hm1 si1).trans rfl) (by decide) hpc1
      fun st2 hpc2 hB2 hcs hf2 hf12 hk2 hlv2 hok her => .done _ (.inr (.inr ?_))
    have hbx2 : st2.data.regs.get64 .rbx = st.data.regs.get64 .rbx := (hcs .rbx rfl).trans hbx1
    -- a word the walk wrote, through the call
    have k12 : ∀ o, 16 ≤ o → o + 8 ≤ 1232 →
        word st2.data.dmem (R m + BitVec.ofNat 64 o) = word st1.data.dmem (R m + BitVec.ofNat 64 o) :=
      fun o h1 h2 => keepW hf12 (by rw [r_off hpre (by omega)]; omega) fun q hq => by
        unfold SkW at hq
        rw [r_off hpre (by omega)]
        omega
    -- a word the walk did not write, through the walk and the call
    have k02 : ∀ o, 16 ≤ o → o + 8 ≤ 1232 → (o + 8 ≤ 32 ∨ 40 ≤ o) → (o + 8 ≤ 48 ∨ 56 ≤ o) →
        (o + 8 ≤ 96 ∨ 104 ≤ o) →
        word st2.data.dmem (R m + BitVec.ofNat 64 o) = word st.data.dmem (R m + BitVec.ofNat 64 o) :=
      fun o h1 h2 h3 h4 h5 => keepW hf2 (by rw [r_off hpre (by omega)]; omega) fun q hq => by
        rw [r_off hpre (by omega)]
        rcases hq with hq | hq
        · have := inLim4 hq
          omega
        · unfold SkW at hq
          omega
    -- a byte of a fresh block, through the walk and the call
    have kf : ∀ {p : BitVec 64}, FB d0 st.data.dmem p 48 → ∀ o, o + 8 ≤ 48 →
        word st2.data.dmem (p + BitVec.ofNat 64 o) = word st.data.dmem (p + BitVec.ofNat 64 o) := by
      intro p hF o ho
      have hnw := hF.nw
      unfold NoWrap at hnw
      refine keepW hf2 (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun q hq => ?_
      rw [toNat_add_ofNat _ _ (by omega)]
      refine Classical.byContradiction fun hc => ?_
      have hin : InRange p 48 q := by rw [inRange_iff hnw]; omega
      have := fresh_win hpre hX.cb hF.fresh hin
      rcases hq with hq | hq
      · have := inLim4 hq
        omega
      · unfold SkW at hq
        omega
    have h32 : word st2.data.dmem (R m + BitVec.ofNat 64 32) = st.data.regs.get64 .rdi := by
      rw [k12 32 (by decide) (by decide), ww 32 (by decide), w32]
      rfl
    have hhw : ∀ k < 6, word st2.data.dmem (st.data.regs.get64 .rdi + BitVec.ofNat 64 (8 * k)) =
        BitVec.ofNat 64 (hsM (cIn m i).z k) := fun k hk => by
      rw [kf hX.hb (8 * k) (by omega)]
      exact hX.hw k hk
    refine ⟨hpc2, hB2, (hcs .r13 rfl).trans ((reg_of hm1 r131).trans (eval_ptr rfl 1247)),
      (hcs .r14 rfl).trans ((reg_of hm1 r141).trans (eval_ptr rfl 1232)),
      (hcs .rbp rfl).trans ((reg_all hm1 kp1 (q := .rbp) (by simp)).trans hX.rbp), hok, her,
      ⟨(hcs .rbp rfl).trans ((reg_all hm1 kp1 (q := .rbp) (by simp)).trans hX.rbp),
        (hcs .r12 rfl).trans ((reg_all hm1 kp1 (q := .r12) (by simp)).trans hX.r12), hX.l8, hX.hi0, hX.rt, hX.pw,
        hX.lm, hX.lb, hX.ck, hsl, fun k hk => ?_, by rw [hbx2]; exact hX.blk.keep hk2 (congrFun hlv2 _),
        by rw [h32]; exact hX.hb.keep hk2 (congrFun hlv2 _), by rw [hbx2, h32]; exact hX.ap, by rw [h32]; exact hhw,
        ?_, ?_, by rw [k02 64 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hX.w64,
        by rw [k02 72 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hX.w72,
        by rw [k02 40 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hX.w40⟩⟩
    · rw [hbx2, kf hX.blk (8 * k) (by omega)]
      exact hX.rw k hk
    · rw [k12 48 (by decide) (by decide), ww 48 (by decide), w48, slS_eval, ha, ofNat_lt hW]
      rfl
    · rw [k12 96 (by decide) (by decide), ww 96 (by decide), w96]
      exact hX.rsi

/-- **From 1296**: the step by the iteration. -/
theorem s1296 {k : Nat} (hp : Placed code k)
    (hsk : Spec (Labels.label X86.Code.F.Skip_scalars.sym) SkipScalars.PreImg SkipScalars.Post) : S1296 k := by
  intro m hpre hc i d0 j st h0 hX
  have hj := hX.c6
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s1296_0 hp hpre hc h0 hX
  · exact s1296_1 hp hpre hc h0 hX
  · exact s1296_2 hp hpre hc h0 hX
  · exact s1296_3 hp hpre hc h0 hX
  · exact s1296_4 hp hpre hc h0 hX
  · exact s1296_5 hp hsk hpre hc h0 hX

end

end X86.Pilot.NewCall0CSteps11
