module

public import X86.Pilot.GetOrInsertAlloc

/-!
# `cpu::hints::WordMap::get_or_insert`'s zeroing loop

From `__rust_alloc`'s return, `wB` to the zeroing loop's head (`fromAlloc`); a turn (`wZ`) zeroes slot `i`'s tag, then
the next head or, after the last, the header written and the rehash loop's head with no slot put back (`zTurn`).
-/

namespace X86.Pilot.GetOrInsert

open X86.Sym X86.Code.F.Get_or_insert_9a0e55ef X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
  X86.Pilot.GetOrInsertOk X86.Cfg

@[expose] public section

/-- A loop counter's test `r - 1 != 0`, `r = v ≥ 1`. -/
theorem dec_test [Labels] {E : Env} (r : Reg64) {v : Nat} (hv : E.regs r = BitVec.ofNat 64 v) (h1 : 1 ≤ v)
    (h2 : v < 2 ^ 64) {b : Bool}
    (h : (SBool.not (SBool.cmp .eq .W64 (.bin .sub .W64 (.reg r) (.lit 1)) (.lit 0))).eval E = b) :
    b = true ↔ v ≠ 1 := by
  simp only [SBool.eval, Sym.eval, eqN, BinOp.apply, low_W64, ext_W64, hv] at h
  rw [← h, BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

section
variable [AllocModel]

/-- The new block's numbers. -/
structure NQ (m : MachineData) (Q : BitVec 64) : Prop where
  geo : Geo m
  sz16 : 16 ≤ szOf m
  sz63 : 24 * szOf m < 2 ^ 63
  qnw : Q.toNat + 24 * szOf m ≤ 2 ^ 64
  qW : Q.toNat + 24 * szOf m ≤ (WR 160 m).toNat ∨ (WR 160 m).toNat + (stack + 200) ≤ Q.toNat
  qh : Q.toNat + 24 * szOf m ≤ (selfOf m).toNat ∨ (selfOf m).toNat + 32 ≤ Q.toNat
  qG : Q.toNat + 24 * szOf m ≤ base.toNat ∨ base.toNat + size ≤ Q.toNat
  hnw : (selfOf m).toNat + 32 ≤ 2 ^ 64
  hW : (selfOf m).toNat + 32 ≤ (WR 160 m).toNat ∨ (WR 160 m).toNat + (stack + 200) ≤ (selfOf m).toNat
  hG : (selfOf m).toNat + 32 ≤ base.toNat ∨ base.toNat + size ≤ (selfOf m).toNat
  bnw : base.toNat + size ≤ 2 ^ 64
  kG : (WR 160 m).toNat + (stack + 200) ≤ base.toNat ∨ base.toNat + size ≤ (WR 160 m).toNat

theorem nq_of {m : MachineData} (hpre : Pre m) {Q : BitVec 64} {d : DataMem} (hF : Fresh m.dmem d Q (24 * szOf m)) :
    NQ m Q := by
  have hsz : 16 ≤ szOf m ∧ 24 * szOf m < 2 ^ 63 := by
    have := hpre.big
    unfold szOf newSize magic at *
    omega
  have a1 := AllocZeroed.fresh_apart hF (by omega) hpre.stk.wMap (by omega) hpre.stk.wNw
  have a2 := AllocZeroed.fresh_apart hF (by omega) hpre.hMap (by omega) hpre.hNw
  have a3 := hF.2.2.2
  have qnw := hF.1
  have hnw := hpre.hNw
  have hW := hpre.hW
  have hG := hpre.hG
  have b0 := base_nw (self := ‹AllocModel›)
  have kG := hpre.stk.wG
  unfold Apart at a1 a2 a3 hW hG kG
  unfold NoWrap at qnw hnw b0
  exact ⟨hpre.geo, hsz.1, hsz.2, qnw, by omega, a2, a3, hnw, hW, hG, b0, by omega⟩

variable [XHostV]

omit [XHostV] in
theorem EB_wf {m : MachineData} (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem) : (EB m d).WF := by
  have g := hpre.geo
  have gg := g.g
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  have hw := hpre.hW
  have hnw := hpre.hNw
  unfold Apart at hw
  unfold NoWrap at hnw
  have m0 := (stk hpre hk (b := G m) (n := 176) (by omega) (by omega)).1
  have m1 := hpre.hMap.of_kept hk
  env_auto

/-- **To the zeroing loop**: from `__rust_alloc`'s return, `wB` to the head of slot 0. -/
theorem fromAlloc {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {Q : BitVec 64}
    {st : MachineState} (hA : AfterAlloc m Q st.data) (hpc : st.pc = Host.addrOf (k + 34)) :
    Eventually (stepX) (ZH k m Q 0) st := by
  have N := nq_of hpre hA.fresh
  have g := N.geo
  have gg := g.g
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  have gal := g.al
  have hk := hA.cf.kept
  have hwf := EB_wf hpre hk
  have hm : Match (EB m st.data) SB st.data := by match_auto using [SB] [hA.rsp, hA.r14]
  ok_split wB_ok with e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11
  have hp0 := hA.p0
  walk_leaves hp wB hwf hpc hm []
  · exfalso
    have h := (FromElemUsize.zero_test .rax true hc.1).mp rfl
    exact hp0 (hA.rax ▸ h)
  · have hf := frR hm' hwf e10 (r := 0) rfl rfl
    have hk' := hm'.kept hwf
    have hm0 := (stk hpre hk (b := G m) (n := 176) (by omega) (by omega)).1
    have hW : ∀ o, o + 8 ≤ 176 → word st'.data.dmem (G m + BitVec.ofNat 64 o) =
        (loadSym wB.S1.mem 0 o 8).eval (EB m st.data) := fun o ho =>
      hm'.word hwf (r := 0) (sz := 176) (by rw [e11]; rfl) rfl ho
    have hlv : ∀ q, live st'.data.dmem q = live st.data.dmem q := live_eq hf fun j hj ⟨pr, hpr, h1, h2⟩ => by
      have kG := N.kG
      have bnw := N.bnw
      rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl | rfl <;> dsimp only at h1 h2 <;> omega
    refine .done _ ⟨hpc', hA.gr, by have := N.sz16; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      X86.Cfg.CallFrame.walk1 (st := st') (r := 0) (sz := 176) hA.cf hm' hwf e10 rfl rfl rfl, ?_, ?_, ?_, ?_, ?_,
      hp0, ⟨hA.fresh.1, hA.fresh.2.1, hA.fresh.2.2.1.of_kept hk', hA.fresh.2.2.2⟩,
      ⟨by rw [hlv]; exact hA.adds.1, fun q hq => (hlv q).trans (hA.adds.2 q hq), hA.adds.3⟩,
      fun j hj => absurd hj (Nat.not_lt_zero _), (hA.frame.trans hf).mono fun q hq => ?_⟩
    · rw [Nat.mul_zero, add_ofNat_zero]
      exact (reg_all hm' e4 (by simp)).trans hA.rax
    · rw [Nat.sub_zero]
      exact (reg_of hm' e1).trans hA.r12
    · exact (reg_all hm' e4 (by simp)).trans hA.rbx
    · exact (reg_all hm' e4 (by simp)).trans hA.r12
    · exact (reg_all hm' e4 (by simp)).trans hA.r13
    · exact (reg_of hm' e3).trans (by rw [show (Sym.ptr 1 0).eval (EB m st.data) = selfOf m from ptr0 rfl])
    · exact (reg_all hm' e4 (by simp)).trans hA.r15
    · exact (reg_of hm' e2).trans (eval_ptr rfl 16)
    · rw [match_wordN hm' hwf (r := 0) (sz := 176) (by rw [e11]; rfl) rfl (by decide) (by decide), e8]
      show UnOp.apply .trunc .W32 (reg st.data .rbx) = _
      rw [hA.rbx]
      exact trunc_trunc _
    · rw [hW 32 (by decide), e9]
      exact hA.r15
    · refine (hf.word fun j hj hx => ?_).trans hA.w48
      obtain ⟨pr, hpr, h1, h2⟩ := hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
        at h1 h2
      rcases hpr with rfl | rfl | rfl <;> dsimp only at h1 h2 <;> omega
    · rw [hW 72 (by decide), e7]
      exact hA.r12
    · rw [hW 80 (by decide), e6]
      exact hA.rax
    · rcases hq with hq | ⟨pr, hpr, h1, h2⟩
      · exact hq
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
        refine .inr (.inr ((inRange_iff (hpre.stk.wNw.mono (by omega))).mpr ⟨?_, ?_⟩)) <;>
          rcases hpr with rfl | rfl | rfl <;> dsimp only at h1 h2 <;> omega

end

end

end X86.Pilot.GetOrInsert
