module

public import X86.Pilot.DlogTail

/-!
# `GPow::dlog`: the giant steps' turn

`tailStep`: from `At60`, `w60` to the return (a hit, or the last miss) or to the head at the next step.
-/

namespace X86.Pilot.Dlog

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.GetOrInsert X86.Pilot.GPowX X86.Cfg X86.Code.F.Dlog_53c7eb9e
  X86.Pilot.DlogWalks X86.Pilot.RustAllocKit

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- **A giant step's end**: the return, or the head at step `a + 1` with `y` times the giant step. -/
theorem tailStep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {B : BitVec 64} {a : Nat}
    {y : BitVec 64} {st : MachineState} (hH : At60 k m B a y st) :
    Eventually (stepX) (fun st' => Ret m st' ∨ At54 k m B (a + 1) (XmulXAt.mulF64 y giantM) st') st := by
  have g := hpre.geo
  have gf := g.f
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  have hk0 := hH.mem.gl.kp
  obtain ⟨fM, fN⟩ := hpre.frame hH.cf.kept
  have rM : Mapped st.data.dmem (retP m) 32 := hpre.rMap.of_kept hk0
  have rN := hpre.rNw
  have hM := hH.mem
  have bM := hM.ok.map
  have bW := hM.ok.nw
  have hRF : Apart (retP m) 32 (F m) 104 := by
    have := hpre.rW
    unfold Apart at this ⊢
    omega
  have hBF : Apart B 40 (F m) 104 := by
    have := hM.aw.b
    unfold Apart at this ⊢
    omega
  have hBR := hM.ar.b
  have fN' := fN
  have rN' := rN
  have bW' := bW
  have hRF' := hRF
  have hBF' := hBF
  have hBR' := hBR
  try unfold NoWrap at fN'
  try unfold NoWrap at rN'
  try unfold NoWrap at bW'
  unfold Apart at hRF' hBF' hBR'
  let E := Env.ofMachine st.data [(F m, 104), (retP m, 32), (B, 40)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hl8 : (Env.ofMachine st.data [(F m, 104), (retP m, 32), (B, 40)] (fun _ => 0) 0).load 0 8 8 = retP m := by
    rw [load_eq (r := 0) rfl fM (by decide)]
    exact hH.cf.words (8, reg m .rdi) (by simp [ws])
  have hr12 : st.data.regs.get64 .r12 = B := hH.r12
  have hm : Match E S60 st.data := by match_auto using [S60] [hH.rsp, hl8, hr12]
  ok_split w60_ok with p1 p2 p3 p4 p5 p6 p7 p8 q1 q2 q3 q4 q5 q6 s1 s2 s3 s4 s5 s6
  have hrax : st.data.regs.get64 .rax = if (getM babyM y).isSome then 1 else 0 := hH.rax
  have hrbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 a := hH.rbx
  have hr14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (shOf (nbOf m)) := hH.r14
  have hr15 : st.data.regs.get64 .r15 = y := hH.r15
  have hsh64 : shOf (nbOf m) < 64 := Nat.mod_lt _ (by decide)
  have hlt := hH.lt
  have htag : ∀ b, (SBool.not (.cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.lit 1)) (.lit 0))).eval E = b →
      b = (getM babyM y).isSome := fun b h => by
    subst h
    show (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (st.data.regs.get64 .rax) (BitVec.ofNat 64 1))
      (BitVec.ofNat 64 0)) = _
    rw [hrax]
    exact tag_cond _
  have hsh : ∀ b, (SBool.cmp .eq .W64 (.bin .and .W64 (.bin .shr .W64 (.bin .add .W64 (.reg .rbx) (.lit 1)) (.reg .r14))
      (.bin .shr .W64 (.bin .add .W64 (.reg .rbx) (.lit 1)) (.reg .r14))) (.lit 0)).eval E = b →
      b = decide (a + 1 < 2 ^ shOf (nbOf m)) := fun b h => by
    subst h
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BinOp.apply .shr .W64 (BinOp.apply .add .W64
      (st.data.regs.get64 .rbx) (BitVec.ofNat 64 1)) (st.data.regs.get64 .r14)) (BinOp.apply .shr .W64
      (BinOp.apply .add .W64 (st.data.regs.get64 .rbx) (BitVec.ofNat 64 1)) (st.data.regs.get64 .r14)))
      (BitVec.ofNat 64 0) = _
    rw [hrbx, hr14, add1]
    exact shr_cond hsh64 hlt
  have hret : word st.data.dmem (F m + BitVec.ofNat 64 96) = word m.dmem (rspOf m) :=
    hH.cf.words (96, word m.dmem (rspOf m)) (by simp [ws])
  have hb104 : F m + BitVec.ofNat 64 104 = rspOf m + 8#64 := by
    rw [← F96 m, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hpop : ∀ p ∈ pops, p.2 + 8 ≤ 104 ∧ word st.data.dmem (F m + BitVec.ofNat 64 p.2) = m.regs.get64 p.1 := by
    intro p hp
    simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, hH.cf.words (48, reg m .rbx) (by simp [ws])⟩
    · exact ⟨by decide, hH.cf.words (56, reg m .r12) (by simp [ws])⟩
    · exact ⟨by decide, hH.cf.words (64, reg m .r13) (by simp [ws])⟩
    · exact ⟨by decide, hH.cf.words (72, reg m .r14) (by simp [ws])⟩
    · exact ⟨by decide, hH.cf.words (80, reg m .r15) (by simp [ws])⟩
    · exact ⟨by decide, hH.cf.words (88, reg m .rbp) (by simp [ws])⟩
  have hkeep : ∀ q, calleeSaved q = true → q ∉ pops.map Prod.fst → st.data.regs.get64 q = m.regs.get64 q := by
    intro q hq hn
    cases q <;> simp_all [calleeSaved, pops]
  walk_leaves hp w60 hwf hH.pc hm []
  · -- a hit
    have hs := htag _ hc.1
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs.symm
    obtain ⟨hdx0, hv32⟩ := hH.rdx v hv
    have hdx : st.data.regs.get64 .rdx = v := hdx0
    have hf : SameOutside st.data.dmem st'.data.dmem (InRange (retP m) 32) := by
      have h := hm'.sameOutside_range hwf p7 (r := 1) (lo := 0) (hi := 32) rfl rN (by decide)
      rw [BitVec.add_zero] at h
      exact h
    have hk := hm'.kept hwf
    have hw : ∀ o, o + 8 ≤ 32 → word st'.data.dmem (retP m + BitVec.ofNat 64 o) =
        (loadSym w60.S0.mem 1 o 8).eval E := fun o ho => hm'.word hwf (r := 1) (sz := 32) (by rw [p8]; rfl) rfl ho
    have hmd : dlogM (xOf m) (nbOf m) = some (a, v) := by
      rw [← hH.md, show 2 ^ shOf (nbOf m) - a = (2 ^ shOf (nbOf m) - a - 1) + 1 by omega]
      exact gsM_hit hv
    have htr : UnOp.apply .trunc .W32 v = v := by
      apply BitVec.eq_of_toNat_eq
      simp only [UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth]
      omega
    have hres : ResIs st'.data.dmem (retP m) (dlogM (xOf m) (nbOf m)) := by
      rw [hmd]
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h := hw 0 (by decide)
        rw [BitVec.add_zero, p3] at h
        exact h
      · rw [hw 8 (by decide), p4]
        rfl
      · rw [hw 16 (by decide), p5]
        show BinOp.apply .or .W64 (UnOp.apply .trunc .W32 (st.data.regs.get64 .rdx))
          (BinOp.apply .shl .W64 (st.data.regs.get64 .rbx) (BitVec.ofNat 64 17)) = _
        rw [hdx, hrbx, htr]
        simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 17) = 17 from rfl]
        exact BitVec.or_comm _ _
      · rw [hw 24 (by decide), p6]
        show BinOp.apply .shr .W64 (st.data.regs.get64 .rbx) (BitVec.ofNat 64 47) = _
        rw [hrbx]
        simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 47) = 47 from rfl]
        rfl
    obtain ⟨r1, r2, r3, r4, r5⟩ := retRest hpre hM hf hk
    refine .done _ (.inl ⟨exit_ret (r := 0) rfl fM (by decide) hret hpc', exit_rsp hm' (r := 0) rfl p1 hb104,
      hres, r1, r2, r3, r4, r5, exit_saved hm' (r := 0) rfl fM p2 hpop hkeep, hm'.df.trans hH.cf.df⟩)
  · -- a miss, more steps
    have hs := htag _ hc.2.1
    have hnone : getM babyM y = none := Option.not_isSome_iff_eq_none.mp (by rw [← hs]; decide)
    have hmore := hsh _ hc.1
    have ha1 : a + 1 < 2 ^ shOf (nbOf m) := of_decide_eq_true hmore.symm
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf q5
    refine .done _ (.inr ⟨hpc', by rauto [], (reg_all hm' q4 (by simp)).trans hr12, ?_, ?_, ?_,
      (reg_all hm' q4 (by simp)).trans hr14, ?_, ha1, ?_, ⟨hd ▸ hH.cf.words, hm'.df.trans hH.cf.df, hd ▸ hH.cf.kept⟩,
      hd ▸ hM⟩)
    · rw [hd]
      exact (reg_all hm' q4 (by simp)).trans hH.r13
    · rw [hd]
      exact (reg_all hm' q4 (by simp)).trans hH.rbp
    · simp only [reg]
      rw [reg_of hm' q1]
      show BinOp.apply .add .W64 (st.data.regs.get64 .rbx) (BitVec.ofNat 64 1) = _
      rw [hrbx, add1]
    · simp only [reg]
      rw [reg_of hm' q2, XmulXAt.redT_eval]
      show XmulXAt.mulF64 (st.data.regs.get64 .r15) (E.load 2 32 8) = _
      rw [hr15, load_eq (r := 2) rfl bM (by decide), hM.ok.giant]
    · rw [← hH.md, show 2 ^ shOf (nbOf m) - a = (2 ^ shOf (nbOf m) - (a + 1)) + 1 by omega]
      exact (gsM_miss hnone).symm
  · -- the last miss
    have hs := htag _ hc.2.1
    have hnone : getM babyM y = none := Option.not_isSome_iff_eq_none.mp (by rw [← hs]; decide)
    have hmore := hsh _ hc.1
    have ha1 : ¬a + 1 < 2 ^ shOf (nbOf m) := of_decide_eq_false hmore.symm
    have hf : SameOutside st.data.dmem st'.data.dmem (InRange (retP m) 32) := by
      have h := hm'.sameOutside_range hwf s5 (r := 1) (lo := 0) (hi := 32) rfl rN (by decide)
      rw [BitVec.add_zero] at h
      exact h
    have hk := hm'.kept hwf
    have hw : ∀ o, o + 8 ≤ 32 → word st'.data.dmem (retP m + BitVec.ofNat 64 o) =
        (loadSym w60.S2.mem 1 o 8).eval E := fun o ho => hm'.word hwf (r := 1) (sz := 32) (by rw [s6]; rfl) rfl ho
    have hmd : dlogM (xOf m) (nbOf m) = none := by
      rw [← hH.md, show 2 ^ shOf (nbOf m) - a = 0 + 1 by omega, gsM_miss hnone, gsM_zero]
    have hres : ResIs st'.data.dmem (retP m) (dlogM (xOf m) (nbOf m)) := by
      rw [hmd]
      refine ⟨?_, ?_⟩
      · have h := hw 0 (by decide)
        rw [BitVec.add_zero, s3] at h
        exact h
      · rw [hw 8 (by decide), s4]
        rfl
    obtain ⟨r1, r2, r3, r4, r5⟩ := retRest hpre hM hf hk
    refine .done _ (.inl ⟨exit_ret (r := 0) rfl fM (by decide) hret hpc', exit_rsp hm' (r := 0) rfl s1 hb104,
      hres, r1, r2, r3, r4, r5, exit_saved hm' (r := 0) rfl fM s2 hpop hkeep, hm'.df.trans hH.cf.df⟩)

end

end

end X86.Pilot.Dlog
