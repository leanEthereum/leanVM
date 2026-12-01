module

public import X86.Pilot.DlogBaby

/-!
# `GPow::dlog`: the baby steps' end

`bStep`: back from `get_or_insert` at turn `j`, `w27`: `g^(j + 1)` by `mul_by_g`, the head at turn `j + 1`, or after
the last turn `F64::inv(g^(2^17))` (`At36`).
-/

namespace X86.Pilot.Dlog

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.GetOrInsert X86.Pilot.GPowX X86.Cfg X86.Code.F.Dlog_53c7eb9e
  X86.Pilot.DlogWalks X86.Pilot.RustAllocKit

@[expose] public section

def invL : Label := "_RNvMNtNtCsfbRHrTo4UN0_17stable_primitives5field6gf2_64NtB2_3F643inv"

section
variable [AllocModel] [XHostV]

/-- Back from `F64::inv`: the giant step in RAX, the baby map complete. -/
structure At36 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 36)
  rsp : rspOf st.data = F m + BitVec.ofNat 64 8
  rax : reg st.data .rax = giantM
  r13 : reg st.data .r13 = selfOf m
  r14 : reg st.data .r14 = trunc32 (reg m .rcx)
  r15 : reg st.data .r15 = xOf m
  cf : CallFrame m (F m) (ws m) st.data
  mem : Mem22 m nBaby st.data.dmem

/-- `inv`'s table kept. -/
theorem T_kept {m : MachineData} (hpre : Pre m) {d : DataMem} (hg : Gl m d) : BytesAt d F64Inv.T F64Inv.stepBytes := by
  intro i hi
  rw [F64Inv.stepBytes_length] at hi
  have tn := hpre.tNw
  have tR := hpre.tR
  have tS := hpre.tS
  have tW := hpre.tW
  have tG := hpre.tG
  have w288 : NoWrap (WD m) (stack + 288) := hpre.wNw.mono (by omega)
  have s8 : NoWrap (selfOf m + BitVec.ofNat 64 88) 8 := hpre.sNw.shift (by omega) (by omega)
  have sn := hpre.sNw
  have rn := hpre.rNw
  have wn := hpre.wNw
  have bn := base_nw (self := inferInstance)
  unfold NoWrap at tn sn rn wn bn
  unfold Apart at tR tS tW tG
  have e : (F64Inv.T + BitVec.ofNat 64 i).toNat = F64Inv.T.toNat + i := toNat_add_ofNat _ _ (by omega)
  have e88 : (selfOf m + BitVec.ofNat 64 88).toNat = (selfOf m).toNat + 88 := toNat_add_ofNat _ _ (by omega)
  rw [hg.so _ fun hx => ?_]
  · exact hpre.tAt i (by rw [F64Inv.stepBytes_length]; exact hi)
  rcases hx with hx | hx | hx | hx | hx
  · rw [inRange_iff hpre.rNw, e] at hx; omega
  · rw [inRange_iff s8, e, e88] at hx; omega
  · rw [inRange_iff w288, e] at hx; omega
  · rw [inRange_iff base_nw, e] at hx; omega
  · rw [hpre.tAt i (by rw [F64Inv.stepBytes_length]; exact hi)] at hx
    exact absurd hx (by simp)

omit [AllocModel] [XHostV] in
theorem cmp32_succ {j : Nat} (h : j + 1 < 2 ^ 32) :
    CmpOp.apply .eq .W32 (BitVec.ofNat 64 (j + 1)) (BitVec.ofNat 64 131072) = decide (j + 1 = 131072) := by
  simp only [CmpOp.apply, low, Width.bits]
  by_cases hj : j + 1 = 131072
  · rw [hj]; decide
  · simp only [hj, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro he
    apply hj
    have := congrArg BitVec.toNat he
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    omega

/-- **Back from `get_or_insert`**: the head at turn `j + 1`, or `inv(g^(2^17))` after the last turn. -/
theorem bStep {k : Nat} (hp : Placed code k) (hinv : Spec (Labels.label invL) F64Inv.Pre F64Inv.Post)
    {m : MachineData} (hpre : Pre m) {j : Nat} {st : MachineState} (hH : At27 k m j st) :
    Eventually (stepX) (fun st' => At22 k m (j + 1) st' ∨ At36 k m st') st := by
  have g := hpre.geo
  have gf := g.f
  have gh := g.h
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  obtain ⟨fM, fN⟩ := hpre.frame hH.cf.kept
  have fN' := fN
  unfold NoWrap at fN'
  let E := Env.ofMachine st.data [(F m, 104)] (fun _ => 0) (Host.addrOf (k + 36)).toBitVec
  have hwf : E.WF := by env_auto
  have hr12 : st.data.regs.get64 .r12 = F m + BitVec.ofNat 64 16 := hH.r12
  have hm : Match E S22 st.data := by match_auto using [S22] [hH.rsp, hr12]
  ok_split w27_ok with a1 a2 a3 a4 a5 a6 a7 b1 b2 b3 b4 b5 b6 b7
  have hrbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (j + 1) := hH.rbx
  have hrbp : st.data.regs.get64 .rbp = babyPow j := hH.rbp
  have hr13 : st.data.regs.get64 .r13 = selfOf m := hH.r13
  have hr14 : st.data.regs.get64 .r14 = trunc32 (reg m .rcx) := hH.r14
  have hr15 : st.data.regs.get64 .r15 = xOf m := hH.r15
  have hlt : j < 131072 := hH.lt
  have hg : (DlogWalks.mulGS (.reg .rbp)).eval E = babyPow (j + 1) := by
    rw [mulGS_eval]
    show F128Inv.mulByG (st.data.regs.get64 .rbp) = _
    rw [hrbp]
    rfl
  have hc32 : ∀ b : Bool, (SBool.not (SBool.cmp .eq .W32 (.reg .rbx) (.lit 131072))).eval E = b →
      (b = true ↔ j + 1 ≠ 131072) := fun b h => by
    subst h
    simp only [SBool.eval, Sym.eval]
    show (!CmpOp.apply .eq .W32 (st.data.regs.get64 .rbx) (BitVec.ofNat 64 131072)) = true ↔ _
    rw [hrbx, cmp32_succ (by omega)]
    simp
  walk_leaves hp w27 hwf hH.pc hm []
  · have hne := (hc32 _ hc.1).mp rfl
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf a6
    refine .done _ (.inl ⟨hpc', by unfold nBaby; omega, by rauto [], by rauto [H], ?_, ?_, ?_, ?_, ?_,
      ⟨hd ▸ hH.cf.words, hm'.df.trans hH.cf.df, hd ▸ hH.cf.kept⟩, hd ▸ hH.mem⟩)
    · simp only [reg]
      rw [reg_of hm' a1]
      show UnOp.apply .trunc .W32 (st.data.regs.get64 .rbx) = _
      rw [hrbx, trunc_lt (by omega)]
    · simp only [reg]
      rw [reg_of hm' a2, hg]
    · exact (reg_all hm' a5 (by simp)).trans hr13
    · exact (reg_all hm' a5 (by simp)).trans hr14
    · exact (reg_all hm' a5 (by simp)).trans hr15
  · have he := hc32 _ hc.1
    simp only [Bool.false_eq_true, false_iff] at he
    have hj1 : j + 1 = nBaby := Classical.not_not.mp he
    have hf1 : SameOutside st.data.dmem st'.data.dmem (InRange (F m) 8) := by
      have h := hm'.sameOutside_range hwf b6 (r := 0) (lo := 0) (hi := 8) rfl (fN.mono (by decide)) (by decide)
      rw [BitVec.add_zero] at h
      exact h
    have hk1 := hm'.kept hwf
    have hcf1 : CallFrame m (F m) (ws m) st'.data := by cf_walk hH.cf hm' hwf b6
    have hsp1 : rspOf st'.data = F m := by rauto []
    obtain ⟨hM1, -, -⟩ := Mem22.win hpre hH.mem hf1 hk1 (fN.mono (by decide)) (by omega) (by omega)
      (by unfold Apart; omega)
    have hfk : (F64Inv.Fk st'.data).toNat = (rspOf m).toNat - 168 := by
      unfold F64Inv.Fk
      rw [hsp1, toNat_below (by omega), gf]
      omega
    have wn := hpre.wNw
    have tW := hpre.tW
    have tn := hpre.tNw
    unfold NoWrap at wn tn
    unfold Apart at tW
    obtain ⟨kM, kN⟩ := hpre.win (hM1.gl.kp) (b := F64Inv.Fk st'.data) (n := 80) (by omega) (by omega)
    have hPre : F64Inv.Pre st'.data := ⟨kM, kN, T_kept hpre hM1.gl, hpre.tNw, by unfold Apart; omega⟩
    have hX : ∀ p ∈ ws m, ∀ i < 8,
        ¬InRange (F64Inv.Fk st'.data) 72 (F m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) := by
      intro p hp i hi hx
      have ho : 8 ≤ p.1 ∧ p.1 ≤ 96 := by
        simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      rw [inRange_iff (nwOf (by omega)), toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
        toNat_add_ofNat _ _ (by omega), hfk] at hx
      omega
    refine CallFrame.step (env := E) hcf1 hpc' hinv hPre (X := InRange (F64Inv.Fk st'.data) 72)
      (fun d' hq => ⟨hq.2.1, hq.2.2⟩) hX fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ (.inr ?_)
    obtain ⟨hax, hf2, hsv2⟩ := hq
    have hn72 : NoWrap (F64Inv.Fk st'.data) 72 := nwOf (by omega)
    obtain ⟨hM2, -, -⟩ := Mem22.win hpre hM1 hf2 hsv2.2.1 hn72 (by omega) (by omega) (by unfold Apart; omega)
    refine ⟨hpc2, by rw [hsp2, hsp1], ?_, (hcs2 .r13 rfl).trans ((reg_all hm' b4 (by simp)).trans hr13),
      (hcs2 .r14 rfl).trans ((reg_all hm' b4 (by simp)).trans hr14),
      (hcs2 .r15 rfl).trans ((reg_all hm' b4 (by simp)).trans hr15), hcf2, hj1 ▸ hM2⟩
    simp only [reg]
    rw [hax]
    unfold F64Inv.xOf
    rw [reg_of hm' b1, hg, hj1]
    rfl

end

end

end X86.Pilot.Dlog
