module

public import X86.Pilot.ExecScalarsDerefMDefs
public import X86.Pilot.ExecScalarsJumpStep5

/-!
# `cpu::execute::execute_scalars`: the `DEREF` mode's dispatch and its end

`m0`: `wM0` from the mode's dispatch: `a3 = fp + o3` at frame word 8 (`OutOfMemory`, 1004, refuted by `a3`'s
bound), then the mode: 2 to `MF`, 1 to `MP`, else `MC`. `mq`: `wQ` from the mode's `put`, its error (742) refuted by
`Ok(())`, to `DQ`.
-/

namespace X86.Pilot.ExecScalarsDerefM

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec
open X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsXorDefs X86.Pilot.ExecScalarsXor X86.Pilot.ExecScalarsHeadStep
open X86.Pilot.ExecScalarsXorKit X86.Pilot.ExecScalarsDerefDefs
open X86.Code.F.Execute_execute_scalars

@[expose] public section

/-- A `u32` test. -/
theorem eq32 {x n : Nat} (hx : x < 2 ^ 32) (hn : n < 2 ^ 32) :
    CmpOp.apply .eq .W32 (BitVec.ofNat 64 x) (BitVec.ofNat 64 n) = decide (x = n) := by
  simp only [CmpOp.apply, low, Width.bits]
  by_cases h : x = n
  · simp only [h, decide_true, beq_iff_eq]
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro he
    have := congrArg BitVec.toNat he
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    omega

variable [AllocModel] [XHost]

theorem m0 {S : Sem} (GR : GRep S) {k : Nat} (hp : Placed code k) {m : MachineData} {s : StW S.G}
    {st : MachineState} {a1 a2 o3 md : Nat} {m1 : MemW} {g1 : S.G} (hX : DM GR k m s a1 a2 o3 md m1 g1 st)
    (h3 : s.fp + o3 < maxCells) {Q : MachineState → Prop}
    (hP : md = 1 → ∀ st', MP GR k m s a1 a2 (s.fp + o3) m1 g1 st' → Eventually stepX Q st')
    (hF : md = 2 → ∀ st', MF GR k m s a1 a2 (s.fp + o3) m1 g1 st' → Eventually stepX Q st')
    (hC : md ≠ 1 → md ≠ 2 → ∀ st', MC GR k m s a1 a2 (s.fp + o3) m1 g1 st' → Eventually stepX Q st') :
    Eventually stepX Q st := by
  have bd := hX.bd
  have hs := bd.stk
  have hF8 := f8_map hs bd
  let E := Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [hF8] []
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have hm : Match E ExecScalarsXor.SF st.data := by
    match_with using [ExecScalarsXor.SF] [hrsp8] []
  have hrbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 s.fp := hX.rbp
  have hl16 : E.load 0 16 8 = BitVec.ofNat 64 o3 := by
    rw [load_eq (r := 0) rfl hF8.1 (by decide), f8_at hs 8, hX.w8]
  have hl24 : E.load 0 24 8 = BitVec.ofNat 64 md := by
    rw [load_eq (r := 0) rfl hF8.1 (by decide), f8_at hs 16, hX.w16]
  have hcC : cC.eval E = BitVec.ofNat 64 (s.fp + o3) := by
    show BinOp.apply .add .W64 (st.data.regs.get64 .rbp) (E.load 0 16 8) = _
    rw [hrbp, hl16, ExecScalarsSetStep1.add_ofNat, Nat.add_comm]
  have h3' : s.fp + o3 < 268435456 := h3
  have hmd := hX.md8
  have e2 : (SBool.cmp .eq .W32 (.load 0 24 8) (.lit 2)).eval E = decide (md = 2) := by
    show CmpOp.apply .eq .W32 (E.load 0 24 8) (BitVec.ofNat 64 2) = _
    rw [hl24, eq32 (by omega) (by decide)]
  have e1 : (SBool.cmp .eq .W32 (.load 0 24 8) (.lit 1)).eval E = decide (md = 1) := by
    show CmpOp.apply .eq .W32 (E.load 0 24 8) (BitVec.ofNat 64 1) = _
    rw [hl24, eq32 (by omega) (by decide)]
  -- the dispatch's common facts
  have post : ∀ {S1 : SState} {st1 : MachineState}, Match E S1 st1.data → S1.reg .rsp = some (.ptr 0 8) →
      S1.regions = [1752] → writesWithin S1 [(0, 16, 24)] = true → loadSym S1.mem 0 16 8 = cC →
      S1.reg .r15 = some (.ptr 0 72) →
      ([Reg64.rbx, .rbp, .r12, .r14].all fun q => S1.reg q == some (.reg q)) = true →
      MK GR m s a1 a2 (s.fp + o3) m1 g1 st1 ∧ reg st1.data .rbx = BitVec.ofNat 64 s.pc ∧
        reg st1.data .rbp = BitVec.ofNat 64 s.fp := by
    intro S1 st1 hm1 g1 g2 g3 g4 g5 g6
    have hf1 := frR hm1 hwf g3 (r := 0) rfl (by decide)
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hscr : SameOutside st.data.dmem st1.data.dmem (Scr m) := hf1.mono fun q hq => scr_of8 hs (by decide) hq
    have hrsp1 : rspOf st1.data = rspOf st.data :=
      ((reg_of hm1 g1).trans ((eval_ptr rfl 8).trans (f8_add hs))).trans bd.rsp.symm
    obtain ⟨b1, d1⟩ := keep_scr bd hX.dec hscr hk1 hm1.df hrsp1
    have hkp : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r14], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => reg_of hm1 (beq_iff_eq.mp (List.all_eq_true.mp g6 q hq))
    have wa : ∀ o, o + 8 ≤ 1744 → offL [(0, 16, 24)] o 8 = true →
        Agree st.data.dmem st1.data.dmem (at' (Fr m) o) 8 := fun o h0 h1 => walk_agree hs hf1 h0 h1
    refine ⟨⟨b1, d1, hX.jt, ⟨?_, ?_, ?_, ⟨?_, ?_⟩, hX.ok, hX.a28, hX.b28, h3, hX.pc1⟩, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [reg, hkp .r14 (by simp)]
      exact hX.r14
    · exact ((wa 48 (by decide) (by decide)).wd (by decide)).trans hX.w48
    · unfold u32
      rw [(wa 60 (by decide) (by decide)).wdN (by decide)]
      exact hX.w60
    · exact ((wa 424 (by decide) (by decide)).wd (by decide)).trans hX.sv.1
    · exact ((wa 504 (by decide) (by decide)).wd (by decide)).trans hX.sv.2
    · rw [reg, hkp .r12 (by simp)]
      exact hX.r12
    · exact (reg_of hm1 g5).trans ((eval_ptr rfl 72).trans (f8_at hs 64))
    · exact ((wa 416 (by decide) (by decide)).wd (by decide)).trans hX.w416
    · rw [← f8_at hs 8, Match.word hm1 hwf (r := 0) (sz := 1752) (by rw [g2]; rfl) rfl (by decide), g4]
      exact hcC
    · rw [reg, hkp .rbx (by simp)]
      exact hX.rbx
    · rw [reg, hkp .rbp (by simp)]
      exact hX.rbp
  walk_open hp wM0 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    have h : (SBool.and (.not (.cmp .ult .W64 cC (.lit 268435455)))
        (.not (.cmp .eq .W64 cC (.lit 268435455)))).eval E = true := hc1.1
    have e : (SBool.and (.not (.cmp .ult .W64 cC (.lit 268435455)))
        (.not (.cmp .eq .W64 cC (.lit 268435455)))).eval E =
        (!CmpOp.apply .ult .W64 (cC.eval E) (BitVec.ofNat 64 268435455) &&
          !CmpOp.apply .eq .W64 (cC.eval E) (BitVec.ofNat 64 268435455)) := rfl
    rw [e, hcC] at h
    simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, beq_eq_false_iff_ne, ne_eq] at h
    obtain ⟨h1, h2⟩ := h
    rw [Nat.mod_eq_of_lt (show s.fp + o3 < 2 ^ 64 by omega)] at h1
    have h1' : ¬(s.fp + o3 < 268435455) := fun h => h1 (by simpa [Width.bits] using h)
    exact h2 (congrArg (BitVec.ofNat 64) (by omega))
  · have h : (SBool.cmp .eq .W32 (.load 0 24 8) (.lit 2)).eval E = true := hc1.1
    rw [e2] at h
    ok_split wM0_f1 with g1 g2 g3 g4 g5 g6
    obtain ⟨mk, -, hb⟩ := post hm1 g1 g2 g3 g4 g5 g6
    exact hF (of_decide_eq_true h) st1 ⟨hpc1, mk, hb⟩
  · have h1 : (SBool.not (.cmp .eq .W32 (.load 0 24 8) (.lit 1))).eval E = true := hc1.1
    have h2 : (SBool.cmp .eq .W32 (.load 0 24 8) (.lit 2)).eval E = false := hc1.2.1
    have e : (SBool.not (.cmp .eq .W32 (.load 0 24 8) (.lit 1))).eval E =
      !(SBool.cmp .eq .W32 (.load 0 24 8) (.lit 1)).eval E := rfl
    rw [e, e1] at h1
    rw [e2] at h2
    ok_split wM0_f2 with g1 g2 g3 g4 g5 g6
    obtain ⟨mk, -, -⟩ := post hm1 g1 g2 g3 g4 g5 g6
    exact hC (by simpa using h1) (of_decide_eq_false h2) st1 ⟨hpc1, mk⟩
  · have h1 : (SBool.not (.cmp .eq .W32 (.load 0 24 8) (.lit 1))).eval E = false := hc1.1
    have e : (SBool.not (.cmp .eq .W32 (.load 0 24 8) (.lit 1))).eval E =
      !(SBool.cmp .eq .W32 (.load 0 24 8) (.lit 1)).eval E := rfl
    rw [e, e1] at h1
    ok_split wM0_f2 with g1 g2 g3 g4 g5 g6
    obtain ⟨mk, hb, -⟩ := post hm1 g1 g2 g3 g4 g5 g6
    exact hP (by simpa using h1) st1 ⟨hpc1, mk, hb, hX.lt⟩

theorem mq {S : Sem} (GR : GRep S) {k : Nat} (hp : Placed code k) {m : MachineData} {s : StW S.G}
    {st : MachineState} {a1 a2 a3 : Nat} {mw : MemW} {g : S.G} (hX : MQ GR k m s a1 a2 a3 mw g st) :
    Eventually stepX (DQ GR k m s a1 a2 a3 mw g) st := by
  have mk := hX.kk
  have bd := mk.bd
  have hs := bd.stk
  have hF8 := f8_map hs bd
  let E := Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [hF8] []
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have hm : Match E ExecScalarsXor.SF st.data := by
    match_with using [ExecScalarsXor.SF] [hrsp8] []
  have hrax : st.data.regs.get64 .rax = 0 := hX.rax
  walk_open hp wQ hwf hX.pc hm [hrax] [] as st1 hm1 hc1 hpc1
  · exfalso
    have h := hc1.1
    have hEr : E.regs .rax = 0 := hrax
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, hEr] at h
    first | done | exact absurd h (by decide)
  ok_split wQ_f0 with f1 f2 f3 f4
  have hf1 := frR hm1 hwf f3 (r := 0) rfl (by decide)
  have hall : ∀ q, st1.data.dmem.get? q = st.data.dmem.get? q := fun q => hf1 q fun ⟨_, hp', _⟩ => by simp at hp'
  have hrsp1 : rspOf st1.data = rspOf st.data :=
    ((reg_of hm1 f1).trans ((eval_ptr rfl 8).trans (f8_add hs))).trans bd.rsp.symm
  obtain ⟨b1, d1⟩ := keep_scr bd mk.dec (fun q _ => hall q) (hm1.kept hwf) hm1.df hrsp1
  have hkp : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => reg_of hm1 (beq_iff_eq.mp (List.all_eq_true.mp f4 q hq))
  have mk1 := mk.mv b1 d1 (fun _ _ _ _ => hall _) (fun _ _ => hall _) fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> rw [reg, reg, hkp _ (by simp)]
  refine .done _ ⟨hpc1, b1, d1, mk1.kp, ?_, mk1.r15, mk1.r12, mk1.w416, mk1.w8⟩
  rw [reg, hkp .rbp (by simp)]
  exact hX.rbp

end

end X86.Pilot.ExecScalarsDerefM
