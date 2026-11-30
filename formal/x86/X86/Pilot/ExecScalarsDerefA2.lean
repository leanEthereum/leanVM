module

public import X86.Pilot.ExecScalarsDerefACuts
public import X86.Pilot.ExecScalarsJumpStep5

/-!
# `cpu::execute::execute_scalars`: `derefAddr`'s first `log_below` and the fast cell

`d2`: `wD2` from the pointer's read, its high half zero (1000 refuted), `GPow::log_below(&mut g, p, MAX_CELLS)` by
`LogSpec`, `Body` after it by `keep_g` (to `DB`). `d3`: `wD3`, `a1` saved at frame word 416; the log defined with
`b + o2` below `MAX_CELLS` goes to the mode's dispatch (`DM`), else to `g_pow`'s call (`DG`).
-/

namespace X86.Pilot.ExecScalarsDerefA

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec
open X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsXorDefs X86.Pilot.ExecScalarsXor X86.Pilot.ExecScalarsHeadStep
open X86.Pilot.ExecScalarsXorKit X86.Pilot.ExecScalarsXorStep1 X86.Pilot.ExecScalarsJumpDefs
open X86.Pilot.ExecScalarsFetch X86.Pilot.ExecScalarsGSpec X86.Pilot.ExecScalarsGKeep X86.Pilot.ExecScalarsDerefDefs
open X86.Pilot.ExecScalarsDerefStep1
open X86.Code.F.Execute_execute_scalars

@[expose] public section

variable [AllocModel] [XHost]

theorem d2 {S : Sem} (GR : GRep S) {k : Nat} (hp : Placed code k) (hlog : LogSpec GR) {m : MachineData}
    {s : StW S.G} {st : MachineState} {a1 o3 md : Nat} {m1 : MemW} {p : W2} (hA : DA GR k m s a1 o3 md m1 p st)
    (hz : p.2 = 0) :
    Eventually stepX (DB GR k m s a1 o3 md m1 p (S.logBelow s.g p.1 maxCells).1 (S.logBelow s.g p.1 maxCells).2)
      st := by
  have bd := hA.bd
  have hs := bd.stk
  have hF8 := f8_map hs bd
  let E := Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (k + 458)).toBitVec
  have hwf : E.WF := by env_with [hF8] []
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have hm : Match E ExecScalarsXor.SF st.data := by
    match_with using [ExecScalarsXor.SF] [hrsp8] []
  have hrdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 0 := hA.rdx.trans hz
  walk_open hp wD2 hwf hA.pc hm [hrdx] [] as st1 hm1 hc1 hpc1
  · exfalso
    have h := hc1.1
    have hEr : E.regs .rdx = BitVec.ofNat 64 0 := hrdx
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, hEr] at h
    first | done | exact absurd h (by decide)
  ok_split wD2_f1 with g1 g2 g3 g4 g5 g6 g7 g8
  have hf1 := frR hm1 hwf g3 (r := 0) rfl (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hscr : SameOutside st.data.dmem st1.data.dmem (Scr m) := hf1.mono fun q hq => scr_of8 hs (by decide) hq
  obtain ⟨bF, dF⟩ := keep_scr (st' := frSt st st1.data) bd hA.dec hscr hk1 hm1.df rfl
  have hrsp1 : rspOf st1.data = F8 m := (reg_of hm1 g1).trans (ptr0 rfl)
  have hGC := gCallAt_of bF (d1 := st1.data) rfl rfl hrsp1
  have hrdi : st1.data.regs.get64 .rdi = at' (Fr m) 640 :=
    (reg_of hm1 g4).trans ((eval_ptr rfl 648).trans (f8_at hs 640))
  have hrsi : st1.data.regs.get64 .rsi = p.1 := (reg_of hm1 g5).trans hA.rax
  have hrdx1 : (st1.data.regs.get64 .rdx).toNat = maxCells := by
    rw [reg_of hm1 g6]
    rfl
  have hPre : LogPre GR st1.data := by
    show GCallAt GR st1.data (reg st1.data .rdi)
    rw [reg, hrdi]
    exact hGC
  refine call_leaf hpc1 hlog hPre fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨hrax2, hrdx2, he, hcs, hdf2⟩ := hq
  simp only [reg] at hrax2 hrdx2 he
  have eg : GR.dec st1.data.dmem (at' (Fr m) 640) = s.g := dF.2.1
  simp only [hrdi, hrsi, hrdx1, eg] at hrax2 hrdx2 he
  rw [win_eq hs hrsp1] at he
  have hrsp2 : rspOf st2.data = Fr m := hsp2.trans (by rw [hrsp1]; exact f8_add hs)
  obtain ⟨b2, d2⟩ := keep_g bF (gEff_mono he fun _ h => .inr h) dF hdf2 (hrsp2.trans bd.rsp.symm)
  have both : ∀ o n, o + n ≤ 1744 → (o + n ≤ 640 ∨ 728 ≤ o) → offL [(0, 0, 8)] o n = true →
      Agree st.data.dmem st2.data.dmem (at' (Fr m) o) n := fun o n h0 h1 h2 =>
    agree_trans (walk_agree hs hf1 h0 h2) (fr_callG bF he h0 h1)
  have hkp : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => reg_of hm1 (beq_iff_eq.mp (List.all_eq_true.mp g8 q hq))
  refine ⟨hpc2, (DA.dk hA).mv b2 d2 (fun o ho => ?_) (fun q hq => ?_), ?_, ?_, ?_, hrax2, hrdx2⟩
  · simp only [dkW, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact both _ 8 (by decide) (.inl (by decide)) (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> rw [reg, reg, hcs _ rfl, hkp _ (by simp)]
  · rw [reg, hcs .r13 rfl, reg_of hm1 g7]
    exact hA.rax
  · rw [reg, hcs .r15 rfl, hkp .r15 (by simp)]
    exact hA.r15
  · rw [reg, hcs .r12 rfl, hkp .r12 (by simp)]
    exact hA.r12

omit [XHost] in
/-- The record's word at 8 is data memory. -/
theorem rec8 {S : Sem} {GR : GRep S} {m : MachineData} {st : MachineState} (bd : Body GR m st) {pc : Nat}
    (hlt : pc < (ctx m).nops) : Mapped m.dmem (at' (opA m pc) 8) 8 := fun i hi => by
  have := (bd.prog.recs pc hlt).1 (8 + i) (by omega)
  unfold at'
  rwa [BitVec.add_assoc, ← BitVec.ofNat_add]

omit [AllocModel] in
/-- `o2 + b` and its comparison with `MAX_CELLS`. -/
theorem ult_sum {E : Env} {o2 b : Nat} (h12 : UnOp.apply .trunc .W32 (E.regs .r12) = BitVec.ofNat 64 o2)
    (hdx : E.regs .rdx = BitVec.ofNat 64 b) (hO : o2 < 2 ^ 32) (hb : b < 268435456) :
    sD.eval E = BitVec.ofNat 64 (b + o2) ∧
      (SBool.cmp .ult .W64 sD (.lit 268435456)).eval E = decide (b + o2 < 268435456) := by
  have e1 : sD.eval E = BitVec.ofNat 64 (b + o2) := by
    show BinOp.apply .add .W64 (UnOp.apply .trunc .W32 (E.regs .r12)) (UnOp.apply .trunc .W32 (E.regs .rdx)) = _
    rw [h12, hdx, trunc_ofNat (by omega), ExecScalarsSetStep1.add_ofNat]
  refine ⟨e1, ?_⟩
  show CmpOp.apply .ult .W64 (sD.eval E) (BitVec.ofNat 64 268435456) = _
  rw [e1]
  simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show b + o2 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 268435456 < 2 ^ 64 by omega)]

theorem d3 {S : Sem} (GR : GRep S) {k : Nat} (hp : Placed code k) {m : MachineData}
    {s : StW S.G} {st : MachineState} {a1 o2 o3 md : Nat} {m1 : MemW} {p : W2} {r : Option Nat} {g : S.G}
    (hX : DB GR k m s a1 o3 md m1 p r g st) (ho2 : o2 = u32 m.dmem (at' (opA m s.pc) 8))
    (h8 : Mapped m.dmem (at' (opA m s.pc) 8) 8) (hlb : ∀ b, r = some b → b < maxCells) {Q : MachineState → Prop}
    (hF : ∀ b, r = some b → b + o2 < maxCells → ∀ st', DM GR k m s a1 (b + o2) o3 md m1 g st' →
      Eventually stepX Q st')
    (hS : (∀ b, r = some b → maxCells ≤ b + o2) → ∀ st', DG GR k m s a1 o3 md m1 p o2 g st' →
      Eventually stepX Q st') :
    Eventually stepX Q st := by
  have kp := hX.kp
  have bd := kp.bd
  have hs := bd.stk
  have hF8 := f8_map hs bd
  let E := Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [hF8] []
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have hm : Match E ExecScalarsXor.SF st.data := by
    match_with using [ExecScalarsXor.SF] [hrsp8] []
  have hO : o2 < 2 ^ 32 := by
    rw [ho2]
    exact u32_lt fun i hi => h8 i (by omega)
  have ht : UnOp.apply .trunc .W32 (st.data.regs.get64 .r12) = BitVec.ofNat 64 o2 := by
    have h12 : st.data.regs.get64 .r12 = _ := hX.r12
    rw [h12, trunc_word h8, ho2]
  -- the walk's common facts, for a leaf at state 0 or 1
  have post : ∀ {S1 : SState} {st1 : MachineState}, Match E S1 st1.data → S1.reg .rsp = some (.ptr 0 8) →
      S1.regions = [1752] → writesWithin S1 [(0, 424, 432)] = true → loadSym S1.mem 0 424 8 = .reg .r15 →
      ([Reg64.rbx, .rbp, .r13, .r14, .r15].all fun q => S1.reg q == some (.reg q)) = true →
      DK GR m s a1 o3 md m1 g st1 ∧ word st1.data.dmem (at' (Fr m) 416) = BitVec.ofNat 64 a1 ∧
        reg st1.data .r13 = p.1 := by
    intro S1 st1 hm1 g1 g2 g3 g4 g5
    have hf1 := frR hm1 hwf g3 (r := 0) rfl (by decide)
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hscr : SameOutside st.data.dmem st1.data.dmem (Scr m) := hf1.mono fun q hq => scr_of8 hs (by decide) hq
    have hrsp1 : rspOf st1.data = rspOf st.data :=
      ((reg_of hm1 g1).trans ((eval_ptr rfl 8).trans (f8_add hs))).trans bd.rsp.symm
    obtain ⟨b1, d1⟩ := keep_scr bd kp.dec hscr hk1 hm1.df hrsp1
    have hkp : ∀ q ∈ [Reg64.rbx, .rbp, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => reg_of hm1 (beq_iff_eq.mp (List.all_eq_true.mp g5 q hq))
    refine ⟨kp.mv b1 d1 (fun o ho => ?_) (fun q hq => ?_), ?_, ?_⟩
    · simp only [dkW, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;> exact walk_agree hs hf1 (by decide) (by decide)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> rw [reg, reg, hkp _ (by simp)]
    · rw [← f8_at hs 416, Match.word hm1 hwf (r := 0) (sz := 1752) (by rw [g2]; rfl) rfl (by decide), g4]
      exact hX.r15
    · rw [reg, hkp .r13 (by simp)]
      exact hX.r13
  cases hr : r with
  | none =>
    have hrax : st.data.regs.get64 .rax = BitVec.ofNat 64 0 := by
      have h := hX.rax
      rw [hr] at h
      exact h
    walk_open hp wD3 hwf hX.pc hm [hrax] [] as st1 hm1 hc1 hpc1
    · ok_split wD3_f0 with g1 g2 g3 g4 g5 g6
      obtain ⟨dk, w416, r13⟩ := post hm1 g1 g2 g3 g4 g6
      refine hS (fun b hb => by rw [hr] at hb; cases hb) st1 ⟨hpc1, dk, r13, ?_, w416, hO⟩
      rw [reg, reg_of hm1 g5]
      exact ht
    all_goals
      exfalso
      have h := hc1.2.1
      have hEr : E.regs .rax = BitVec.ofNat 64 0 := hrax
      simp only [SBool.eval, Sym.eval, CmpOp.apply, hEr] at h
      first | done | exact absurd h (by decide)
  | some b =>
    have hb := hlb b hr
    have hrax : st.data.regs.get64 .rax = BitVec.ofNat 64 1 := by
      have h := hX.rax
      rw [hr] at h
      exact h
    have hrdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 b := hX.rdx b hr
    have hb' : b < 268435456 := hb
    have hEr : E.regs .rax = BitVec.ofNat 64 1 := hrax
    obtain ⟨e1, e2⟩ := ult_sum (E := E) ht hrdx hO hb'
    walk_open hp wD3 hwf hX.pc hm [hrax, hrdx, ht] [hb', hO] as st1 hm1 hc1 hpc1
    · exfalso
      have h := hc1.1
      simp only [SBool.eval, Sym.eval, CmpOp.apply, hEr] at h
      first | done | exact absurd h (by decide)
    · have h : (SBool.cmp .ult .W64 sD (.lit 268435456)).eval E = true := hc1.1
      rw [e2] at h
      have hlt : b + o2 < maxCells := by
        have := of_decide_eq_true h
        show b + o2 < 268435456
        omega
      ok_split wD3_f1 with g1 g2 g3 g4 g5 g6 g7
      obtain ⟨dk, w416, -⟩ := post hm1 g1 g2 g3 g4 g7
      refine hF b hr hlt st1 (dk.dm hpc1 ?_ hlt w416)
      rw [reg, reg_of hm1 g5]
      exact e1
    · have h : (SBool.cmp .ult .W64 sD (.lit 268435456)).eval E = false := hc1.1
      rw [e2] at h
      have hge : maxCells ≤ b + o2 := by
        have := of_decide_eq_false h
        show 268435456 ≤ b + o2
        omega
      ok_split wD3_f1 with g1 g2 g3 g4 g5 g6 g7
      obtain ⟨dk, w416, r13⟩ := post hm1 g1 g2 g3 g4 g7
      refine hS (fun b' hb'' => by rw [hr] at hb''; cases hb''; exact hge) st1 ⟨hpc1, dk, r13, ?_, w416, hO⟩
      rw [reg, reg_of hm1 g6]
      exact ht

end

end X86.Pilot.ExecScalarsDerefA
