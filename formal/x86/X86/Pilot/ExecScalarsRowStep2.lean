module

public import X86.Pilot.ExecScalarsRowGrow2
public meta import X86.Code.F.Execute_execute_scalars
public meta import X86.Sym

/-!
# `cpu::execute::execute_scalars`: from the row to the copy

`r2`: back from `grow_amortized` (`Ok`, so not the `ud2`), the length reloaded, to `CpAt`. `row1`: from `RowAt`, by
the table, `wR1 t` to the copy directly or through `grow_amortized`.
-/

namespace X86.Pilot.ExecScalarsRowStep2

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsVecKeep X86.Pilot.ExecScalarsRow
open X86.Pilot.ExecScalarsRowDefs X86.Pilot.ExecScalarsRowStep1 X86.Pilot.ExecScalarsRowGrow
open X86.Code.F.Execute_execute_scalars

@[expose] public section

variable [AllocModel] [XHost]

theorem matchR2 {S : Sem} {GR : GRep S} {k : Nat} {m : MachineData} {s : StW S.G} {r : ArmR S} {st : MachineState}
    (hG : GrAt GR k m s r st) : Match (Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) 0) (SR2 r.1) st.data := by
  have bd := hG.bd
  have hs := bd.stk
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have hr14 : st.data.regs.get64 .r14 = F8 m + BitVec.ofNat 64 (744 + 24 * r.1) := by
    rw [show 744 + 24 * r.1 = 8 + (736 + 24 * r.1) by omega, f8_at hs]
    exact hG.r14
  exact match_ofMachine ⟨rfl, trivial⟩ ⟨hrsp8.trans (eval_ptr rfl 8).symm, hr14.trans (eval_ptr rfl _).symm,
    trivial⟩ trivial trivial trivial

theorem r2_leaf {S : Sem} {GR : GRep S} {k : Nat} {m : MachineData} {s : StW S.G} {r : ArmR S} {st : MachineState}
    (hG : GrAt GR k m s r st) {S' : SState} {st1 : MachineState}
    (hm1 : Match (Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) 0) S' st1.data) (hl : r2Cut r.1 S' = true)
    (hpc1 : st1.pc = Host.addrOf (k + 887)) : CpAt GR k m s r st1 := by
  have bd := hG.bd
  have hs := bd.stk
  have hF8 := f8_map hs bd
  have hwf : (Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) 0).WF := by env_with [hF8] []
  simp only [r2Cut, Bool.and_eq_true, beq_iff_eq] at hl
  obtain ⟨⟨⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩, g8⟩ := hl
  have ht := hG.wid.1
  have hf1 := frR hm1 hwf g3 (r := 0) rfl (by decide)
  have hall : ∀ q, st1.data.dmem.get? q = st.data.dmem.get? q := fun q => hf1 q fun ⟨_, hp', _⟩ => by simp at hp'
  have hrsp1 : rspOf st1.data = rspOf st.data :=
    ((reg_of hm1 g2).trans ((eval_ptr rfl 8).trans (f8_add hs))).trans bd.rsp.symm
  obtain ⟨b1, d1⟩ := keep_scr bd hG.dec (fun q _ => hall q) (hm1.kept hwf) hm1.df hrsp1
  have hag : ∀ a n, Agree st.data.dmem st1.data.dmem a n := fun _ _ _ _ => hall _
  obtain ⟨-, -, eL⟩ := hdrE bd ht 0
  have hLen : lenAt st.data.dmem (tv (Fr m) r.1) = (s.tr.rows r.1).length := len_dec hG.dec.2.2.2 ht
  refine ⟨hpc1, b1, (reg_of hm1 g5).trans hG.rbp, (reg_of hm1 g6).trans hG.r12, ?_, ?_, (reg_of hm1 g8).trans hG.r15,
    ?_, fun i hi => ?_, ?_, ⟨?_, ?_⟩, d1, hG.ok, hG.nxt, hG.fpc, hG.wid, hG.lt⟩
  · refine (reg_of hm1 g4).trans ?_
    show (Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) 0).load 0 (760 + 24 * r.1) 8 = _
    rw [eL, hLen]
  · refine (reg_of hm1 g7).trans ((eval_ptr rfl _).trans ?_)
    rw [show 744 + 24 * r.1 = 8 + (736 + 24 * r.1) by omega]
    exact f8_at hs _
  · unfold u32
    rw [(hag _ 4).wdN (Nat.le_refl 4)]
    exact hG.w60
  · unfold u32
    rw [(hag _ 4).wdN (Nat.le_refl 4)]
    exact hG.row i hi
  · have e : capAt st1.data.dmem (tv (Fr m) r.1) = capAt st.data.dmem (tv (Fr m) r.1) := by
      unfold capAt; rw [(hag _ 8).wd (Nat.le_refl 8)]
    rw [e]
    exact hG.room
  · exact ((hag _ 8).wd (Nat.le_refl 8)).trans hG.sv.1
  · exact ((hag _ 8).wd (Nat.le_refl 8)).trans hG.sv.2

omit [AllocModel] in
/-- `grow_amortized` returned `Ok`: the check against `usize::MAX` passes. -/
theorem rax_cond {E : Env} (h : E.regs .rax = BitVec.ofNat 64 18446744073709551615) :
    (SBool.not (.cmp .eq .W64 (.reg .rax) (.lit 18446744073709551615))).eval E = false := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, h]
  decide

omit [AllocModel] in
theorem r2_no {E : Env} (h : E.regs .rax = BitVec.ofNat 64 18446744073709551615)
    (hc : (SBool.not (.cmp .eq .W64 (.reg .rax) (.lit 18446744073709551615))).eval E = true) : False := by
  rw [rax_cond h] at hc
  exact absurd hc (by decide)

/-- **Back from `grow_amortized`** to the copy. -/
theorem r2 {S : Sem} (GR : GRep S) {k : Nat} (hp : Placed code k) {m : MachineData} {s : StW S.G} {r : ArmR S}
    {st : MachineState} (hG : GrAt GR k m s r st) : Eventually stepX (CpAt GR k m s r) st := by
  have bd := hG.bd
  have hs := bd.stk
  have hF8 := f8_map hs bd
  have hwf : (Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) 0).WF := by env_with [hF8] []
  have hm := matchR2 hG
  have hrax : st.data.regs.get64 .rax = BitVec.ofNat 64 18446744073709551615 := hG.rax
  have ht := hG.wid.1
  obtain ⟨t, ht'⟩ : ∃ t, r.1 = t := ⟨_, rfl⟩
  rw [ht'] at hm
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl
  · walk_open hp wR2_0 hwf hG.pc hm [hrax] [] as st1 hm1 hc1 hpc1
    · exact (r2_no hrax hc1.1).elim
    · exact .done _ (r2_leaf hG hm1 (by rw [ht']; exact wR2_0_f) hpc1)
  · walk_open hp wR2_1 hwf hG.pc hm [hrax] [] as st1 hm1 hc1 hpc1
    · exact (r2_no hrax hc1.1).elim
    · exact .done _ (r2_leaf hG hm1 (by rw [ht']; exact wR2_1_f) hpc1)
  · walk_open hp wR2_2 hwf hG.pc hm [hrax] [] as st1 hm1 hc1 hpc1
    · exact (r2_no hrax hc1.1).elim
    · exact .done _ (r2_leaf hG hm1 (by rw [ht']; exact wR2_2_f) hpc1)
  · walk_open hp wR2_3 hwf hG.pc hm [hrax] [] as st1 hm1 hc1 hpc1
    · exact (r2_no hrax hc1.1).elim
    · exact .done _ (r2_leaf hG hm1 (by rw [ht']; exact wR2_3_f) hpc1)
  · walk_open hp wR2_4 hwf hG.pc hm [hrax] [] as st1 hm1 hc1 hpc1
    · exact (r2_no hrax hc1.1).elim
    · exact .done _ (r2_leaf hG hm1 (by rw [ht']; exact wR2_4_f) hpc1)
  · walk_open hp wR2_5 hwf hG.pc hm [hrax] [] as st1 hm1 hc1 hpc1
    · exact (r2_no hrax hc1.1).elim
    · exact .done _ (r2_leaf hG hm1 (by rw [ht']; exact wR2_5_f) hpc1)

end

end X86.Pilot.ExecScalarsRowStep2
