module

public import X86.Pilot.ExecScalarsRowCopy6
public meta import X86.Code.F.Execute_execute_scalars
public meta import X86.Sym

/-!
# `cpu::execute::execute_scalars`: the row (`RowOk`)

`r3`: from the copy's cut, by the table, `wR3 t` to `memcpy`'s call (`r3_call`). `r4`: back from it, `wR4 t` to the
head or the end (`r4_leaf`). `rowOk`: `row1`, `r3`, `r4`, from `grow_amortized`'s and `memcpy`'s contracts.
-/

namespace X86.Pilot.ExecScalarsRowOk

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsVecKeep X86.Pilot.ExecScalarsRow
open X86.Pilot.ExecScalarsRowDefs X86.Pilot.ExecScalarsRowCopy X86.Pilot.ExecScalarsRowStep2
open X86.Code.F.Execute_execute_scalars

@[expose] public section

variable [AllocModel] [XHost]

theorem r3 {S : Sem} (GR : GRep S) {k : Nat} (hp : Placed code k) (hmc : MemcpySpec) {m : MachineData}
    {s : StW S.G} {r : ArmR S} {st : MachineState} (hC : CpAt GR k m s r st) :
    Eventually stepX (McAt GR k m s r st) st := by
  have bd := hC.bd
  have hs := bd.stk
  have hF8 := f8_map hs bd
  have hwf : (Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (k + 893)).toBitVec).WF := by
    env_with [hF8] []
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have hr14 : st.data.regs.get64 .r14 = F8 m + BitVec.ofNat 64 (744 + 24 * r.1) := by
    rw [show 744 + 24 * r.1 = 8 + (736 + 24 * r.1) by omega, f8_at hs]
    exact hC.r14
  have hm : Match (Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (k + 893)).toBitVec)
      (SR3 r.1) st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hrsp8.trans (eval_ptr rfl 8).symm, hr14.trans (eval_ptr rfl _).symm,
      hC.r15.trans (by rw [rW_eq]; rfl), hC.r12.trans (by rw [rW_eq]; rfl), trivial⟩ trivial trivial trivial
  have ht := hC.wid.1
  obtain ⟨t, ht'⟩ : ∃ t, r.1 = t := ⟨_, rfl⟩
  rw [ht'] at hm
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl
  · walk_open hp wR3_0 hwf hC.pc hm [] [] as st1 hm1 hc1 hpc1
    exact r3_call hmc hC hm1 (by rw [ht']; exact wR3_0_f) hpc1
  · walk_open hp wR3_1 hwf hC.pc hm [] [] as st1 hm1 hc1 hpc1
    exact r3_call hmc hC hm1 (by rw [ht']; exact wR3_1_f) hpc1
  · walk_open hp wR3_2 hwf hC.pc hm [] [] as st1 hm1 hc1 hpc1
    exact r3_call hmc hC hm1 (by rw [ht']; exact wR3_2_f) hpc1
  · walk_open hp wR3_3 hwf hC.pc hm [] [] as st1 hm1 hc1 hpc1
    exact r3_call hmc hC hm1 (by rw [ht']; exact wR3_3_f) hpc1
  · walk_open hp wR3_4 hwf hC.pc hm [] [] as st1 hm1 hc1 hpc1
    exact r3_call hmc hC hm1 (by rw [ht']; exact wR3_4_f) hpc1
  · walk_open hp wR3_5 hwf hC.pc hm [] [] as st1 hm1 hc1 hpc1
    exact r3_call hmc hC hm1 (by rw [ht']; exact wR3_5_f) hpc1

theorem r4 {S : Sem} (GR : GRep S) {k : Nat} (hp : Placed code k) {m : MachineData} {s : StW S.G}
    {r : ArmR S} {st0 st : MachineState} (hM : McAt GR k m s r st0 st) :
    Eventually stepX (HeadOrDone GR k m (afterRow s r)) st := by
  have hC := hM.cp
  have bd := hC.bd
  have hs := bd.stk
  have hF8 := f8_map hs bd
  have hF8s : Mapped st.data.dmem (F8 m) 1752 ∧ NoWrap (F8 m) 1752 := ⟨hF8.1.of_kept hM.kept, hF8.2⟩
  have hwf : (Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) 0).WF := by env_with [hF8s] []
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := hM.rsp.trans (f8_add hs).symm
  have hr14 : st.data.regs.get64 .r14 = F8 m + BitVec.ofNat 64 (744 + 24 * r.1) := by
    rw [show 744 + 24 * r.1 = 8 + (736 + 24 * r.1) by omega, f8_at hs]
    exact hM.r14
  have hm : Match (Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) 0) (SR4 r.1) st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hrsp8.trans (eval_ptr rfl 8).symm, hr14.trans (eval_ptr rfl _).symm,
      hM.r12.trans (by rw [rW_eq]; rfl), trivial⟩ trivial trivial trivial
  have ht := hC.wid.1
  obtain ⟨t, ht'⟩ : ∃ t, r.1 = t := ⟨_, rfl⟩
  rw [ht'] at hm
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl
  · walk_open hp wR4_0 hwf hM.pc hm [] [] as st1 hm1 hc1 hpc1
    · exact .done _ (r4_leaf hM hm1 (by rw [ht']; exact wR4_0_f.1) (.inl ⟨hpc1, .inl hc1.1⟩))
    · exact .done _ (r4_leaf hM hm1 (by rw [ht']; exact wR4_0_f.2.1) (.inl ⟨hpc1, .inr ⟨hc1.1, hc1.2.1⟩⟩))
    · exact .done _ (r4_leaf hM hm1 (by rw [ht']; exact wR4_0_f.2.2.1)
        (.inr ⟨hpc1, hc1.1, hc1.2.1, beq_iff_eq.mp wR4_0_f.2.2.2⟩))
  · walk_open hp wR4_1 hwf hM.pc hm [] [] as st1 hm1 hc1 hpc1
    · exact .done _ (r4_leaf hM hm1 (by rw [ht']; exact wR4_1_f.1) (.inl ⟨hpc1, .inl hc1.1⟩))
    · exact .done _ (r4_leaf hM hm1 (by rw [ht']; exact wR4_1_f.2.1) (.inl ⟨hpc1, .inr ⟨hc1.1, hc1.2.1⟩⟩))
    · exact .done _ (r4_leaf hM hm1 (by rw [ht']; exact wR4_1_f.2.2.1)
        (.inr ⟨hpc1, hc1.1, hc1.2.1, beq_iff_eq.mp wR4_1_f.2.2.2⟩))
  · walk_open hp wR4_2 hwf hM.pc hm [] [] as st1 hm1 hc1 hpc1
    · exact .done _ (r4_leaf hM hm1 (by rw [ht']; exact wR4_2_f.1) (.inl ⟨hpc1, .inl hc1.1⟩))
    · exact .done _ (r4_leaf hM hm1 (by rw [ht']; exact wR4_2_f.2.1) (.inl ⟨hpc1, .inr ⟨hc1.1, hc1.2.1⟩⟩))
    · exact .done _ (r4_leaf hM hm1 (by rw [ht']; exact wR4_2_f.2.2.1)
        (.inr ⟨hpc1, hc1.1, hc1.2.1, beq_iff_eq.mp wR4_2_f.2.2.2⟩))
  · walk_open hp wR4_3 hwf hM.pc hm [] [] as st1 hm1 hc1 hpc1
    · exact .done _ (r4_leaf hM hm1 (by rw [ht']; exact wR4_3_f.1) (.inl ⟨hpc1, .inl hc1.1⟩))
    · exact .done _ (r4_leaf hM hm1 (by rw [ht']; exact wR4_3_f.2.1) (.inl ⟨hpc1, .inr ⟨hc1.1, hc1.2.1⟩⟩))
    · exact .done _ (r4_leaf hM hm1 (by rw [ht']; exact wR4_3_f.2.2.1)
        (.inr ⟨hpc1, hc1.1, hc1.2.1, beq_iff_eq.mp wR4_3_f.2.2.2⟩))
  · walk_open hp wR4_4 hwf hM.pc hm [] [] as st1 hm1 hc1 hpc1
    · exact .done _ (r4_leaf hM hm1 (by rw [ht']; exact wR4_4_f.1) (.inl ⟨hpc1, .inl hc1.1⟩))
    · exact .done _ (r4_leaf hM hm1 (by rw [ht']; exact wR4_4_f.2.1) (.inl ⟨hpc1, .inr ⟨hc1.1, hc1.2.1⟩⟩))
    · exact .done _ (r4_leaf hM hm1 (by rw [ht']; exact wR4_4_f.2.2.1)
        (.inr ⟨hpc1, hc1.1, hc1.2.1, beq_iff_eq.mp wR4_4_f.2.2.2⟩))
  · walk_open hp wR4_5 hwf hM.pc hm [] [] as st1 hm1 hc1 hpc1
    · exact .done _ (r4_leaf hM hm1 (by rw [ht']; exact wR4_5_f.1) (.inl ⟨hpc1, .inl hc1.1⟩))
    · exact .done _ (r4_leaf hM hm1 (by rw [ht']; exact wR4_5_f.2.1) (.inl ⟨hpc1, .inr ⟨hc1.1, hc1.2.1⟩⟩))
    · exact .done _ (r4_leaf hM hm1 (by rw [ht']; exact wR4_5_f.2.2.1)
        (.inr ⟨hpc1, hc1.1, hc1.2.1, beq_iff_eq.mp wR4_5_f.2.2.2⟩))

/-- **The row and the back edge** (`RowOk`), from `grow_amortized`'s and `memcpy`'s contracts. -/
theorem rowOk {S : Sem} (GR : GRep S) {k : Nat} (hp : Placed code k) (hgrow : GrowAmSpec) (hmc : MemcpySpec) :
    RowOk GR k := fun _ _ _ _ hR hlt =>
  (row1 GR hp hgrow hR hlt).bind fun _ hC => (r3 GR hp hmc hC).bind fun _ hM => r4 GR hp hM

end

end X86.Pilot.ExecScalarsRowOk
