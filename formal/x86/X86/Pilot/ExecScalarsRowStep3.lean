module

public import X86.Pilot.ExecScalarsRowStep2
public meta import X86.Code.F.Execute_execute_scalars
public meta import X86.Sym

/-!
# `cpu::execute::execute_scalars`: `row1`

From `RowAt`, by the table, `wR1 t` to the copy (887) directly (`r1_cut`) or through `grow_amortized` (`r1_grow`,
`r2`).
-/

namespace X86.Pilot.ExecScalarsRowStep2

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsVecKeep X86.Pilot.ExecScalarsRow
open X86.Pilot.ExecScalarsRowDefs X86.Pilot.ExecScalarsRowStep1 X86.Pilot.ExecScalarsRowGrow
open X86.Code.F.Execute_execute_scalars

@[expose] public section

variable [AllocModel] [XHost]

/-- **From the row to the copy.** -/
theorem row1 {S : Sem} (GR : GRep S) {k : Nat} (hp : Placed code k) (hgrow : GrowAmSpec) {m : MachineData}
    {s : StW S.G} {r : ArmR S} {st : MachineState} (hR : RowAt GR k m s r st) (hlt : s.steps < maxSteps) :
    Eventually stepX (CpAt GR k m s r) st := by
  have bd := hR.bd
  have hs := bd.stk
  have hF8 := f8_map hs bd
  have hwf : (Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (k + 1052)).toBitVec).WF := by
    env_with [hF8] []
  have hm := matchR1 hR (Host.addrOf (k + 1052)).toBitVec
  have ht := hR.wid.1
  obtain ⟨t, ht'⟩ : ∃ t, r.1 = t := ⟨_, rfl⟩
  rw [ht'] at hm
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl
  · walk_open hp wR1_0 hwf hR.pc hm [] [] as st1 hm1 hc1 hpc1
    · exact (r1_grow hgrow hR hlt hm1 (by rw [ht']; exact wR1_0_f.1) (by rw [ht']; exact hc1.1) hpc1).bind
        fun _ h => r2 GR hp h
    · exact .done _ (r1_cut hR hlt hm1 (by rw [ht']; exact wR1_0_f.2) (by rw [ht']; exact hc1.1) hpc1)
  · walk_open hp wR1_1 hwf hR.pc hm [] [] as st1 hm1 hc1 hpc1
    · exact (r1_grow hgrow hR hlt hm1 (by rw [ht']; exact wR1_1_f.1) (by rw [ht']; exact hc1.1) hpc1).bind
        fun _ h => r2 GR hp h
    · exact .done _ (r1_cut hR hlt hm1 (by rw [ht']; exact wR1_1_f.2) (by rw [ht']; exact hc1.1) hpc1)
  · walk_open hp wR1_2 hwf hR.pc hm [] [] as st1 hm1 hc1 hpc1
    · exact (r1_grow hgrow hR hlt hm1 (by rw [ht']; exact wR1_2_f.1) (by rw [ht']; exact hc1.1) hpc1).bind
        fun _ h => r2 GR hp h
    · exact .done _ (r1_cut hR hlt hm1 (by rw [ht']; exact wR1_2_f.2) (by rw [ht']; exact hc1.1) hpc1)
  · walk_open hp wR1_3 hwf hR.pc hm [] [] as st1 hm1 hc1 hpc1
    · exact (r1_grow hgrow hR hlt hm1 (by rw [ht']; exact wR1_3_f.1) (by rw [ht']; exact hc1.1) hpc1).bind
        fun _ h => r2 GR hp h
    · exact .done _ (r1_cut hR hlt hm1 (by rw [ht']; exact wR1_3_f.2) (by rw [ht']; exact hc1.1) hpc1)
  · walk_open hp wR1_4 hwf hR.pc hm [] [] as st1 hm1 hc1 hpc1
    · exact (r1_grow hgrow hR hlt hm1 (by rw [ht']; exact wR1_4_f.1) (by rw [ht']; exact hc1.1) hpc1).bind
        fun _ h => r2 GR hp h
    · exact .done _ (r1_cut hR hlt hm1 (by rw [ht']; exact wR1_4_f.2) (by rw [ht']; exact hc1.1) hpc1)
  · walk_open hp wR1_5 hwf hR.pc hm [] [] as st1 hm1 hc1 hpc1
    · exact (r1_grow hgrow hR hlt hm1 (by rw [ht']; exact wR1_5_f.1) (by rw [ht']; exact hc1.1) hpc1).bind
        fun _ h => r2 GR hp h
    · exact .done _ (r1_cut hR hlt hm1 (by rw [ht']; exact wR1_5_f.2) (by rw [ht']; exact hc1.1) hpc1)

end

end X86.Pilot.ExecScalarsRowStep2
