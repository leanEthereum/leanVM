module

public import ProverX64V3Clmul.Ntt.Transpose.Walks
public import ProverAsm.Witness.X64.Lanes.Tpl
public import Bridge.ProverAsm.Statement.Runtime.Basic

/-!
# `transpose_lane_major`'s task closure: its calls of stop entries

`stop_at`: from a stop site (`stopCuts`: the calls of `slice_index_fail`, `panic_already_borrowed`,
`panic_access_error` and `panic_const_div_by_zero`), with the 8 bytes below RSP data memory that
does not wrap around, the machine reaches the stop entry (`AtStop`).
-/

namespace ProverX64V3Clmul.Ntt.Transpose

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Witness.X64.Lanes
open ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0

/-- A stop site's template: one word below RSP. -/
@[expose] public def stTpl : Tpl where
  sizes := [8]
  regs := [(.rsp, .ptr 0 8)]

theorem stTpl_S : stTpl.S = stT := rfl

theorem stop_walk : ∀ i ∈ stopCuts, ∃ l S', l ∈ stopEntries ∧
    run code (jumpTable code) [] i stT = some [⟨[], S', .call l (i + 1)⟩] := by
  intro i hi
  simp only [stopCuts, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact ⟨_, _, by simp [stopEntries], wS411⟩
  · exact ⟨_, _, by simp [stopEntries], wS420⟩
  · exact ⟨_, _, by simp [stopEntries], wS423⟩
  · exact ⟨_, _, by simp [stopEntries], wS426⟩

section
variable [Host] {k : Nat}

/-- **A call of a stop entry**: at one of `stopCuts`, with the 8 bytes below RSP data memory that
does not wrap around, the machine reaches the stop entry. -/
public theorem stop_at (hp : Placed code k) {i : Nat} (hi : i ∈ stopCuts) {m : MachineData}
    (hmap : Mapped m.dmem (rspOf m - 8#64) 8) (hnw : NoWrap (rspOf m - 8#64) 8) :
    Eventually (step1 Host.exe) AtStop ⟨m, Host.addrOf (k + i)⟩ := by
  obtain ⟨l, S', hl, hw⟩ := stop_walk i hi
  let env := stTpl.env m [(rspOf m - 8#64, 8)] (fun _ ↦ 0) (Host.addrOf (k + (i + 1))).toBitVec
  have hwf : env.WFRo := Tpl.wf_of (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he; exact ⟨hmap, hnw⟩)
    (fun r r' b b' n n' _ hne hb hb' ↦ by
      rcases r with _ | r <;> rcases r' with _ | r'
      · exact absurd rfl hne
      all_goals simp at hb hb')
  have hm : Match env stT m := by
    rw [← stTpl_S]
    refine Tpl.match_of (by simp [RegionsOk, stTpl]) (fun p hp ↦ ?_) (fun p hp ↦ by simp [stTpl] at hp)
      (fun p hp ↦ by simp [stTpl] at hp) (fun p hp ↦ by simp [stTpl] at hp)
      (fun w hw ↦ by simp [stTpl] at hw) (fun p hp ↦ by simp [stTpl] at hp)
    simp only [stTpl, List.mem_singleton] at hp
    subst hp
    show rspOf m = rspOf m - 8#64 + BitVec.ofInt 64 8
    exact (BitVec.sub_add_cancel _ _).symm
  refine walk_then hp hw hwf ⟨rfl, trivial⟩ rfl hm ⟨fun st hl' ↦ ?_, trivial⟩
  exact .done _ ⟨l, hl, hl'.2.2.1⟩

end

end ProverX64V3Clmul.Ntt.Transpose
