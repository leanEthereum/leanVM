module

public import ProverAsm.Witness.X64.Lanes.Tpl
public meta import ProverAsm.Witness.X64.Lanes.Tpl
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.RunClosure1Closure0
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.RunClosure1Closure0
public import Bridge.ProverAsm.Statement.Runtime.Basic

/-!
# `run`'s trampoline's calls of stop entries

The trampoline's failed checks and allocations end in a direct call of a panic entry or of
`handle_error` (`stopEntries`), which never returns. `stop_at`: at such a call (`stopSites`), with
the 8 bytes below RSP data memory (where the call pushes its return address), the machine reaches
the stop entry.
-/

namespace ProverAsm.Witness.X64.Tramp.Run

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0
open ProverAsm.Witness.X64.Lanes (Tpl)
open ProverAsm.Runtime (AtStop stopEntries)

@[expose] public section

/-- A call's template: the 8 bytes below RSP. -/
def stT : Tpl where
  sizes := [8]
  regs := [(.rsp, .ptr 0 8)]

end

set_option Elab.async false

public section

-- The calls of `slice_index_fail` (a block's instances), `panic` (more than `512` of them) and
-- `handle_error` (the two allocations').
sym_walk wS896 := run code (jumpTable code) [] 896 stT.S
sym_walk wS900 := run code (jumpTable code) [] 900 stT.S
sym_walk wS919 := run code (jumpTable code) [] 919 stT.S
sym_walk wS924 := run code (jumpTable code) [] 924 stT.S

end

/-- The calls of stop entries. -/
@[expose] public def stopSites : List Nat := [896, 900, 919, 924]

theorem stop_walk : ∀ i ∈ stopSites, ∃ l S' j, l ∈ stopEntries ∧
    run code (jumpTable code) [] i stT.S = some [⟨[], S', .call l j⟩] := by
  intro i hi
  simp only [stopSites, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · refine ⟨_, _, _, ?_, wS896⟩; simp [stopEntries]
  · refine ⟨_, _, _, ?_, wS900⟩; simp [stopEntries]
  · refine ⟨_, _, _, ?_, wS919⟩; simp [stopEntries]
  · refine ⟨_, _, _, ?_, wS924⟩; simp [stopEntries]

section
variable [Host] {k : Nat}

/-- **A call of a stop entry**: at one of `stopSites`, with the 8 bytes below RSP data memory that
does not wrap around, the machine reaches the stop entry. -/
public theorem stop_at (hp : Placed code k) {i : Nat} (hi : i ∈ stopSites) {m : MachineData}
    (hmap : Mapped m.dmem (rspOf m - 8#64) 8) (hnw : NoWrap (rspOf m - 8#64) 8) :
    Eventually (step1 Host.exe) AtStop ⟨m, Host.addrOf (k + i)⟩ := by
  obtain ⟨l, S', j, hl, hw⟩ := stop_walk i hi
  let env := stT.env m [(rspOf m - 8#64, 8)] (fun _ ↦ 0) (Host.addrOf (k + j)).toBitVec
  have hwf : env.WFRo := Tpl.wf_of (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he; exact ⟨hmap, hnw⟩)
    (fun r r' b b' n n' _ hne hb hb' ↦ by
      rcases r with _ | r <;> rcases r' with _ | r'
      · exact absurd rfl hne
      all_goals simp at hb hb')
  have hm : Match env stT.S m := by
    refine Tpl.match_of (by simp [RegionsOk, stT]) (fun p hp ↦ ?_) (fun p hp ↦ by simp [stT] at hp)
      (fun p hp ↦ by simp [stT] at hp) (fun p hp ↦ by simp [stT] at hp)
      (fun w hw ↦ by simp [stT] at hw) (fun p hp ↦ by simp [stT] at hp)
    simp only [stT, List.mem_singleton] at hp
    subst hp
    show rspOf m = rspOf m - 8#64 + BitVec.ofInt 64 8
    exact (BitVec.sub_add_cancel _ _).symm
  refine walk_then hp hw hwf ⟨rfl, trivial⟩ rfl hm ⟨fun st hl' ↦ ?_, trivial⟩
  exact .done _ ⟨l, hl, hl'.2.2.1⟩

end

end ProverAsm.Witness.X64.Tramp.Run
