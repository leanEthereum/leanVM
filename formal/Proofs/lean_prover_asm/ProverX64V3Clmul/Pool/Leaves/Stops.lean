module

public import ProverAsm.Witness.X64.Lanes.Tpl
public meta import ProverAsm.Witness.X64.Lanes.Tpl
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Bus.BuildLeavesClosure8Closure0
public meta import Bridge.ProverX64V3Clmul.Code.Bus.BuildLeavesClosure8Closure0
public import Bridge.ProverAsm.Statement.Runtime.Basic

/-!
# `build_leaves`' trampoline: its calls of stop entries

The trampoline's failed checks (an index out of bounds, a slice past a stage, `len` not the fill's
length) jump to a block that calls a panic entry (`stopEntries`), which never returns. The walks
stop at those blocks' heads (`stopSites`). `stop_at`: at such a head, with the 8 bytes below RSP
data memory (where the call pushes its return address), the machine reaches the stop entry.
-/

namespace ProverX64V3Clmul.Pool.Leaves

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Bus.BuildLeavesClosure8Closure0
open ProverAsm.Witness.X64.Lanes (Tpl)
open ProverAsm.Runtime (AtStop stopEntries)

@[expose] public section

/-- A call's template: the 8 bytes below RSP and the 48 above, which the blocks read the
arguments' words from. -/
def stT : Tpl where
  sizes := [56]
  regs := [(.rsp, .ptr 0 8)]

/-- The heads of the blocks that call a stop entry: `slice_index_fail` (`422`, `425`, `430`),
`assert_failed` (`439`), `panic_bounds_check` (`447`, `451`, `455`, `464`, `467`). -/
def stopSites : List Nat := [422, 425, 430, 439, 447, 451, 455, 464, 467]

end

set_option Elab.async false

public section

sym_walk wS422 := run code (jumpTable code) [] 422 stT.S
sym_walk wS425 := run code (jumpTable code) [] 425 stT.S
sym_walk wS430 := run code (jumpTable code) [] 430 stT.S
sym_walk wS439 := run code (jumpTable code) [] 439 stT.S
sym_walk wS447 := run code (jumpTable code) [] 447 stT.S
sym_walk wS451 := run code (jumpTable code) [] 451 stT.S
sym_walk wS455 := run code (jumpTable code) [] 455 stT.S
sym_walk wS464 := run code (jumpTable code) [] 464 stT.S
sym_walk wS467 := run code (jumpTable code) [] 467 stT.S

end

theorem stop_walk : ∀ i ∈ stopSites, ∃ l S' j, l ∈ stopEntries ∧
    run code (jumpTable code) [] i stT.S = some [⟨[], S', .call l j⟩] := by
  intro i hi
  simp only [stopSites, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨_, _, _, ?_, wS422⟩; simp [stopEntries]
  · refine ⟨_, _, _, ?_, wS425⟩; simp [stopEntries]
  · refine ⟨_, _, _, ?_, wS430⟩; simp [stopEntries]
  · refine ⟨_, _, _, ?_, wS439⟩; simp [stopEntries]
  · refine ⟨_, _, _, ?_, wS447⟩; simp [stopEntries]
  · refine ⟨_, _, _, ?_, wS451⟩; simp [stopEntries]
  · refine ⟨_, _, _, ?_, wS455⟩; simp [stopEntries]
  · refine ⟨_, _, _, ?_, wS464⟩; simp [stopEntries]
  · refine ⟨_, _, _, ?_, wS467⟩; simp [stopEntries]

section
variable [Host] {k : Nat}

/-- **A call of a stop entry**: at one of `stopSites`, with the 8 bytes below RSP and the 48 above
it data memory that does not wrap around, the machine reaches the stop entry. -/
public theorem stop_at (hp : Placed code k) {i : Nat} (hi : i ∈ stopSites) {m : MachineData}
    (hmap : Mapped m.dmem (rspOf m - 8#64) 56) (hnw : NoWrap (rspOf m - 8#64) 56) :
    Eventually (step1 Host.exe) AtStop ⟨m, Host.addrOf (k + i)⟩ := by
  obtain ⟨l, S', j, hl, hw⟩ := stop_walk i hi
  let env := stT.env m [(rspOf m - 8#64, 56)] (fun _ ↦ 0) (Host.addrOf (k + j)).toBitVec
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

end ProverX64V3Clmul.Pool.Leaves
