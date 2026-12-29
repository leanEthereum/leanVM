module

public import ProverAsm.Witness.X64.Lanes.Tpl
public meta import ProverAsm.Witness.X64.Lanes.Tpl
public import ProverAsm.Witness.X64.BlockLanes.Cuts
public meta import ProverAsm.Witness.X64.BlockLanes.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessBlockLanesInto
public import ProverAsm.Runtime.X64.FailStop

/-!
# `block_lanes_into`'s calls of stop entries

A failed allocation ends in a call of `handle_error` with the alignment `8` in RDI (`FailStop`), which never returns.
`stop_at`: at such a call (`stopSites`), with the 8 bytes below RSP data memory (where the call
pushes its return address), the machine is at a failed allocation's stop.
-/

namespace ProverAsm.Witness.X64.BlockLanes.Into

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.WitnessBlockLanesInto
open ProverAsm.Witness.X64.Lanes (Tpl)
open ProverAsm.Runtime (FailStop rawVecHandleErrorLabel)

@[expose] public section

/-- A call's template: the 8 bytes below RSP. -/
def stT : Tpl where
  sizes := [8]
  regs := [(.rsp, .ptr 0 8)]

end

set_option Elab.async false

public section

sym_walk wS692 := run code jt [] 692 stT.S
sym_walk wS681 := run code jt [] 681 stT.S
sym_walk wS686 := run code jt [] 686 stT.S

end

theorem stop_walk : ∀ i ∈ stopSites, ∃ S' j, S'.reg .rdi = some (.reg .rdi) ∧
    run code jt [] i stT.S = some [⟨[], S', .call rawVecHandleErrorLabel j⟩] := by
  intro i hi
  simp only [stopSites, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl
  · refine ⟨_, _, ?_, wS692⟩; decide +kernel
  · refine ⟨_, _, ?_, wS681⟩; decide +kernel
  · refine ⟨_, _, ?_, wS686⟩; decide +kernel

section
variable [Host] {k : Nat}

/-- **A call of a stop entry**: at one of `stopSites`, with the 8 bytes below RSP data memory that
does not wrap around, the machine is at a failed allocation's stop. -/
public theorem stop_at (hp : Placed code k) {i : Nat} (hi : i ∈ stopSites) {m : MachineData}
    (hr : m.regs.get64 .rdi ≠ 0)
    (hmap : Mapped m.dmem (rspOf m - 8#64) 8) (hnw : NoWrap (rspOf m - 8#64) 8) :
    Eventually (step1 Host.exe) FailStop ⟨m, Host.addrOf (k + i)⟩ := by
  obtain ⟨S', j, hl, hw⟩ := stop_walk i hi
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
  refine .done _ ⟨hl'.2.2.1, ?_⟩
  rw [show NativeRustcX64.reg st.data .rdi = _ from hl'.1.regs .rdi _ hl]
  exact hr

end

end ProverAsm.Witness.X64.BlockLanes.Into
