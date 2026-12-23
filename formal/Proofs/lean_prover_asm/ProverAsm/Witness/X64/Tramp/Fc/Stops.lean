module

public import ProverAsm.Witness.X64.Lanes.Tpl
public meta import ProverAsm.Witness.X64.Lanes.Tpl
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessWitnessClosure0
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessWitnessClosure0
public import Bridge.ProverAsm.Statement.Runtime.Basic

/-!
# `from_committed`'s trampoline's calls of stop entries

The trampoline's failed checks and allocations end in a direct call of a panic entry or of
`handle_error` (`stopEntries`), which never returns. `stop_at`: at such a call (`stopSites`), with
the 8 bytes below RSP data memory (where the call pushes its return address), the machine reaches
the stop entry.
-/

namespace ProverAsm.Witness.X64.Tramp.Fc

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.WitnessWitnessClosure0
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

-- The calls of `panic_bounds_check` (the transpose's, ι's and the gather's), `slice_index_fail`,
-- `panic_fmt` and `handle_error` (the three allocations').
sym_walk wS909 := run code (jumpTable code) [] 909 stT.S
sym_walk wS915 := run code (jumpTable code) [] 915 stT.S
sym_walk wS921 := run code (jumpTable code) [] 921 stT.S
sym_walk wS937 := run code (jumpTable code) [] 937 stT.S
sym_walk wS944 := run code (jumpTable code) [] 944 stT.S
sym_walk wS949 := run code (jumpTable code) [] 949 stT.S
sym_walk wS957 := run code (jumpTable code) [] 957 stT.S
sym_walk wS962 := run code (jumpTable code) [] 962 stT.S

end

/-- The calls of stop entries. -/
@[expose] public def stopSites : List Nat := [909, 915, 921, 937, 944, 949, 957, 962]

theorem stop_walk : ∀ i ∈ stopSites, ∃ l S', l ∈ stopEntries ∧
    run code (jumpTable code) [] i stT.S = some [⟨[], S', .call l (i + 1)⟩] := by
  intro i hi
  simp only [stopSites, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, _, by simp [stopEntries], wS909⟩
  · exact ⟨_, _, by simp [stopEntries], wS915⟩
  · exact ⟨_, _, by simp [stopEntries], wS921⟩
  · exact ⟨_, _, by simp [stopEntries], wS937⟩
  · exact ⟨_, _, by simp [stopEntries], wS944⟩
  · exact ⟨_, _, by simp [stopEntries], wS949⟩
  · exact ⟨_, _, by simp [stopEntries], wS957⟩
  · exact ⟨_, _, by simp [stopEntries], wS962⟩

section
variable [Host] {k : Nat}

/-- **A call of a stop entry**: at one of `stopSites`, with the 8 bytes below RSP data memory that
does not wrap around, the machine reaches the stop entry. -/
public theorem stop_at (hp : Placed code k) {i : Nat} (hi : i ∈ stopSites) {m : MachineData}
    (hmap : Mapped m.dmem (rspOf m - 8#64) 8) (hnw : NoWrap (rspOf m - 8#64) 8) :
    Eventually (step1 Host.exe) AtStop ⟨m, Host.addrOf (k + i)⟩ := by
  obtain ⟨l, S', hl, hw⟩ := stop_walk i hi
  let env := stT.env m [(rspOf m - 8#64, 8)] (fun _ ↦ 0) (Host.addrOf (k + (i + 1))).toBitVec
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

end ProverAsm.Witness.X64.Tramp.Fc
