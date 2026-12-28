module

public import Elf.X64.Returns
public import NativeRustcX64.Mem.Memset

/-!
# `memset` returns

`memset_specIn`: rustc's x86-64 `memset`, placed anywhere in the program and entered with a return
address (the address at RSP) outside its code, stays in its code until it leaves it, and leaves it at the
return address with `MemsetPost`. It is `memset_spec` in the host whose instructions outside
`memset` are data (`SpecIn.of_spec`): `memset` is not run again. `not_runsUntilExit_memset`: the premise
on the return address is needed.
-/

namespace NativeRustcX64.Mem.Memset

open NativeRustcX64 NativeRustcX64.Common.Memset

public section

variable [Host] {k : Nat}

theorem memset_specIn (hp : Placed code k) :
    SpecIn [code] (label NativeRustcX64.Common.Memset.entryLabel) MemsetPre MemsetPost := by
  have h := @memset_spec (Host.confineTo [code]) k (hp.confineTo List.mem_cons_self)
  rw [Host.label_confineTo] at h
  exact SpecIn.of_spec h

/-- `memset_specIn` needs its premise on the return address: entered with the return address at its
own entry, `memset` does not stay in its code until it leaves it at the return address. -/
theorem not_runsUntilExit_memset (hp : Placed code k) {m : MachineData}
    (hret : retOf m = label NativeRustcX64.Common.Memset.entryLabel) {post : MachineState → Prop}
    {s : MachineState} : ¬ RunsUntilExit [code] (fun st ↦ st.pc = retOf m ∧ post st) s :=
  not_runsUntilExit_of_inside
    (hret ▸ hp.inside_label List.mem_cons_self NativeRustcX64.Common.Memset.entry_at)

end

/--
info: 'NativeRustcX64.Mem.Memset.memset_specIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms memset_specIn

/--
info: 'NativeRustcX64.Mem.Memset.not_runsUntilExit_memset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms not_runsUntilExit_memset

end NativeRustcX64.Mem.Memset
