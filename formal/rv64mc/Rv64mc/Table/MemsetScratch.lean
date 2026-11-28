/-
  Rv64mc.Table.MemsetScratch

  `memset`'s first contract (`Spec.Runtime.MemsetSpec`) is false at the image: its precondition asks only that the
  range not wrap (`SetPre`), so it admits `memset(NEXT's address, 0, 8)`, which the machine runs (the address is in
  the stack window, aligned) and which zeroes `NEXT`; `Holds`' postcondition keeps `NEXT` growing (`Env.Frame`), so
  the return refutes it (`memset_next_false`). A concrete run the kernel evaluates (`Isa.lrunReturns`,
  `Contract.not_of_lrun`) from `stackTop`, from `CopyScratch`'s entry state (the image's static data, `NEXT` the
  heap's start). `Spec/Runtime/MemsetOwned.lean`'s `MemsetSpecO` excludes it: the destination must be owned.

  ## Main results

  * `memset_next_false`
-/

import Rv64mc.Table.CopyScratch

namespace Rv64mc.Table.MemsetScratch

open RiscvZkvm.Rv64 Lprog Lprog.RiscV MachineChecked.RiscV.Lift Rv64mc.Spec.Runtime
open Rv64mc.Table.CopyScratch (entryM entryRegs onesAtSlot entry_pre entryM_next)

set_option maxRecDepth 100000 in
/-- **`memset`'s first contract is false at the image**: setting the 8 bytes at `NEXT`'s address to zero from
    `stackTop`, it returns with `NEXT` below its value at entry. -/
theorem memset_next_false {need : Nat} (hn : stackLimit.toNat + need ≤ stackTop.toNat) :
    ¬ MemsetSpec env (liftProg Gen.fns) Gen.Idx.CompilerBuiltins.Mem.Memset need := by
  obtain ⟨r', m', hr, hb⟩ := Isa.lrunReturns_spec (I := rvIsa) (body := (Gen.CompilerBuiltins.Mem.Memset.tmpl
      Gen.CompilerBuiltins.Mem.Memset.link).body) (ret := 0x1000#64) (top := stackTop) (k := 1000)
    (s := (some 0, entryRegs nextAddr 0#64 8#64, entryM onesAtSlot))
    (P := fun _ m' => decide ((env.next m').toNat < heapStart.toNat)) (by decide)
  refine Isa.Contract.not_of_lrun Gen.CompilerBuiltins.Mem.Memset.tmpl_eq
    (entry_pre hn _ (show SetPre (entryRegs nextAddr 0#64 8#64) (entryM onesAtSlot) by unfold SetPre NoWrap; decide)) hr
    fun ⟨_, hf, _, _⟩ => ?_
  have h1 := hf.1
  rw [entryM_next] at h1
  have := of_decide_eq_true hb
  omega

end Rv64mc.Table.MemsetScratch

/-- info: 'Rv64mc.Table.MemsetScratch.memset_next_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.MemsetScratch.memset_next_false
