module

public import Elf.X64.Sym

/-!
# RSP 8 above its value at entry does not state the return

`spec_pop`: the x86-64 contract `Spec` holds of the one instruction `pop %rax`, entered with the
return address that of the next instruction, whatever follows it in the program. The machine is
at the return address with RSP 8 above its value at entry after that instruction, so the contract
is met while the code that holds it is still running, or never returns. The contract that states
the return (`Elf.X64.Returns`, `SpecIn`) has no such state: its premise asks that the return
address be outside the code.
-/

namespace NativeRustcX64.Sym.Test.EarlyStop

open NativeRustcX64

/-- `pop %rax`. -/
@[expose] public def blk : List Directive := [.instr (.regular .W64 .W64 (.pop (.reg (.low .rax .W64))))]

/-- RSP at the 8-byte region 0. -/
def start : SState := init [8] [(.rsp, .ptr 0 0)]

sym_block blk_exec := exec blk start

/-- `pop %rax` meets the contract of a function that returns, from every state whose return
address is that of the instruction after it. -/
public theorem spec_pop [Host] {k : Nat} (hk : blk.IsInfixAt Host.prog k) :
    Spec (Host.addrOf k) (fun m => StackOk m 0 ∧ retOf m = Host.addrOf (k + 1))
      (fun _ _ => True) := by
  intro m ⟨hstk, hret⟩
  have hwf : (Env.ofMachine m [(rspOf m, 8)]).WF :=
    Env.wf_of ⟨⟨by simpa using hstk.2.2, hstk.2.1⟩, trivial⟩ (by simp)
  refine exec_then hk blk_exec hwf (fun _ h => nomatch h)
    (match_ofMachine ⟨rfl, trivial⟩ ⟨by simp [Sym.eval, rspOf], trivial⟩ trivial trivial trivial)
    fun st hm hpc => .done _ ⟨?_, ?_, trivial⟩
  · exact hpc.trans hret.symm
  · have := hm.regs .rsp _ rfl
    simpa [Sym.eval, rspOf] using this

/--
info: 'NativeRustcX64.Sym.Test.EarlyStop.spec_pop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms spec_pop

end NativeRustcX64.Sym.Test.EarlyStop
