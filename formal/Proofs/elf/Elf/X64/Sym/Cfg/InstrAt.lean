module

public import Elf.X64.Sym.Cfg.Step1

/-!
# The instruction at a cut, in the laid out program

A segment of a call that ends with an atomic access names the instruction the machine is about to run
(the pool's `AtomicAt`: the laid out program's directive at the machine's address). `At2.instrAt`: at cut
`A` of code placed at `k`, the instruction `code[A.i]` is the laid out program's directive `k + A.i`, of
positive size, at the machine's address.
-/

namespace NativeRustcX64.Sym.Cfg

public section

section
variable [Host]

/-- **The instruction at a cut is the laid out program's directive at the machine's address.** -/
theorem At2.instrAt {code : List Directive} {k : Nat} (hp : Placed code k) {m0 : MachineData} {fsz : Nat}
    {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz Out H A P g st) {i : Instr} (hi : code[A.i]? = some (.instr i)) :
    ∃ sz, Host.exe.program[k + A.i]? = some { directive := .instr i, size := sz } ∧ 0 < sz ∧
      Host.exe.addrOf (k + A.i) = st.pc ∧ Host.exe.addrOf (k + A.i + 1) = Host.addrOf (k + A.i + 1) := by
  have hd : Host.prog[k + A.i]? = some (.instr i) := hp.1.getElem?_of hi rfl
  exact ⟨_, by rw [Host.exe_getElem?, hd]; rfl, instr_size_pos hd, hA.pc.symm, rfl⟩

end

end

end NativeRustcX64.Sym.Cfg
