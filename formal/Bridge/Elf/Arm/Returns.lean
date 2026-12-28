module

public import Bridge.Elf.Arm.Basic

/-!
# A run that stays in the code until it leaves it, for AArch64

`Eventually (step1 Host.exe) post s` says that every execution from `s` reaches a state of `post`.
It says nothing of the states before it, so with `post` at the return address (the link register X30) it also holds
of a run that passes that address while the function is still running. `RunsUntilExit Fs post s`
says where the run is until then: at directives of the placed functions `Fs`, until its first state
outside them, of which `post` holds. With `post` at a return address outside `Fs`, it states that the
call returned: the machine left the code of `Fs` there and nowhere before. `Fs` lists the function
and every function it runs, so a program counter in a callee's code counts as inside.
-/

namespace NativeRustcArm

@[expose] public section

variable [NativeRustcArm.Host]

/-- `pc` is at a directive of a function of `Fs`, wherever the program holds one: for some `F` of
`Fs` placed at directive `k` of the program, `pc` is the address of one of `F`'s directives. -/
def Inside (Fs : List (List Directive)) (pc : Int64) : Prop :=
  ∃ F ∈ Fs, ∃ k, Placed F k ∧ ∃ j < F.length, pc = Host.addrOf (k + j)

/-- One step of the machine from a state at a directive of `Fs`: Kraken's `step1` of the program,
which a state outside `Fs` cannot take. -/
def stepIn (Fs : List (List Directive)) (s : MachineState) (post : MachineState → Prop) : Prop :=
  Inside Fs s.pc ∧ step1 Host.exe s post

/-- Every execution from `s` stays at directives of `Fs` until its first state outside them, and
`post` holds of that state. It is `Eventually` with every step taken inside `Fs` and the goal
outside it, so it implies `Eventually (step1 Host.exe) post s`. -/
def RunsUntilExit (Fs : List (List Directive)) (post : MachineState → Prop) (s : MachineState) :
    Prop :=
  Eventually (stepIn Fs) (fun st ↦ ¬ Inside Fs st.pc ∧ post st) s

end

end NativeRustcArm
