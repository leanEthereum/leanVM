module

public import Bridge.Elf.X64.Basic

/-!
# A run that stays in the code until it leaves it, for x86-64

`Eventually (step1 Host.exe) post s` says that every execution from `s` reaches a state of `post`.
It says nothing of the states before it, so with `post` at the return address (the 8 bytes at RSP) it also holds
of a run that passes that address while the function is still running. `RunsUntilExit Fs post s`
says where the run is until then: at directives of the placed functions `Fs`, until its first state
outside them, of which `post` holds. With `post` at a return address outside `Fs`, it states that the
call returned: the machine left the code of `Fs` there and nowhere before. `Fs` lists the function
and every function it runs, so a program counter in a callee's code counts as inside.

A function's statement takes how the call ends as a parameter (`CallEnd`): `Reaches`, that a state
at the return address is reached, or `ReturnsFrom Fs`, that the call returned.
-/

namespace NativeRustcX64

@[expose] public section

variable [Host]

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

@[expose] public section

/-- A way to say that a call ends: of a return address, a claim on the final state and the entry
state. A function's statement takes it as a parameter, so that both ways below are stated under the
same hypotheses. -/
abbrev CallEnd : Type := ∀ [Host], Int64 → (MachineState → Prop) → MachineState → Prop

/-- Every execution from `s` reaches a state of `post`. Nothing is said of the states before it, so
with `post` at the return address it does not say that the function ran to its `ret`. -/
abbrev Reaches : CallEnd := fun _ post s ↦ Eventually (step1 Host.exe) post s

/-- The call returns: with the return address `retAddr` outside `Fs`, every execution from `s`
stays in `Fs` until it leaves it, at a state of `post`. With `retAddr` inside `Fs`, no run stays in
`Fs` until it leaves it at `retAddr`, so the premise is needed. -/
abbrev ReturnsFrom (Fs : List (List Directive)) : CallEnd :=
  fun retAddr post s ↦ ¬ Inside Fs retAddr → RunsUntilExit Fs post s

end

end NativeRustcX64
