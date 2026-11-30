module

public import X86.Pilot.IsaFromIvBack

/-!
# `Program::from`: the steps proved so far

`store`: `Steps.store` from a store (`sturn`), the last store (`slast`), `malloc(9)` (`toB`) and the walk to the IV
loop's head (`fromB`). `ivTurn`: an IV turn to the next head or the call `keccak_hash` (`ivCall`, `ivBack`).
-/

namespace X86.Pilot.IsaFrom

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Pilot.MallocKit
open X86.Code.F.From

@[expose] public section

section
variable [AllocModel] [XHost]

/-- **A store**: the next column, the next instruction's head, or after the last instruction the IV loop's head. -/
theorem store {k : Nat} (hp : Placed code k) (hml : Spec (Labels.label "malloc") MallocPre (NonNull MallocPost))
    {m : MachineData} (hpre : Pre m) {P : BitVec 64} {pc j : Nat} {st : MachineState} (hA : AtS k m P pc j st) :
    Eventually (stepX) (fun st' => AtS k m P pc (j + 1) st' ∨ AtH k m P (pc + 1) st' ∨
      ∃ d2, AtV k m P d2 0 st') st := by
  by_cases hj : j < 14
  · exact Eventually.mono (sturn hp hpre hA hj) fun _ h => .inl h
  · have h14 : j = 14 := by have := hA.j14; omega
    subst h14
    refine Eventually.bind (slast hp hpre hA) fun st1 h1 => ?_
    rcases h1 with h1 | h1
    · exact .done _ (.inr (.inl h1))
    · refine Eventually.bind (toB hml hpre h1) fun st2 ⟨p, h2⟩ => ?_
      exact Eventually.mono (fromB hp hpre h1.mid h2) fun _ h => .inr (.inr ⟨st1.data, h⟩)

/-- **An IV turn**: the next head, or the call `keccak_hash` after the last word. -/
theorem ivTurn {k : Nat} (hp : Placed code k) (hse : Spec (Labels.label seL) SpecExtend.Pre SpecExtend.PostLv)
    {m : MachineData} (hpre : Pre m) {P : BitVec 64} {d2 : MachineData} {w : Nat} {st : MachineState}
    (hA : AtV k m P d2 w st) :
    Eventually (stepX) (fun st' => AtV k m P d2 (w + 1) st' ∨ AtK k m P d2 st') st :=
  Eventually.bind (ivCall hp hse hpre hA) fun _ h => ivBack hp hpre h

end

end

end X86.Pilot.IsaFrom
