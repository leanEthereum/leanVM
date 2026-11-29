module

public import X86.Pilot.NC35Body

/-!
# `Terms::project`'s pool task (`New_call_35`): the body from its three parts

`TaskOk` for the concrete `BP` and `V35`, from the prelude (`PreludeOk`, directives 32 to 134), the `h` loop's turn
(`HTurnOk`, by `Sym.loop` over the blocks left) and `finish` (`FinishOk`).
-/

namespace X86.Pilot.NC35BodyTask

open X86.Sym X86.Pilot.NC35Model X86.Pilot.NC35Body

@[expose] public section

variable [AllocModel] [Host]

/-- **The prelude** (32 to 134): from a task's head to the `h` loop's head at the range's first block, the head's
memory the cuts' `d0`. -/
def PreludeOk (k : Nat) : Prop :=
  ∀ m, Pre m → BP m → ∀ t st, AtH k m t st →
    Eventually (step1 Host.exe) (fun st' => ∃ A, At134 k m t (bS m t) st.data.dmem A st') st

/-- **The `h` loop**: from block `h`'s head, every turn, to `finish`'s start. -/
theorem hloop {k : Nat} (ht : HTurnOk k) {m : MachineData} (hpre : Pre m) (hP : BP m) {t h : Nat} {d0 : DataMem}
    {A : Alc} (st : MachineState) (hH : At134 k m t h d0 A st) :
    Eventually (step1 Host.exe) (At600 k m t d0 A) st :=
  Sym.loop (Q := At600 k m t d0 A) (fun n st => ∃ h, n = bE m t - h ∧ At134 k m t h d0 A st)
    (fun _ st ⟨h, hn, hH⟩ => Eventually.mono (ht m hpre hP t h d0 A st hH) fun st' h' =>
      h'.elim (fun h' => .inr ⟨_, by have := hH.hi; have := h'.hi; omega, h + 1, rfl, h'⟩) .inl)
    ⟨h, rfl, hH⟩

/-- **The body** (`TaskOk` for `BP` and `V35`), from its three parts. -/
theorem taskOk {k : Nat} (hpl : PreludeOk k) (ht : HTurnOk k) (hf : FinishOk k) : TaskOk k BP V35 :=
  fun m hpre hP t st hH => Eventually.bind (hpl m hpre hP t st hH) fun st1 ⟨A, h1⟩ =>
    Eventually.bind (hloop ht hpre hP st1 h1) fun st2 h2 => hf m hpre hP t _ A st2 h2

end

end X86.Pilot.NC35BodyTask
