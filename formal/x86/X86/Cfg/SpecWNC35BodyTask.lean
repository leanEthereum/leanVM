module

public import X86.Cfg.SpecWNC35Kit2
public import X86.Cfg.SpecWNC35Walks
public import X86.Cfg.SpecWNC35Div
public import X86.Pilot.NC35BodyTask

/-!
# `Terms::project`'s pool task, every step's writes confined: `NC35BodyTask`

`hloop`, `taskOk` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC35BodyTask

open X86.Sym X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Cfg

section
variable [AllocModel] [XHost]

/-- **The `h` loop**: from block `h`'s head, every turn, to `finish`'s start. -/
theorem hloopW {k : Nat} (ht : HTurnOkW k) {m : MachineData} (hpre : Pre m) (hP : BP m) {t h : Nat} {d0 : DataMem}
    {A : Alc} (st : MachineState) (hH : At134 k m t h d0 A st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (At600 k m t d0 A) st :=
  Sym.loop (tr := wstepX Alloc.Reg (Wt m)) (Q := At600 k m t d0 A) (fun n st => ∃ h, n = bE m t - h ∧ At134
      k m t h d0 A st)
    (fun _ st ⟨h, hn, hH⟩ => Eventually.monoWX (ht m hpre hP t h d0 A st hH) fun st' h' =>
      h'.elim (fun h' => .inr ⟨_, by have := hH.hi; have := h'.hi; omega, h + 1, rfl, h'⟩) .inl)
    ⟨h, rfl, hH⟩

/-- **The body** (`TaskOk` for `BP` and `V35`), from its three parts. -/
theorem taskOkW {k : Nat} (hpl : PreludeOkW k) (ht : HTurnOkW k) (hf : FinishOkW k) : TaskOkW k BP V35 :=
  fun m hpre hP t st hH => Eventually.bindWX (hpl m hpre hP t st hH) fun st1 ⟨A, h1⟩ =>
    Eventually.bindWX (hloopW ht hpre hP st1 h1) fun st2 h2 => hf m hpre hP t _ A st2 h2

end

end X86.Pilot.NC35BodyTask

end
