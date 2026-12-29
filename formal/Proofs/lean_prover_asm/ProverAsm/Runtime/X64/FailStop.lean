module

public import ProverAsm.Runtime.X64.AllocStop
public import Bridge.ProverAsm.Statement.Prove

/-!
# The stop of a failed `Vec` allocation

`FailStop`: the machine is at `raw_vec::handle_error` with a layout's alignment in RDI, so not at a capacity overflow
(RDI
`0`). It is an `AllocStop`, and the end statement's allocation failure (`AtAllocFailure`) with the capacity overflow
excluded (`FailStop.failure`).
-/

namespace ProverAsm.Runtime

open NativeRustcX64

/-- **The machine is at the stop of a failed `Vec` allocation.** -/
@[expose] public def FailStop [Kraken.Labels] (st : MachineState) : Prop :=
  st.pc = Kraken.label! rawVecHandleErrorLabel ∧ reg st.data .rdi ≠ 0

/-- **A contract whose run stops only at a failed `Vec` allocation**: `SpecOrStop` with `FailStop`. -/
@[expose] public def SpecOrFail [Host] (entry : Int64) (P : MachineData → Prop)
    (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ m, P m → Eventually (step1 Host.exe)
    (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ∨ FailStop st) ⟨m, entry⟩

public section

variable [Kraken.Labels] {st : MachineState}

theorem FailStop.alloc (h : FailStop st) : AllocStop st := .inr h

theorem FailStop.atStop (h : FailStop st) : AtStop st := h.alloc.atStop

omit [Kraken.Labels] in
theorem SpecOrFail.orStop [Host] {entry : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (h : SpecOrFail entry P Q) : SpecOrStop entry P Q := fun m hm ↦ (h m hm).mono fun _ h ↦ h.imp_right FailStop.atStop

/-- A dispatch's claims may end at it: it is a stop entry, and it ends the process. -/
theorem failStop_ok : StopsOk FailStop := ⟨fun _ h ↦ h.atStop, .inl fun _ h ↦ .inr h⟩

/-- **It is the end statement's allocation failure**, not a capacity overflow. -/
theorem FailStop.failure (h : FailStop st) : ProverAsm.Statement.AtAllocFailure st ∧
    (st.pc = Kraken.label! "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error" → reg st.data .rdi ≠ 0) :=
  ⟨⟨_, by simp [ProverAsm.Statement.allocFailureEntries, rawVecHandleErrorLabel], h.1⟩, fun _ ↦ h.2⟩

end

end ProverAsm.Runtime
