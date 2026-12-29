module

public import ProverX64V3Clmul.Shim.Spec

/-!
# The allocation failure entries that are also `AbortStop` (x86-64)

`AllocAbort`: `AtAllocFailure` and the trusted `AbortStop` together. `AbortStop` has `raw_vec::handle_error` only with RDI not `0`; `AtAllocFailure` has it with any
RDI. `SpecOrAbort`: a contract whose run returns or reaches `AllocAbort`.

These are predicates on labels, under any `Kraken.Labels`: a state at `handle_error` with RDI `0` satisfies `AllocAbort` if an entry of `abortEntries` has the
same address. Nothing here says that the process ends, or that a run reaches the label.
-/

namespace ProverX64V3Clmul.Runtime

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement

@[expose] public section

/-- **An allocation failure's entry that is an `AbortStop`.** -/
def AllocAbort [Kraken.Labels] (st : MachineState) : Prop := AtAllocFailure st ∧ AbortStop st

/-- **A contract whose run returns or reaches `AllocAbort`**: from `entry`, in any state `m` satisfying `P`, the machine inevitably returns as in `Spec`
or reaches `AllocAbort`. -/
def SpecOrAbort [Host] (entry : Int64) (P : MachineData → Prop) (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ m, P m → Eventually (step1 Host.exe)
    (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ∨ AllocAbort st) ⟨m, entry⟩

end

public section

/-- `handle_alloc_error`. -/
theorem AllocAbort.of_alloc [Kraken.Labels] {st : MachineState}
    (h : st.pc = Kraken.label! "_RNvNtCsgFX3jaOk65H_5alloc5alloc18handle_alloc_error") : AllocAbort st :=
  ⟨⟨_, by simp [allocFailureEntries], h⟩, .inl ⟨_, by simp [abortEntries], h⟩⟩

/-- `raw_vec::handle_error` with RDI not `0`. -/
theorem AllocAbort.of_raw [Kraken.Labels] {st : MachineState} (h : st.pc = Kraken.label! rawVecHandleErrorLabel) (h0 : reg st.data .rdi ≠ 0) :
    AllocAbort st :=
  ⟨⟨_, by simp [allocFailureEntries, rawVecHandleErrorLabel], h⟩, .inr ⟨h, h0⟩⟩

theorem SpecOrAbort.orAlloc [Host] {entry : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} (h : SpecOrAbort entry P Q) :
    Shim.SpecOrAlloc entry P Q := fun m hm ↦ (h m hm).mono fun _ h ↦ h.imp_right (·.1)

theorem SpecOrAbort.orStop [Host] {entry : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} (h : SpecOrAbort entry P Q) :
    SpecOrStop entry P Q := h.orAlloc.orStop

end

end ProverX64V3Clmul.Runtime
