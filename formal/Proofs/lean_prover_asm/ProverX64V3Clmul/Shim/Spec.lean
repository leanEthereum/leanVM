module

public import Bridge.ProverAsm.Statement.Prove

/-!
# The shim's contract vocabulary

What the contracts of the shim's callees (`Shim/Contracts.lean`, `Program::new`'s) are stated with:
a contract whose run may stop on an allocation failure (`SpecOrAlloc`), a runtime call that writes
the caller's memory and gives the runtime nothing (`RtPostW`), the caller's objects (`CallerObjs`).
-/

namespace ProverX64V3Clmul.Shim

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement

@[expose] public section

/-- **A contract whose run may stop on an allocation failure**: from `entry`, in any state `m`
satisfying `P`, the machine inevitably returns as in `Spec` or reaches an allocation failure's
entry (`AtAllocFailure`). -/
def SpecOrAlloc [Host] (entry : Int64) (P : MachineData → Prop)
    (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ m, P m → Eventually (step1 Host.exe)
    (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ∨ AtAllocFailure st)
    ⟨m, entry⟩

/-- An allocation failure's entry is a stop entry. `AtAllocFailure` says only that the program
counter is one of `allocFailureEntries`: neither this nor `SpecOrAlloc` proves that an allocation
failed, nor settles the held decision 14(c). -/
theorem atStop_of_atAllocFailure [Kraken.Labels] {st : MachineState} (h : AtAllocFailure st) :
    AtStop st := by
  obtain ⟨l, hl, hpc⟩ := h
  refine ⟨l, ?_, hpc⟩
  simp only [allocFailureEntries, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl <;> simp [stopEntries]

/-- **A contract that stops only on an allocation failure may stop** (`SpecOrStop`). -/
theorem SpecOrAlloc.orStop [Host] {entry : Int64} {P : MachineData → Prop}
    {Q : MachineData → MachineData → Prop} (h : SpecOrAlloc entry P Q) : SpecOrStop entry P Q :=
  fun m hm ↦ (h m hm).mono fun _ h ↦ h.imp_right atStop_of_atAllocFailure

/-- The return of a call into the runtime that writes the caller's memory `W`: `RtPost` with `W`,
the runtime owning afterwards only what it owned or what was not data memory (none of `W`). -/
def RtPostW [Kraken.Labels] (rt : Runtime) (S : Nat) (σ σ' : RtState) (W : BitVec 64 → Prop)
    (m m' : MachineData) : Prop :=
  RtPost rt S σ σ' W m m' ∧ ∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone

/-- The caller's objects `L` (address, byte count) are data memory, do not wrap around, and are
apart from the runtime's memory and from the call's stack. -/
def CallerObjs [Kraken.Labels] (σ : RtState) (m : MachineData) (S : Nat)
    (L : List (BitVec 64 × Nat)) : Prop :=
  ∀ q ∈ L, Mapped m.dmem q.1 q.2 ∧ NoWrap q.1 q.2 ∧
    ∀ i < q.2, ¬ σ.own (q.1 + BitVec.ofNat 64 i) ∧ ¬ scratchRet m S (q.1 + BitVec.ofNat 64 i)

end

end ProverX64V3Clmul.Shim
