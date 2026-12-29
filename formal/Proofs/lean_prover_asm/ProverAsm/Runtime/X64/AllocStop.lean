module

public import Bridge.ProverAsm.Statement.Runtime.Basic

/-!
# The stops of a failed allocation

`AllocStop`: the PC is the label of `handle_alloc_error`, or the label of `raw_vec::handle_error` with RDI not `0`.
In the pinned Rust, `handle_error` gets a layout's alignment in RDI after a failed allocation, and `0` after a capacity overflow.

These are predicates on labels, under any `Kraken.Labels`. If two labels have the same address, a state at `handle_error` with RDI `0`
can satisfy `AllocStop` by the other label. So they tell the two causes apart only on a host whose labels have different addresses.
Nothing here says what the code at a label does, or that a run reaches it.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- `alloc::handle_alloc_error`'s label. -/
def handleAllocErrorLabel : Label := "_RNvNtCsgFX3jaOk65H_5alloc5alloc18handle_alloc_error"

/-- **The PC is a failed allocation's label**: `handle_alloc_error`, or `raw_vec::handle_error` with RDI not `0`. -/
def AllocStop [Kraken.Labels] (st : MachineState) : Prop :=
  st.pc = Kraken.label! handleAllocErrorLabel ∨ (st.pc = Kraken.label! rawVecHandleErrorLabel ∧ reg st.data .rdi ≠ 0)

/-- **A stop entry that satisfies `AllocStop` when `c` holds.** `c` is a bound on the sizes. Without it the PC may be any
stop entry. -/
def AllocStopIf [Kraken.Labels] (c : Prop) (st : MachineState) : Prop := AtStop st ∧ (c → AllocStop st)

/-- **A contract whose run returns or reaches `AllocStopIf c`**: `SpecOrStop` with `AllocStopIf`. -/
def SpecOrAllocIf [Host] (c : Prop) (entry : Int64) (P : MachineData → Prop) (Q : MachineData → MachineData → Prop) :
    Prop :=
  ∀ m, P m → Eventually (step1 Host.exe)
    (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ∨ AllocStopIf c st) ⟨m, entry⟩

/-- **`T < 2 ^ 56`**, so `128 * T < 2 ^ 63`: a `c` for sizes that are at most `128` bytes for each of `T` threads. -/
def FewThreads (T : Nat) : Prop := T < 2 ^ 56

end

public section

theorem AllocStop.atStop [Kraken.Labels] {st : MachineState} (h : AllocStop st) : AtStop st := by
  rcases h with h | ⟨h, -⟩
  · exact ⟨_, by simp [handleAllocErrorLabel, stopEntries], h⟩
  · exact ⟨_, by simp [rawVecHandleErrorLabel, stopEntries], h⟩

theorem AllocStop.to_if [Kraken.Labels] {c : Prop} {st : MachineState} (h : AllocStop st) : AllocStopIf c st :=
  ⟨h.atStop, fun _ ↦ h⟩

theorem AllocStopIf.weaken [Kraken.Labels] {c c' : Prop} {st : MachineState} (h : AllocStopIf c st) (hc : c' → c) :
    AllocStopIf c' st := ⟨h.1, fun h' ↦ h.2 (hc h')⟩

/-- A stop on a path that `c` excludes. -/
theorem AllocStopIf.dead [Kraken.Labels] {c : Prop} {st : MachineState} (h : AtStop st) (hc : c → False) :
    AllocStopIf c st := ⟨h, fun h' ↦ (hc h').elim⟩

theorem SpecOrAllocIf.orStop [Host] {c : Prop} {entry : Int64} {P : MachineData → Prop}
    {Q : MachineData → MachineData → Prop} (h : SpecOrAllocIf c entry P Q) : SpecOrStop entry P Q :=
  fun m hm ↦ (h m hm).mono fun _ h ↦ h.imp_right fun h ↦ h.1

end

end ProverAsm.Runtime
