module

public import ProverX64V3Clmul.Ntt.Transform.Facts

/-!
# The dispatches' protected bytes are mapped at `transform`'s entry

The held draft R1'(a) states `Fresh` off the MAPPED bytes of `transform`'s frame, regions and the sink's call slot,
at the entry. `fresh_off_of_entry` (`HandOver/Lift.lean`) turns it into `Fresh` off the bytes the deep pass's and the
hand-over's jobs protect, given those bytes mapped at the entry: the frame (`StackOk`), where the jobs' environments
and captures are; the sink's call slot (`VtableSlotAt`); the window's words (`WindowAt`).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

@[expose] public section

section
variable [Kraken.Labels] {c : Call}

/-- **The frame's bytes are mapped at the entry** (`StackOk`). -/
theorem Pre.entry_frame_mapped (h : Pre c) {q : BitVec 64} (hq : scratchRet c.m0 c.S q) :
    (c.m0.dmem.get? q).isSome := by
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
  exact h.stackOk.2.2 i hi

/-- **The frame's bytes are off the sink's bytes `J`** (`TransformPre`): the jobs' environments and captures there,
`a8`'s two words among them (`DeepInPlaceSpec`'s `(a8, 16)`), are none of the sink's. -/
theorem Pre.frame_off_J (h : Pre c) {q : BitVec 64} (hq : scratchRet c.m0 c.S q) : ¬ c.J q :=
  h.pre.2.2.2.2.2.1 q hq

/-- **The sink's call slot is mapped at the entry** (`VtableSlotAt`). -/
theorem Pre.entry_slot_mapped (h : Pre c) {q : BitVec 64}
    (hq : InRange (c.a.sink.vtable + BitVec.ofNat 64 vtableCall) 8 q) : (c.m0.dmem.get? q).isSome := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, hvt, -⟩ := h.pre
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
  exact hvt.1.1 i hi

/-- **The window's words are mapped at the entry** (`WindowAt`). -/
theorem Pre.entry_win_mapped (h : Pre c) {q : BitVec 64}
    (hq : InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q) : (c.m0.dmem.get? q).isSome := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, hW, -⟩ := h.pre
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
  exact hW.2.2.2.2.2.2.2 i hi

end

end

end ProverX64V3Clmul.Ntt.Transform
