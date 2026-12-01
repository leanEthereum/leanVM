module

public import X86Bridge.Basic
public import X86.Pilot.EndGate

/-!
# `FvEndStatement`'s precondition is satisfiable

The gate of `X86.Pilot.EndGate` for `formal/`'s target: on the empty input `fvProve` answers `Error::Decode`
(`fvProve_nil`), so for any guest bytes of at most `2^32` bytes a state of a host of the program with libc's allocator
satisfies `X86.End.PreS` (`fvPre_satisfiable`).
-/

@[expose] public section

namespace X86Bridge

open X86 X86.End

/-- **No input decodes from no bytes.** -/
theorem fvProve_nil (cap : ℕ) : LeanVM.FvEntry.fvProve [] cap = .error .decode := by
  have h : ∀ v, LeanVM.FvEntry.decodeInput v [] = none := fun _ => rfl
  simp only [LeanVM.FvEntry.fvProve, LeanVM.FvEntry.fvProveWith, h]
  rfl

/-- **`PreS` is satisfiable for `formal/`'s target** (`Pre`, one thread). -/
theorem fvPre_satisfiable (guestBytes : List UInt8) (hg : guestBytes.length ≤ 2 ^ 32) :
    ∃ (_ : XHost) (_ : AllocModel), Host.prog = X86.Code.prog ∧ Alloc.Libc ∧ ∃ m : MachineData,
      PreS (fvTarget guestBytes) stackBytes m :=
  X86.Pilot.EndGate.pre_satisfiable (fvTarget guestBytes) rfl rfl hg [] (by simp) 0 (by simp) fun h =>
    LeanVM.FvEntry.FvError.noConfusion (Except.error.inj ((fvProve_nil 0).symm.trans h))

end X86Bridge

end
