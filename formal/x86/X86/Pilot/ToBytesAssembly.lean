module

public import X86.Pilot.ToBytesExit
public import X86.Pilot.ToBytesS38

/-!
# `AggregateProof::to_bytes`: the contract from the steps left

`spec_of_parts`: the contract from the entry step (`Steps.entry`) and the phase's steps (`PSteps`), every other
top-level step proved (`pturn`, `s38`, `sturn`, `s86`, `exit513`) and the loops composed (`spec_of_steps`,
`phase_of_steps`).
-/

namespace X86.Pilot.ToBytes

open X86.Sym X86.Code.F.To_bytes X86.Alloc X86.AllocModel

@[expose] public section

section
variable [AllocModel] [XHost]

/-- **The contract from the entry and the phase's steps**, `spec_extend`'s two copies given. -/
theorem spec_of_parts {k : Nat} (hp : Placed code k)
    (hse1 : Spec (Labels.label X86.Code.F.Spec_extend.sym) SpecExtend.Pre SpecExtend.PostLv)
    (hse3 : Spec (Labels.label X86.Code.F.Spec_extend_3.sym) SpecExtend.Pre SpecExtend.PostLv)
    (hentry : ∀ m, Pre m → Eventually (stepX) (fun st => A28 k m 0 st ∨ A38 k m st) ⟨m, Host.addrOf k⟩)
    (hph : PSteps k) : Spec (Host.addrOf k) Pre PostT :=
  spec_of_steps ⟨hentry, fun _ h i st hA => pturn hp hse1 h i st hA, fun _ h st hA => s38 hp hse3 h st hA,
    fun _ h j st hA => sturn hp hse3 h j st hA, fun _ h st hA => s86 hp hse3 h st hA,
    fun m h p st hA => phase_of_steps hph m h p st hA, fun _ h st hA => exit513 hp h st hA⟩

end

end

end X86.Pilot.ToBytes
