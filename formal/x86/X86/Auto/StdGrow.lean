module

public import X86.Auto.Outer
public import X86.Std.VecPush

/-!
# A vector the function owns, grown by `grow_one` (X86/Std adapter)

A vector whose header lies in the frame and whose block the function allocated (`distinct` in `write_phase`): before
`grow_one`, `.heapDrop` gives the block's heap range back to the one-byte outer ranges `J` (`At2H.heapToOut`); the
call goes by `At2H.callOJ` (`LinkCall.lean`: a callee that may free bytes of `J`), whose effect `grown_effJ` gives
from `Grown`: the header's 16 bytes in the call's ranges, the old block in `J`, the new block not data memory at the
call outside the old one, `grow_one`'s window; after it `.heapAdd` makes the new block (`resM`: the header's pointer
word, a result) a heap range again (`At2H.outToHeap`).
-/

namespace X86.Auto

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.PushKit X86.Pilot.GrowKit X86.RustStd

@[expose] public section

section
variable [AllocModel] {a e w : Nat} {v : BitVec 64} {m m' : MachineData}

/-- **`grow_one`'s effect** as a call rule over outer ranges `J` takes it (`At2H.callOJ`'s `hB`): written only the
header's first 16 bytes (`hv`: in the call's ranges `Y`), the old block (`hold`: in `J`), bytes not data memory at
the call, the registry and `grow_one`'s window; the callee-saved registers and DF kept, data memory outside the old
block kept. -/
theorem grown_effJ (hG : Grown a e w v m m') {J : List (BitVec 64 × Nat)} {Y : BitVec 64 → Prop}
    (hv : ∀ q, InRange v 16 q → Y q)
    (hold : ∀ q, InRange (ptrAt m.dmem v) (blkAt m.dmem v e) q → InOuter J q) :
    SameOutside m.dmem m'.dmem (fun q => Y q ∨ InRange (rspOf m - BitVec.ofNat 64 (stack + 216)) (stack + 216) q ∨
      InRange base size q ∨ m.dmem.get? q = none ∨ InOuter J q) ∧
    (∀ r, calleeSaved r = true → m'.regs.get64 r = m.regs.get64 r) ∧
    (∀ q, ¬InOuter J q → (m.dmem.get? q).isSome → (m'.dmem.get? q).isSome) ∧ m'.df = m.df := by
  obtain ⟨-, -, -, -, hmv, hfr, hsv⟩ := hG
  obtain ⟨-, hnw, -, -, -, -, hnew, -⟩ := hmv
  refine ⟨hfr.mono fun q h => ?_, hsv.1, fun q hq h => hsv.2.1 q (fun h' => hq (hold q h')) h, hsv.2.2⟩
  rcases h with h | h | h | h | h
  · exact .inl (hv q h)
  · exact .inr (.inr (.inr (.inr (hold q h))))
  · by_cases ho : InRange (ptrAt m.dmem v) (blkAt m.dmem v e) q
    · exact .inr (.inr (.inr (.inr (hold q ho))))
    · have h' := (inRange_iff hnw).mp h
      obtain ⟨i, hi, rfl⟩ := addr_of_range h'.1 h'.2
      exact .inr (.inr (.inr (.inl (hnew i hi ho))))
  · exact .inr (.inr (.inl h))
  · exact .inr (.inl h)

end

end

end X86.Auto
