module

public import X86.Pilot.Program
public import X86.Pilot.GrowNNProgram
public import X86.Pilot.SweepLMCProgram
public import X86.Pilot.DRdSpec
public import X86.Pilot.DRdS139d
public import X86.Pilot.DRdWalks
public import X86.Sym
public import X86.Pilot.DRdS154d
public import X86.Pilot.DRdS167Q
public import X86.Pilot.DRdS173d
public import X86.Pilot.DRdS191Kit
public import X86.Pilot.DRdS196b
public import X86.Code.F.Deferred_round_58de4d22
public import X86.Code.Placed

/-!
# Sweep DRd in the program

`drdCalls`: the callees of `aggregation::deferred::round` (`absorb`, `keccak_f`, `Vec::<F128>::reserve`,
`RawVec::grow_one`, libc's `free`) by their program theorems, and `multilinear::fold` by the hypothesis
`hMultilinearFold`, the contract `MlFold` of the code before the verification-stabilized build. That contract is false
of the new code (its frame is 168 bytes and it calls `malloc` at `rsp - 176`, outside `MlFold.Pre`'s 144-byte window),
so `drdCalls` is vacuous: nothing in the program uses it, and it proves nothing about `round`.
-/

namespace X86.Pilot

@[expose] public section

/-- `round`'s callees in the program. -/
theorem drdCalls [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (hMultilinearFold : ∀ (_ : Alloc.Libc), Spec (Host.addrOf X86.Code.F.Multilinear_fold_85cb3a14.offset) MlFold.Pre MlFold.Post) : DRd.Calls where
  ab := Spec.at_entry (X86.Code.F.Absorb_b294ecf2.placed h) X86.Code.F.Absorb_b294ecf2.entry_at (fsAbsorb h)
  kf := Spec.at_entry (X86.Code.F.Keccak256_keccak_f_eceb2b89.placed h) X86.Code.F.Keccak256_keccak_f_eceb2b89.entry_at
    (keccak256KeccakF h)
  rs := Spec.at_entry (X86.Code.F.Reserve_7affa5a9.placed h) X86.Code.F.Reserve_7affa5a9.entry_at (GrowNN.reserve_2 h hlibc)
  go := Spec.at_entry (X86.Code.F.Grow_one_24935e26.placed h) X86.Code.F.Grow_one_24935e26.entry_at (GrowNN.growOne_12 h hlibc)
  fo := Spec.at_entry (X86.Code.F.Multilinear_fold_85cb3a14.placed h) X86.Code.F.Multilinear_fold_85cb3a14.entry_at
    (hMultilinearFold hlibc)
  fr := hlibc.free

end

end X86.Pilot
