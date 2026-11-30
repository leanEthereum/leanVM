module

public import X86.Pilot.Program
public import X86.Pilot.GrowNNProgram
public import X86.Pilot.SweepLMCProgram
public import X86.Pilot.DRdRest
public import X86.Code.F.Deferred_round
public import X86.Code.Placed

/-!
# Sweep DRd in the program

`aggregation::deferred::round` (`Deferred_round`) by `DRd.spec`: its callees (`absorb`, `keccak_f`,
`Vec::<F128>::reserve`, `RawVec::grow_one`, `multilinear::fold`, libc's `free`) discharged by their program theorems,
libc's allocator succeeding (`deferredRound'`; `deferredRound` takes the steps after `keccak_f`'s return, `DRd.Rest`,
as a hypothesis).
-/

namespace X86.Pilot

@[expose] public section

/-- `round`'s callees in the program. -/
theorem drdCalls [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) : DRd.Calls where
  ab := Spec.at_entry (X86.Code.F.Absorb.placed h) X86.Code.F.Absorb.entry_at (fsAbsorb h)
  kf := Spec.at_entry (X86.Code.F.Keccak256_keccak_f.placed h) X86.Code.F.Keccak256_keccak_f.entry_at
    (keccak256KeccakF h)
  rs := Spec.at_entry (X86.Code.F.Reserve_2.placed h) X86.Code.F.Reserve_2.entry_at (GrowNN.reserve_2 h hlibc)
  go := Spec.at_entry (X86.Code.F.Grow_one_12.placed h) X86.Code.F.Grow_one_12.entry_at (GrowNN.growOne_12 h hlibc)
  fo := Spec.at_entry (X86.Code.F.Multilinear_fold.placed h) X86.Code.F.Multilinear_fold.entry_at
    (multilinearFold h hlibc)
  fr := hlibc.free

/-- **`aggregation::deferred::round`**: its contract (`DRd.Pre`, `DRd.Post`) at its address in the program, its
callees discharged, libc's allocator succeeding; given the steps after `keccak_f`'s return (`DRd.Rest`). -/
theorem deferredRound [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {K : Nat}
    (hr : DRd.Rest X86.Code.F.Deferred_round.offset K) :
    Spec (Host.addrOf X86.Code.F.Deferred_round.offset) (DRd.Pre K) (DRd.Post K) :=
  DRd.spec (X86.Code.F.Deferred_round.placed h) (drdCalls h hlibc) hr

/-- **`aggregation::deferred::round`**: its contract (`DRd.Pre`, `DRd.Post`) at its address in the program, its
callees discharged, libc's allocator succeeding. -/
theorem deferredRound' [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {K : Nat} :
    Spec (Host.addrOf X86.Code.F.Deferred_round.offset) (DRd.Pre K) (DRd.Post K) :=
  DRd.spec' (X86.Code.F.Deferred_round.placed h) (drdCalls h hlibc)

end

end X86.Pilot
