module

public import X86.Pilot.Program
public import X86.Pilot.GFrSpec
public import X86.Code.F.Absorb
public import X86.Code.F.Lanes_first_nonce
public import X86.Code.F.Keccak256_keccak_f

/-!
# `grind_from` for nonzero bits in the program

`FiatShamirState::grind_from` (`Grind_from`) for `0 < bits < 64` by `GFr.spec`: `memcpy`, `absorb`,
`lanes::first_nonce` and `keccak256::keccak_f` discharged; `fold_reduce`'s contract with an exact frame
(`GFr.FRPost`) and the pool task's label below `2 ^ 32` are hypotheses.
-/

namespace X86.Pilot

@[expose] public section

/-- `FiatShamirState::grind_from` for `0 < bits < 64`: its contract at its address in the program, given
`fold_reduce`'s contract with an exact frame and the pool task's label below `2 ^ 32`. -/
theorem grindFromN [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) {K D : Nat}
    (hz : (Labels.label FoldReduceWalks.taskL).toBitVec.toNat < 2 ^ 32)
    (hfr : Spec (Labels.label GFr.frL) (FoldReduce.Pre D) (GFr.FRPost D)) :
    Spec (Host.addrOf X86.Code.F.Grind_from.offset) (GFr.Pre K D) (GrindN.GFPost K) :=
  GFr.spec (X86.Code.F.Grind_from.placed h) hz (memcpy h)
    (Spec.at_entry (X86.Code.F.Absorb.placed h) X86.Code.F.Absorb.entry_at (fsAbsorb h))
    (Spec.at_entry (X86.Code.F.Lanes_first_nonce.placed h) X86.Code.F.Lanes_first_nonce.entry_at (firstNonce h)) hfr
    (Spec.at_entry (X86.Code.F.Keccak256_keccak_f.placed h) X86.Code.F.Keccak256_keccak_f.entry_at
      (keccak256KeccakF h))

end

end X86.Pilot
