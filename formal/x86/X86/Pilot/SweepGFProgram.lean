module

public import X86.Pilot.Program
public import X86.Pilot.GFrSpec
public import X86.Code.F.Grind_from_836b3d50
public import X86.Code.F.Grind_from_2ec41040
public import X86.Code.F.Absorb_b294ecf2
public import X86.Code.F.Lanes_first_nonce_b25aaf49
public import X86.Code.F.Keccak256_keccak_f_eceb2b89

/-!
# `grind_from` for nonzero bits in the program

`ProverState::grind_from`, a tail jump to `FiatShamirState::grind_from`, for `0 < bits < 64` by `GFr.spec`: `memcpy`, `absorb`,
`lanes::first_nonce` and `keccak256::keccak_f` discharged; `fold_reduce`'s contract with an exact frame
(`GFr.FRPost`, from `FoldReduce.Pre` with its single-thread ambient state `Amb`) and the pool task's label below
`2 ^ 32` are hypotheses; every external function keeps the FS base (`Alloc.Libc.fsKept`).
-/

namespace X86.Pilot

@[expose] public section

/-- `FiatShamirState::grind_from` for `0 < bits < 64`: its contract at its address in the program, given
`fold_reduce`'s contract with an exact frame and the pool task's label below `2 ^ 32`. -/
theorem grindFromN [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {K D : Nat}
    (hz : (Labels.label FoldReduceWalks.taskL).toBitVec.toNat < 2 ^ 32)
    (hfr : Spec (Labels.label GFr.frL) (FoldReduce.Pre D) (GFr.FRPost D)) :
    Spec (Host.addrOf X86.Code.F.Grind_from_2ec41040.offset) (GFr.Pre K D) (GrindN.GFPost K) :=
  Sym.Spec.of_tail_placed (s := X86.Code.F.Grind_from_2ec41040.sym) (l := X86.Code.F.Grind_from_836b3d50.sym) rfl
    (X86.Code.F.Grind_from_2ec41040.placed h) (X86.Code.F.Grind_from_836b3d50.placed h)
    X86.Code.F.Grind_from_836b3d50.entry_at <|
  GFr.spec (X86.Code.F.Grind_from_836b3d50.placed h) hlibc.fsKept hz (memcpy h)
    (Spec.at_entry (X86.Code.F.Absorb_b294ecf2.placed h) X86.Code.F.Absorb_b294ecf2.entry_at (fsAbsorb h))
    (Spec.at_entry (X86.Code.F.Lanes_first_nonce_b25aaf49.placed h) X86.Code.F.Lanes_first_nonce_b25aaf49.entry_at (firstNonce h)) hfr
    (Spec.at_entry (X86.Code.F.Keccak256_keccak_f_eceb2b89.placed h) X86.Code.F.Keccak256_keccak_f_eceb2b89.entry_at
      (keccak256KeccakF h))

end

end X86.Pilot
