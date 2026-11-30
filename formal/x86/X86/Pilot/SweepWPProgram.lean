module

public import X86.Pilot.WitPSpec
public import X86.Pilot.WitPChalCuts
public import X86.Pilot.WitPSvUse
public import X86.Pilot.WitPWalks01
public import X86.Cfg.Tac2
public import X86.Sym
public import X86.Pilot.WitPGrind10
public import X86.Pilot.WitPGrN
public import X86.Pilot.SweepGF2Program
public import X86.Pilot.SweepRPProgram
public import X86.Code.F.Grind_ce796b59
public import X86.Pilot.SampleVecProgram
public import X86.Pilot.SVzSpec
public import X86.Code.F.Prove_a5ef7a26
public import X86.Code.Placed

/-!
# `Witness::prove` in the program

`keccak_gkr::Witness::prove` (`Prove`) at its address in the program, from the interface's five steps
(`WitPCuts.Steps`: `ChalOk`, `HeadOk`, `LayerOk`, `OutOk`, `InOk`), which are not proved yet, for any instantiation
of the inlined phases' meanings and objects (`WitPModel.Callees`, `WitPDefs.Rep`). Each step is to be proved for
the instantiation its callees' contracts fix, with their program theorems: `grind` (`ProverState::grind`),
`sample_vec` (`SVz.specZ`), `eq_table` (`eqTableSerial`), `concat`, `field::mul` (`fieldMul`), `slot_weights`,
`eq_sums`, `dot`, `add_scalar` (`proverAddScalar`), the pool's `dispatch` (under `DispatchKit.DispatchSpec`, from
`End.PoolContractK`), the
layer's callees (`Sumcheck::round`, `kernels::along`, `field_map`, `map_sums`, `Layer::state`, `Summand::pair`,
`write_pairs`, `mul_add`, `Acc8::reduce`, `transpose_bytes`, `powers`, `poly_eval`, `keccak_f`, `BitFold::new`,
`fold`), `product_sumcheck`, `memcpy`, `memset`, `__rust_alloc`, `__rust_alloc_zeroed`, libc's `malloc`, `calloc` and
`free`.

`StableProver::prove`'s `KeccakOk` (`Prove2Cuts`) reaches this through its abstract `Callees.keccak`: instantiate
it as `keccak_output_claim` and `from_committed`'s moves (none) then `WitPModel.proveM` on the witness, shape,
committed words and instance this contract reads at the call (`WitPDefs.whole`), and take the `Openings` at the
result (`Prove2Cuts.OpeningsAt`, as `Post` states it) and the transcript (`StackOpenDefs.psOf` at the prover state)
from `Post`.
-/

namespace X86.Pilot

@[expose] public section

/-- **`Witness::prove`**: its contract at its address in the program, given its five steps there. -/
theorem witnessProveOfParts [XHost] [AllocModel] {C : WitPModel.Callees} {R : WitPDefs.Rep C} {K : Nat}
    (hs : WitPCuts.Steps C R K X86.Code.F.Prove_a5ef7a26.offset) :
    Spec (Host.addrOf X86.Code.F.Prove_a5ef7a26.offset) (WitPDefs.Pre C R K) (WitPDefs.Post C R K) :=
  WitPSpec.spec hs

/-- **`Witness::prove`** at its address in the program, the challenges proved (`grind` by its program theorems at
zero bits, `proverGrind0`, and at nonzero bits, `proverGrindN'`, with `KG` bytes of stack for it): given `dispatch`'s
contract, the pool task's label below `2 ^ 32`, and the four later steps. -/
theorem witnessProveOfHead [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    {C : WitPModel.Callees} {R : WitPDefs.Rep C} {K KG D : Nat} (hKG : KG + 64 ≤ K) (hD : D + 3696 ≤ KG)
    (hd : DispatchKit.DispatchSpec D) (hz : (Labels.label FoldReduceWalks.taskL).toBitVec.toNat < 2 ^ 32)
    (hh : WitPCuts.HeadOk C R K X86.Code.F.Prove_a5ef7a26.offset) (hl : WitPCuts.LayerOk C R K X86.Code.F.Prove_a5ef7a26.offset)
    (ho : WitPCuts.OutOk C R K X86.Code.F.Prove_a5ef7a26.offset) (hi : WitPCuts.InOk C R K X86.Code.F.Prove_a5ef7a26.offset)
    (hFoldReduceX : ∀ (_ : Alloc.Libc) {D : Nat} (_ : DispatchKit.DispatchSpec D), Spec (Host.addrOf X86.Code.F.Stable_parallel_fold_reduce_e8bfc546.offset) (FoldReduce.Pre D) (GFr.FRPost D))
    (hWitnessProveOfGrind : ∀ (_ : Alloc.Libc) {C : WitPModel.Callees} {R : WitPDefs.Rep C} {K : Nat} (_ : 400 ≤ K) (_ : WitPChal.G73Ok C R K X86.Code.F.Prove_a5ef7a26.offset) (_ : WitPCuts.HeadOk C R K X86.Code.F.Prove_a5ef7a26.offset) (_ : WitPCuts.LayerOk C R K X86.Code.F.Prove_a5ef7a26.offset) (_ : WitPCuts.OutOk C R K X86.Code.F.Prove_a5ef7a26.offset) (_ : WitPCuts.InOk C R K X86.Code.F.Prove_a5ef7a26.offset), Spec (Host.addrOf X86.Code.F.Prove_a5ef7a26.offset) (WitPDefs.Pre C R K) (WitPDefs.Post C R K)) :
    Spec (Host.addrOf X86.Code.F.Prove_a5ef7a26.offset) (WitPDefs.Pre C R K) (WitPDefs.Post C R K) :=
  hWitnessProveOfGrind hlibc (by omega)
    (WitPChal.g73 hKG hD
      (Spec.at_entry (X86.Code.F.Grind_ce796b59.placed h) X86.Code.F.Grind_ce796b59.entry_at (proverGrind0 h))
      (Spec.at_entry (X86.Code.F.Grind_ce796b59.placed h) X86.Code.F.Grind_ce796b59.entry_at (proverGrindN' (hFoldReduceX := hFoldReduceX) h hlibc hd hz)))
    hh hl ho hi

end

end X86.Pilot
