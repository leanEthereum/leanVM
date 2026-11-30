module

public import X86.Pilot.Prove2Spec
public import X86.Code.F.Prove_2
public import X86.Code.Placed

/-!
# `StableProver::prove` in the program

`<StableProver as isa::Prover>::prove` (`Prove_2`) at its address in the program, from the interface's eleven steps
(`Prove2Cuts.Steps`: `ExecOk`, `LayoutOk`, `BuildOk`, `CommitOk`, `BalanceOk`, `XiOk`, `TableOk`, `ClaimsOk`,
`KeccakOk`, `OpenOk`, `FinOk`), which are not proved yet, for any instantiation of the objects and the phase callees'
meanings (`Prove2Model.Callees`, `Prove2Defs.Rep`). Each step is to be proved for the instantiation its callees'
contracts fix, with their program theorems: `execute_scalars` (in progress, `ExecScalarsLoop.spec`), `layout_of`
(`layoutOfOfParts`), `build`, `pcs::commit`, `prove_balance`, `constraints::prove`, `Witness::prove` and
`Formula::new` (none yet), `stack_open::open` (in progress, `StackOpenSpec.spec`), `finish_claims`
(`cpuFinishClaims`), `xi_form_base` (`xiFormBase`), `keccak_f` (`keccak256KeccakF`), `add_scalar`
(`proverAddScalar`), `grind` at zero bits (`proverGrind0`), `sample` (`sample`), `powers` (`fieldPowers`), `field::mul`
(`fieldMul`), `add_term` (`constraintsAddTerm`), `add_product` (`formAddProduct`), `grow_amortized` (`Grow_amortized_2`,
`GrowNNProgram`), `grow_one` (`growOne_12`), `__rust_alloc` (`rustAlloc`), `memcpy` (`memcpy`), the drop glue of
`Trace` (`dropFields_12`) and of `Layout` (`dropCall_layout`), libc's `malloc` and `free`, and the pool's `dispatch`
of `run_blocks` (`New_call_7`, under `EndStatement.PoolContract`; no task contract yet).
-/

namespace X86.Pilot

@[expose] public section

/-- **`StableProver::prove`**: its contract at its address in the program, given its eleven steps there. -/
theorem prove2OfSteps [XHost] [AllocModel] {C : Prove2Model.Callees} {R : Prove2Defs.Rep C} {K : Nat}
    (hs : Prove2Cuts.Steps C R K X86.Code.F.Prove_2.offset) :
    Spec (Host.addrOf X86.Code.F.Prove_2.offset) (Prove2Defs.Pre C R K) (Prove2Defs.Post C R K) :=
  Prove2Spec.spec hs

end

end X86.Pilot
