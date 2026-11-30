module

public import X86.Pilot.Prove2Spec
public import X86.Pilot.Prove2StepsC
public import X86.Pilot.Program
public import X86.Pilot.SweepNProgram
public import X86.Pilot.AddTermProgram
public import X86.Pilot.SweepY2Program
public import X86.Pilot.SweepFCProgram
public import X86.Pilot.SweepRPProgram
public import X86.Pilot.GrowNNProgram
public import X86.Pilot.DropCall2Program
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
of `run_blocks` (`New_call_7`, under `DispatchKit.DispatchSpec`, from `End.PoolContractK`; no task contract yet).

`prove2Calls` discharges `Prove2Calls.Calls` (the proved callees) by their program theorems; `prove2OfStepsC` is the
contract from the steps left (`Prove2StepsC.StepsC`: `execute_scalars`' call step, `ExecOk`'s walk being
`Prove2Exec0.w0Step`, and the other steps over `Calls`, `XiOk` being `Prove2XiB.xiOk`).
-/

namespace X86.Pilot

@[expose] public section

/-- **`StableProver::prove`**: its contract at its address in the program, given its eleven steps there. -/
theorem prove2OfSteps [XHost] [AllocModel] {C : Prove2Model.Callees} {R : Prove2Defs.Rep C} {K : Nat}
    (hs : Prove2Cuts.Steps C R K X86.Code.F.Prove_2.offset) :
    Spec (Host.addrOf X86.Code.F.Prove_2.offset) (Prove2Defs.Pre C R K) (Prove2Defs.Post C R K) :=
  Prove2Spec.spec hs

/-- **`prove`'s proved callees** in the program, libc's allocator succeeding. -/
theorem prove2Calls [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Prove2Calls.Calls where
  xfb := Spec.at_entry (X86.Code.F.Cpu_xi_form_base.placed h) X86.Code.F.Cpu_xi_form_base.entry_at (xiFormBase h)
  g0 := Spec.at_entry (X86.Code.F.Grind.placed h) X86.Code.F.Grind.entry_at (proverGrind0 h)
  smp := Spec.at_entry (X86.Code.F.Sample.placed h) X86.Code.F.Sample.entry_at (sample h)
  pow := Spec.at_entry (X86.Code.F.Field_powers.placed h) X86.Code.F.Field_powers.entry_at (fieldPowers h hlibc)
  fc := Spec.at_entry (X86.Code.F.Cpu_finish_claims.placed h) X86.Code.F.Cpu_finish_claims.entry_at
    (cpuFinishClaims h hlibc)
  kf := Spec.at_entry (X86.Code.F.Keccak256_keccak_f.placed h) X86.Code.F.Keccak256_keccak_f.entry_at
    (keccak256KeccakF h)
  ads := Spec.at_entry (X86.Code.F.Add_scalar.placed h) X86.Code.F.Add_scalar.entry_at (proverAddScalar h hlibc)
  mc := memcpy h
  ra := Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at
    (GrowNN.rustAlloc h hlibc)
  g12 := Spec.at_entry (X86.Code.F.Grow_one_12.placed h) X86.Code.F.Grow_one_12.entry_at (GrowNN.growOne_12 h hlibc)
  ga := Spec.at_entry (X86.Code.F.Grow_amortized_2.placed h) X86.Code.F.Grow_amortized_2.entry_at
    (GrowNN.growAmortized3 h hlibc)
  dt := Spec.at_entry (X86.Code.F.Ptr_drop_glue_11.placed h) X86.Code.F.Ptr_drop_glue_11.entry_at
    (dropFields_12 h hlibc)
  dl := fun N => Spec.at_entry (X86.Code.F.Ptr_drop_glue_12.placed h) X86.Code.F.Ptr_drop_glue_12.entry_at
    (dropCall_layout h hlibc N)
  mul := Spec.at_entry (X86.Code.F.Field_mul.placed h) X86.Code.F.Field_mul.entry_at (fieldMul h)
  at_ := Spec.at_entry (X86.Code.F.Constraints_add_term.placed h) X86.Code.F.Constraints_add_term.entry_at
    (GrowNN.constraintsAddTerm h hlibc)
  ap := Spec.at_entry (X86.Code.F.Add_product.placed h) X86.Code.F.Add_product.entry_at (formAddProduct h hlibc)
  ml := hlibc.mallocOk
  fr := hlibc.free

/-- **`StableProver::prove`**: its contract at its address in the program, its proved callees discharged and `XiOk`
proved, given `execute_scalars`' call step and the other steps over them (`Prove2StepsC.StepsC`), at least 656 bytes
of the callees' stack. -/
theorem prove2OfStepsC [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    {C : Prove2Model.Callees} {R : Prove2Defs.Rep C} {K : Nat} (hK : 656 ≤ K)
    (hs : Prove2StepsC.StepsC C R K X86.Code.F.Prove_2.offset) :
    Spec (Host.addrOf X86.Code.F.Prove_2.offset) (Prove2Defs.Pre C R K) (Prove2Defs.Post C R K) :=
  Prove2StepsC.specC (X86.Code.F.Prove_2.placed h) hK (prove2Calls h hlibc) hs

end

end X86.Pilot
