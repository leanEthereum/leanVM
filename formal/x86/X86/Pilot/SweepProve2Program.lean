module

public import X86.Pilot.Prove2Spec
public import X86.Pilot.Prove2BodyKit
public import X86.Pilot.Prove2Calls
public import X86.Spec.Kit
public import X86.Sym
public import X86.Pilot.Program
public import X86.Pilot.SweepNProgram
public import X86.Pilot.AddTermProgram
public import X86.Pilot.SweepY2Program
public import X86.Pilot.SweepFCProgram
public import X86.Pilot.SweepRPProgram
public import X86.Pilot.GrowNNProgram
public import X86.Pilot.DropCall2Program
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
of `run_blocks` (`New_call_7`, under `DispatchKit.DispatchSpecI`, `dispatch`'s single-thread contract, proved; no task
contract yet).

`prove2Calls` discharges `Prove2Calls.Calls` (the proved callees) by their program theorems; `prove2OfStepsC` is the
contract from the steps left (`Prove2StepsC.StepsC`: `execute_scalars`' call step, `ExecOk`'s walk being
`Prove2Exec0.w0Step`, and the other steps over `Calls`, `XiOk` being `Prove2XiB.xiOk`).
-/

namespace X86.Pilot

@[expose] public section

/-- **`prove`'s proved callees** in the program, libc's allocator succeeding. -/
theorem prove2Calls [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Prove2Calls.Calls where
  xfb := Spec.at_entry (X86.Code.F.Cpu_xi_form_base_9c3ce6d9.placed h) X86.Code.F.Cpu_xi_form_base_9c3ce6d9.entry_at (xiFormBase h)
  g0 := Spec.at_entry (X86.Code.F.Grind_ce796b59.placed h) X86.Code.F.Grind_ce796b59.entry_at (proverGrind0 h)
  smp := Spec.at_entry (X86.Code.F.Sample_373eccbb.placed h) X86.Code.F.Sample_373eccbb.entry_at (sample h)
  pow := Spec.at_entry (X86.Code.F.Field_powers_c14b1e57.placed h) X86.Code.F.Field_powers_c14b1e57.entry_at (fieldPowers h hlibc)
  fc := Spec.at_entry (X86.Code.F.Cpu_finish_claims_232c408a.placed h) X86.Code.F.Cpu_finish_claims_232c408a.entry_at
    (cpuFinishClaims h hlibc)
  kf := Spec.at_entry (X86.Code.F.Keccak256_keccak_f_eceb2b89.placed h) X86.Code.F.Keccak256_keccak_f_eceb2b89.entry_at
    (keccak256KeccakF h)
  ads := Spec.at_entry (X86.Code.F.Add_scalar_364b598d.placed h) X86.Code.F.Add_scalar_364b598d.entry_at (proverAddScalar h hlibc)
  mc := memcpy h
  ra := Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at
    (GrowNN.rustAlloc h hlibc)
  g12 := Spec.at_entry (X86.Code.F.Grow_one_24935e26.placed h) X86.Code.F.Grow_one_24935e26.entry_at (GrowNN.growOne_12 h hlibc)
  ga := Spec.at_entry (X86.Code.F.Grow_amortized_85c4b444.placed h) X86.Code.F.Grow_amortized_85c4b444.entry_at
    (GrowNN.growAmortized3 h hlibc)
  dt := Spec.at_entry (X86.Code.F.Ptr_drop_glue_72617f71.placed h) X86.Code.F.Ptr_drop_glue_72617f71.entry_at
    (dropFields_12 h hlibc)
  dl := fun N => Spec.at_entry (X86.Code.F.Ptr_drop_glue_ef5d1057.placed h) X86.Code.F.Ptr_drop_glue_ef5d1057.entry_at
    (dropCall_layout h hlibc N)
  mul := Spec.at_entry (X86.Code.F.Field_mul_34eb0621.placed h) X86.Code.F.Field_mul_34eb0621.entry_at (fieldMul h)
  at_ := Spec.at_entry (X86.Code.F.Constraints_add_term_8066f1a7.placed h) X86.Code.F.Constraints_add_term_8066f1a7.entry_at
    (GrowNN.constraintsAddTerm h hlibc)
  ap := Spec.at_entry (X86.Code.F.Add_product_c8be44e2.placed h) X86.Code.F.Add_product_c8be44e2.entry_at (formAddProduct h hlibc)
  ml := hlibc.mallocOk
  fr := hlibc.free

end

end X86.Pilot
