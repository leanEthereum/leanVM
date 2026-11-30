module

public import X86.Pilot.Program
public import X86.Pilot.SweepGProgram
public import X86.Pilot.FromElemLvProgram
public import X86.Pilot.SweepRPProgram
public import X86.Pilot.SpecExtendProgram
public import X86.Pilot.SweepEQProgram
public import X86.Pilot.ConstraintsProveLeft
public import X86.Code.Placed

/-!
# Sweep CP in the program

`constraints::prove` (`Constraints_prove`, the table sumcheck) by `ConstraintsProveSteps.spec`: its proved callees
discharged by their program theorems (`__rust_alloc`, `eq_table`, `from_elem` (the registry kept), `unpack`,
`field::mul`, `F128::inv`, `add_round_poly`, `sample`, `poly_eval`, `add_scalars`, `spec_extend`, the pool tasks of
`expand`, `message_joined` and `fold_state`), libc's allocator succeeding; left as hypotheses: `dispatch`'s
contract (the pool), the contract of `eq_sums` (`ConstraintsProveCallees`, not yet proved), and the function's steps
not yet proved (`ConstraintsProveSteps.StepsLeft`: `TableOk`, `EvalOk`, and of `BindOk`'s fold of a joined table the
values `fold_state`'s tasks leave (`ValsOk`); `EntryOk`, `MaxOk`, `AllocOk`, `InitOk`, `SetupOk`, `RoundHeadOk`,
`CombineOk`, `AccumOk`, `ShrinkOk`, `PolyOk`, `FreeOk` and the rest of `BindOk` proved).
-/

namespace X86.Pilot

open X86.Pilot.ConstraintsProveCallees

@[expose] public section

/-- `fold_state`'s pool task on the tasks' own elements (`FoldStateTask.specR`) at its address in the program. -/
theorem foldStateTaskR [XHost] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.New_call_12.offset) FoldStateTask.PreR FoldStateTask.PostR := by
  have hm := Spec.at_entry (X86.Code.F.Mul_unreduced.placed h) X86.Code.F.Mul_unreduced.entry_at (mulUnreduced h)
  have hr := Spec.at_entry (X86.Code.F.Reduce.placed h) X86.Code.F.Reduce.entry_at (accReduce h)
  exact FoldStateTask.specR (X86.Code.F.New_call_12.placed h) hm hr

/-- `constraints::prove`'s callees' contracts in the program, given the unproved one (`eq_sums`) and `dispatch`'s. -/
theorem cpCalls [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {Kc D : Nat}
    (hd : DispatchKit.DispatchSpec D)
    (heqs : Spec (Host.addrOf X86.Code.F.Multilinear_eq_sums.offset) (ConstraintsProveCallees.EqSums.Pre Kc)
      (ConstraintsProveCallees.EqSums.Post Kc)) :
    ConstraintsProveCuts.Calls Kc D where
  ra := Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at
    (rustAllocNN h hlibc)
  eqt := Spec.at_entry (X86.Code.F.Multilinear_eq_table.placed h) X86.Code.F.Multilinear_eq_table.entry_at
    (eqTable h hlibc hd)
  fe := Spec.at_entry (X86.Code.F.From_elem_2.placed h) X86.Code.F.From_elem_2.entry_at
    (FromElemF128.specLv (X86.Code.F.From_elem_2.placed h)
      (Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at
        (rustAllocNN h hlibc))
      (Spec.at_entry (X86.Code.F.Spec_extend_with.placed h) X86.Code.F.Spec_extend_with.entry_at
        (specExtendWithLv h hlibc)))
  pm := hlibc.posixMemalignOk
  dsp := hd
  ex := Spec.at_entry (X86.Code.F.New_call_23.placed h) X86.Code.F.New_call_23.entry_at (expandTask h)
  up := Spec.at_entry (X86.Code.F.Constraints_unpack.placed h) X86.Code.F.Constraints_unpack.entry_at
    (constraintsUnpack h hlibc)
  fr := hlibc.free
  msg := Spec.at_entry (X86.Code.F.New_call_14.placed h) X86.Code.F.New_call_14.entry_at (messageTask h)
  mul := Spec.at_entry (X86.Code.F.Field_mul.placed h) X86.Code.F.Field_mul.entry_at (fieldMul h)
  inv := Spec.at_entry (X86.Code.F.Inv_2.placed h) X86.Code.F.Inv_2.entry_at (f128Inv h)
  arp := Spec.at_entry (X86.Code.F.Add_round_poly.placed h) X86.Code.F.Add_round_poly.entry_at
    (proverAddRoundPoly h hlibc)
  smp := Spec.at_entry (X86.Code.F.Sample.placed h) X86.Code.F.Sample.entry_at (sample h)
  pe := Spec.at_entry (X86.Code.F.Multilinear_poly_eval.placed h) X86.Code.F.Multilinear_poly_eval.entry_at
    (polyEvalS h)
  fs := Spec.at_entry (X86.Code.F.New_call_12.placed h) X86.Code.F.New_call_12.entry_at (foldStateTaskR h)
  eqs := Spec.at_entry (X86.Code.F.Multilinear_eq_sums.placed h) X86.Code.F.Multilinear_eq_sums.entry_at heqs
  ads := Spec.at_entry (X86.Code.F.Add_scalars.placed h) X86.Code.F.Add_scalars.entry_at
    (proverAddScalars h hlibc)
  se := Spec.at_entry (X86.Code.F.Spec_extend_2.placed h) X86.Code.F.Spec_extend_2.entry_at (specExtend2 h hlibc)

/-- `stable_lean_vm_core::constraints::prove`, the table sumcheck: its contract at its address in the program (the
transcript a run of `ConstraintsProveModel.proveM`, the claims its result), its proved callees discharged, libc's
allocator succeeding; given `dispatch`'s contract, the unproved callee's (`eq_sums`) and the interface's steps not
yet proved (`ConstraintsProveSteps.StepsLeft`). -/
theorem constraintsProve [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {K Kc D : Nat}
    (hd : DispatchKit.DispatchSpec D)
    (heqs : Spec (Host.addrOf X86.Code.F.Multilinear_eq_sums.offset) (ConstraintsProveCallees.EqSums.Pre Kc)
      (ConstraintsProveCallees.EqSums.Post Kc))
    (hs : ConstraintsProveSteps.StepsLeft X86.Code.F.Constraints_prove.offset K Kc D) :
    Spec (Host.addrOf X86.Code.F.Constraints_prove.offset) (ConstraintsProveDefs.Pre K Kc D)
      (ConstraintsProveDefs.Post K) :=
  ConstraintsProveSteps.spec (X86.Code.F.Constraints_prove.placed h) (cpCalls h hlibc hd heqs) hs.steps

end

end X86.Pilot
