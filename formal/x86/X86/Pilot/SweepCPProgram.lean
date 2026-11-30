module

public import X86.Pilot.Program
public import X86.Pilot.SweepGProgram
public import X86.Pilot.FromElemLvProgram
public import X86.Pilot.SweepRPProgram
public import X86.Pilot.SpecExtendProgram
public import X86.Pilot.SweepEQProgram
public import X86.Pilot.ConstraintsProveLeft
public import X86.Code.Placed
public import X86.Pilot.DispatchInline

/-!
# Sweep CP in the program

`constraints::prove`'s callees' contracts (`ConstraintsProveCuts.Calls`, `cpCalls`); the function's own proof
(`ConstraintsProveSteps`) was retired with the switch to the verification-stabilized binary, so nothing consumes
`Calls` yet. Proved: `__rust_alloc`, `from_elem` (the registry kept), `unpack`, `field::mul`, `add_round_poly`,
`sample`, `add_scalars`, `spec_extend`, the pool tasks of `expand`, `message_joined` and `fold_state`, by their
program theorems, libc's allocator succeeding, and `dispatch`'s single-thread contract (`DispatchSpecI`, for
`144 ≤ D`). Hypotheses: `eq_table`'s contract (`hEqTable`) and `eq_sums`' (`heqs`), each over its precondition with
the single-thread ambient state (`Amb`), and the old contracts of the changed callees `F128::inv` (`hF128Inv`) and
`poly_eval` (`hPolyEvalS`), which the new code need not meet (audit 7, H3).
-/

namespace X86.Pilot

open X86.Pilot.ConstraintsProveCallees

@[expose] public section

/-- `fold_state`'s pool task on the tasks' own elements (`FoldStateTask.specR`) at its address in the program. -/
theorem foldStateTaskR [XHost] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.New_call_f5c4ae36.offset) FoldStateTask.PreR FoldStateTask.PostR := by
  have hm := Spec.at_entry (X86.Code.F.Mul_unreduced_f67eb49f.placed h) X86.Code.F.Mul_unreduced_f67eb49f.entry_at (mulUnreduced h)
  have hr := Spec.at_entry (X86.Code.F.Reduce_52eedc55.placed h) X86.Code.F.Reduce_52eedc55.entry_at (accReduce h)
  exact FoldStateTask.specR (X86.Code.F.New_call_f5c4ae36.placed h) hm hr

/-- `constraints::prove`'s callees' contracts in the program, given the unproved ones (`eq_sums`, `eq_table`, and
the old contracts of `F128::inv` and `poly_eval`), `dispatch`'s single-thread contract discharged. -/
theorem cpCalls [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {Kc D : Nat}
    (hD : 144 ≤ D)
    (heqs : Spec (Host.addrOf X86.Code.F.Multilinear_eq_sums_30834eaa.offset)
      (fun m => ConstraintsProveCallees.EqSums.Pre Kc m ∧ Amb (AllocModel.stack + Kc) m)
      (ConstraintsProveCallees.EqSums.Post Kc))
    (hF128Inv : Spec (Host.addrOf X86.Code.F.Inv_26c87f07.offset) F128Inv.Pre F128Inv.Post) (hPolyEvalS : Spec (Host.addrOf X86.Code.F.Multilinear_poly_eval_b6010970.offset) PolyEval.Pre PolyEvalFrame.PostS)
    (hEqTable : ∀ (_ : Alloc.Libc) {D : Nat} (_ : DispatchKit.DispatchSpecI D),
      Spec (Host.addrOf X86.Code.F.Multilinear_eq_table_522dbc3e.offset)
        (fun m => EqTab.Pre D m ∧ Amb (EqTab.Z D (EqTableSerial.nOf m)) m) (EqTab.Post D)) :
    ConstraintsProveCuts.Calls Kc D where
  ra := Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at
    (rustAllocNN h hlibc)
  eqt := Spec.at_entry (X86.Code.F.Multilinear_eq_table_522dbc3e.placed h) X86.Code.F.Multilinear_eq_table_522dbc3e.entry_at
    (hEqTable hlibc (DispatchKit.dispatchSpecI_of h hlibc hD))
  fe := Spec.at_entry (X86.Code.F.From_elem_7ea7f35c.placed h) X86.Code.F.From_elem_7ea7f35c.entry_at
    (FromElemF128.specLv (X86.Code.F.From_elem_7ea7f35c.placed h)
      (Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at
        (rustAllocNN h hlibc))
      (Spec.at_entry (X86.Code.F.Spec_extend_with_c4986e68.placed h) X86.Code.F.Spec_extend_with_c4986e68.entry_at
        (specExtendWithLv h hlibc)))
  pm := hlibc.posixMemalignOk
  dsp := DispatchKit.dispatchSpecI_of h hlibc hD
  ex := Spec.at_entry (X86.Code.F.New_call_50580ca7.placed h) X86.Code.F.New_call_50580ca7.entry_at (expandTask h)
  up := Spec.at_entry (X86.Code.F.Constraints_unpack_f164af3b.placed h) X86.Code.F.Constraints_unpack_f164af3b.entry_at
    (constraintsUnpack h hlibc)
  fr := hlibc.free
  msg := Spec.at_entry (X86.Code.F.New_call_9c1f59df.placed h) X86.Code.F.New_call_9c1f59df.entry_at (messageTask h)
  mul := Spec.at_entry (X86.Code.F.Field_mul_34eb0621.placed h) X86.Code.F.Field_mul_34eb0621.entry_at (fieldMul h)
  inv := Spec.at_entry (X86.Code.F.Inv_26c87f07.placed h) X86.Code.F.Inv_26c87f07.entry_at (hF128Inv)
  arp := Spec.at_entry (X86.Code.F.Add_round_poly_7884dce4.placed h) X86.Code.F.Add_round_poly_7884dce4.entry_at
    (proverAddRoundPoly h hlibc)
  smp := Spec.at_entry (X86.Code.F.Sample_373eccbb.placed h) X86.Code.F.Sample_373eccbb.entry_at (sample h)
  pe := Spec.at_entry (X86.Code.F.Multilinear_poly_eval_b6010970.placed h) X86.Code.F.Multilinear_poly_eval_b6010970.entry_at
    (hPolyEvalS)
  fs := Spec.at_entry (X86.Code.F.New_call_f5c4ae36.placed h) X86.Code.F.New_call_f5c4ae36.entry_at (foldStateTaskR h)
  eqs := Spec.at_entry (X86.Code.F.Multilinear_eq_sums_30834eaa.placed h) X86.Code.F.Multilinear_eq_sums_30834eaa.entry_at heqs
  ads := Spec.at_entry (X86.Code.F.Add_scalars_7c6020c4.placed h) X86.Code.F.Add_scalars_7c6020c4.entry_at
    (proverAddScalars h hlibc)
  se := Spec.at_entry (X86.Code.F.Spec_extend_a429291e.placed h) X86.Code.F.Spec_extend_a429291e.entry_at (specExtend2 h hlibc)

end

end X86.Pilot
