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
    Spec (Host.addrOf X86.Code.F.New_call_f5c4ae36.offset) FoldStateTask.PreR FoldStateTask.PostR := by
  have hm := Spec.at_entry (X86.Code.F.Mul_unreduced_f67eb49f.placed h) X86.Code.F.Mul_unreduced_f67eb49f.entry_at (mulUnreduced h)
  have hr := Spec.at_entry (X86.Code.F.Reduce_52eedc55.placed h) X86.Code.F.Reduce_52eedc55.entry_at (accReduce h)
  exact FoldStateTask.specR (X86.Code.F.New_call_f5c4ae36.placed h) hm hr

/-- `constraints::prove`'s callees' contracts in the program, given the unproved one (`eq_sums`) and `dispatch`'s. -/
theorem cpCalls [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {Kc D : Nat}
    (hd : DispatchKit.DispatchSpec D)
    (heqs : Spec (Host.addrOf X86.Code.F.Multilinear_eq_sums_30834eaa.offset) (ConstraintsProveCallees.EqSums.Pre Kc)
      (ConstraintsProveCallees.EqSums.Post Kc))
    (hF128Inv : Spec (Host.addrOf X86.Code.F.Inv_26c87f07.offset) F128Inv.Pre F128Inv.Post) (hPolyEvalS : Spec (Host.addrOf X86.Code.F.Multilinear_poly_eval_b6010970.offset) PolyEval.Pre PolyEvalFrame.PostS)
    (hEqTable : ∀ (_ : Alloc.Libc) {D : Nat} (_ : DispatchKit.DispatchSpec D), Spec (Host.addrOf X86.Code.F.Multilinear_eq_table_522dbc3e.offset) (EqTab.Pre D) (EqTab.Post D)) :
    ConstraintsProveCuts.Calls Kc D where
  ra := Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at
    (rustAllocNN h hlibc)
  eqt := Spec.at_entry (X86.Code.F.Multilinear_eq_table_522dbc3e.placed h) X86.Code.F.Multilinear_eq_table_522dbc3e.entry_at
    (hEqTable hlibc hd)
  fe := Spec.at_entry (X86.Code.F.From_elem_7ea7f35c.placed h) X86.Code.F.From_elem_7ea7f35c.entry_at
    (FromElemF128.specLv (X86.Code.F.From_elem_7ea7f35c.placed h)
      (Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at
        (rustAllocNN h hlibc))
      (Spec.at_entry (X86.Code.F.Spec_extend_with_c4986e68.placed h) X86.Code.F.Spec_extend_with_c4986e68.entry_at
        (specExtendWithLv h hlibc)))
  pm := hlibc.posixMemalignOk
  dsp := hd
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
