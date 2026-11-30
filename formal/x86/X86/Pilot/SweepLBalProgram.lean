module

public import X86.Pilot.Program
public import X86.Pilot.GrowNNProgram
public import X86.Pilot.SweepVProgram
public import X86.Pilot.SampleVecProgram
public import X86.Pilot.SweepGProgram
public import X86.Pilot.SweepNProgram
public import X86.Pilot.SweepRPProgram
public import X86.Pilot.SweepRP2Program
public import X86.Pilot.SweepPS2Program
public import X86.Pilot.SpecExtendProgram
public import X86.Pilot.SweepDProgram
public import X86.Pilot.SweepRProgram
public import X86.Pilot.DropLoop2Program
public import X86.Pilot.LeafBalanceCuts
public import X86.Pilot.LeafBalanceLayerOk
public import X86.Pilot.SweepFmProgram
public import X86.Pilot.LeafBalanceRootPop2
public import X86.Pilot.LeafBalanceRootProd
public import X86.Code.Placed

/-!
# Sweep LBal in the program

`leaf::prove_balance` (`Leaf_prove_balance`) by `LeafBalanceCuts.spec`: its proved callees discharged by their program
theorems, libc's allocator succeeding; left as hypotheses: `dispatch`'s contract (the pool), `grind_from`'s (as
`proverGrindN` takes it), `eq_table`'s as `EqTab` states it (being proved), the contracts of `eq_sums` and
`product_sumcheck` (`LeafBalanceCallees`), and the function's steps (`LeafBalanceCuts.Steps`, the interface's seven
parts).
-/

namespace X86.Pilot

open X86.Pilot.LeafBalanceCallees

@[expose] public section

/-- `prove_balance`'s callees' contracts in the program, given the unproved ones, `grind_from`'s and `dispatch`'s. -/
theorem lbalCalls [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    {C : LeafBalanceModel.Callees} {Kc Kg D : Nat} (hd : DispatchKit.DispatchSpec D)
    (hgf : Spec (Labels.label GrindN.gfL) (GrindN.GFPre Kg) (GrindN.GFPost Kg))
    (het : Spec (Host.addrOf X86.Code.F.Multilinear_eq_table.offset) (EqTab.Pre D) (EqTab.Post D))
    (hes : Spec (Host.addrOf X86.Code.F.Multilinear_eq_sums.offset) (EqSums.Pre Kc) (EqSums.Post Kc))
    (hpsc : Spec (Host.addrOf X86.Code.F.Sumcheck_product_sumcheck.offset) (ProductSumcheck.Pre C Kc)
      (ProductSumcheck.Post C Kc)) :
    LeafBalanceCuts.Calls C Kc Kg D where
  tm := Spec.at_entry (X86.Code.F.Try_map.placed h) X86.Code.F.Try_map.entry_at (blocksMapLayout h hlibc)
  g0 := Spec.at_entry (X86.Code.F.Grind.placed h) X86.Code.F.Grind.entry_at (proverGrind0 h)
  gN := Spec.at_entry (X86.Code.F.Grind.placed h) X86.Code.F.Grind.entry_at (proverGrindN h hlibc hgf)
  sv := Spec.at_entry (X86.Code.F.Sample_vec.placed h) X86.Code.F.Sample_vec.entry_at (sampleVec h hlibc)
  sm := Spec.at_entry (X86.Code.F.Sample.placed h) X86.Code.F.Sample.entry_at (sample h)
  fe := Spec.at_entry (X86.Code.F.From_elem_2.placed h) X86.Code.F.From_elem_2.entry_at (fromElemF128 h hlibc)
  cl := Spec.at_entry (X86.Code.F.Clone.placed h) X86.Code.F.Clone.entry_at (vecClone h hlibc)
  ra := Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at
    (rustAllocNN h hlibc)
  g12 := Spec.at_entry (X86.Code.F.Grow_one_12.placed h) X86.Code.F.Grow_one_12.entry_at (GrowNN.growOne_12 h hlibc)
  g13 := Spec.at_entry (X86.Code.F.Grow_one_13.placed h) X86.Code.F.Grow_one_13.entry_at (GrowNN.growOne_13 h hlibc)
  g14 := Spec.at_entry (X86.Code.F.Grow_one_14.placed h) X86.Code.F.Grow_one_14.entry_at (GrowNN.growOne_14 h hlibc)
  fn b := Spec.at_entry (X86.Code.F.New.placed h) X86.Code.F.New.entry_at (formulaNew' h hlibc Kc b)
  dsp := hd
  tLeaves := Spec.at_entry (X86.Code.F.New_call_18.placed h) X86.Code.F.New_call_18.entry_at (buildLeavesTask h)
  tProducts := Spec.at_entry (X86.Code.F.New_call_17.placed h) X86.Code.F.New_call_17.entry_at (productsTask h)
  tFilled := Spec.at_entry (X86.Code.F.New_call_22.placed h) X86.Code.F.New_call_22.entry_at (filled16Task h)
  tPass := Spec.at_entry (X86.Code.F.New_call_13.placed h) X86.Code.F.New_call_13.entry_at (layerPassTask h)
  mc := memcpy h
  sew := Spec.at_entry (X86.Code.F.Spec_extend_with.placed h) X86.Code.F.Spec_extend_with.entry_at
    (specExtendWith h hlibc)
  co := Spec.at_entry (X86.Code.F.Gkr_coarsen.placed h) X86.Code.F.Gkr_coarsen.entry_at (gkrCoarsen h hlibc)
  d10 := Spec.at_entry (X86.Code.F.Ptr_drop_glue_10.placed h) X86.Code.F.Ptr_drop_glue_10.entry_at
    (dropVec2_11 h hlibc)
  d14 := Spec.at_entry (X86.Code.F.Ptr_drop_glue_14.placed h) X86.Code.F.Ptr_drop_glue_14.entry_at
    (dropNiche_splitEq h hlibc)
  mul := Spec.at_entry (X86.Code.F.Field_mul.placed h) X86.Code.F.Field_mul.entry_at (fieldMul h)
  as1 := Spec.at_entry (X86.Code.F.Add_scalar.placed h) X86.Code.F.Add_scalar.entry_at (proverAddScalar h hlibc)
  asN := Spec.at_entry (X86.Code.F.Add_scalars.placed h) X86.Code.F.Add_scalars.entry_at (proverAddScalars h hlibc)
  et := Spec.at_entry (X86.Code.F.Multilinear_eq_table.placed h) X86.Code.F.Multilinear_eq_table.entry_at het
  es := Spec.at_entry (X86.Code.F.Multilinear_eq_sums.placed h) X86.Code.F.Multilinear_eq_sums.entry_at hes
  dot := Spec.at_entry (X86.Code.F.Field_dot.placed h) X86.Code.F.Field_dot.entry_at (fieldDot h)
  se2 := Spec.at_entry (X86.Code.F.Spec_extend_2.placed h) X86.Code.F.Spec_extend_2.entry_at (specExtend2 h hlibc)
  psc := Spec.at_entry (X86.Code.F.Sumcheck_product_sumcheck.placed h)
    X86.Code.F.Sumcheck_product_sumcheck.entry_at hpsc
  mal := hlibc.mallocOk
  fr := hlibc.free

/-- `stable_lean_vm_core::leaf::prove_balance`: its contract at its address in the program, for any input `I` and
`product_sumcheck`'s moves `C`, its proved callees discharged, libc's allocator succeeding; given `dispatch`'s
contract, `grind_from`'s, `eq_table`'s (`EqTab`), the two unproved callees' (`eq_sums`,
`product_sumcheck`) and the interface's steps (`LeafBalanceCuts.Steps`). -/
theorem leafProveBalance [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    {C : LeafBalanceModel.Callees} {I : LeafBalanceModel.In} {K Kc Kg D : Nat} (hd : DispatchKit.DispatchSpec D)
    (hgf : Spec (Labels.label GrindN.gfL) (GrindN.GFPre Kg) (GrindN.GFPost Kg))
    (het : Spec (Host.addrOf X86.Code.F.Multilinear_eq_table.offset) (EqTab.Pre D) (EqTab.Post D))
    (hes : Spec (Host.addrOf X86.Code.F.Multilinear_eq_sums.offset) (EqSums.Pre Kc) (EqSums.Post Kc))
    (hpsc : Spec (Host.addrOf X86.Code.F.Sumcheck_product_sumcheck.offset) (ProductSumcheck.Pre C Kc)
      (ProductSumcheck.Post C Kc))
    (hs : LeafBalanceCuts.Steps C I X86.Code.F.Leaf_prove_balance.offset K Kc Kg D) :
    Spec (Host.addrOf X86.Code.F.Leaf_prove_balance.offset) (LeafBalanceDefs.Pre C I K) (LeafBalanceDefs.Post C I K) :=
  LeafBalanceCuts.spec (X86.Code.F.Leaf_prove_balance.placed h) (lbalCalls h hlibc hd hgf het hes hpsc) hs

/-- `leaf::prove_balance` with a layer's start proved (`LeafBalanceLayer.layerOkOf`, for `656 ≤ K`): as
`leafProveBalance`, the steps left the other six. -/
theorem leafProveBalanceL [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    {C : LeafBalanceModel.Callees} {I : LeafBalanceModel.In} {K Kc Kg D : Nat} (hK : 656 ≤ K)
    (hd : DispatchKit.DispatchSpec D)
    (hgf : Spec (Labels.label GrindN.gfL) (GrindN.GFPre Kg) (GrindN.GFPost Kg))
    (het : Spec (Host.addrOf X86.Code.F.Multilinear_eq_table.offset) (EqTab.Pre D) (EqTab.Post D))
    (hes : Spec (Host.addrOf X86.Code.F.Multilinear_eq_sums.offset) (EqSums.Pre Kc) (EqSums.Post Kc))
    (hpsc : Spec (Host.addrOf X86.Code.F.Sumcheck_product_sumcheck.offset) (ProductSumcheck.Pre C Kc)
      (ProductSumcheck.Post C Kc))
    (hen : LeafBalanceCuts.EntryOk C I X86.Code.F.Leaf_prove_balance.offset K Kc Kg D)
    (htr : LeafBalanceCuts.TreeOk C I X86.Code.F.Leaf_prove_balance.offset K Kc Kg D)
    (hlv : LeafBalanceCuts.LevelOk C I X86.Code.F.Leaf_prove_balance.offset K Kc Kg D)
    (hro : LeafBalanceCuts.RootOk C I X86.Code.F.Leaf_prove_balance.offset K Kc Kg D)
    (hrd : LeafBalanceCuts.RoundOk C I X86.Code.F.Leaf_prove_balance.offset K Kc Kg D)
    (hbd : LeafBalanceCuts.BoundaryOk C I X86.Code.F.Leaf_prove_balance.offset K Kc Kg D) :
    Spec (Host.addrOf X86.Code.F.Leaf_prove_balance.offset) (LeafBalanceDefs.Pre C I K) (LeafBalanceDefs.Post C I K) :=
  leafProveBalance h hlibc hd hgf het hes hpsc ⟨hen, htr, hlv, hro, LeafBalanceLayer.layerOkOf hK, hrd, hbd⟩


/-- `leaf::prove_balance` with a tree's root's pop, product and push proved (`LeafBalanceRoot.stepPop`, `stepProd`,
`stepPush`): as `leafProveBalanceL`, `RootOk` given the root's store (`LeafBalanceRoot.StepStore`). -/
theorem leafProveBalanceR [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    {C : LeafBalanceModel.Callees} {I : LeafBalanceModel.In} {K Kc Kg D : Nat} (hK : 656 ≤ K)
    (hd : DispatchKit.DispatchSpec D)
    (hgf : Spec (Labels.label GrindN.gfL) (GrindN.GFPre Kg) (GrindN.GFPost Kg))
    (het : Spec (Host.addrOf X86.Code.F.Multilinear_eq_table.offset) (EqTab.Pre D) (EqTab.Post D))
    (hes : Spec (Host.addrOf X86.Code.F.Multilinear_eq_sums.offset) (EqSums.Pre Kc) (EqSums.Post Kc))
    (hpsc : Spec (Host.addrOf X86.Code.F.Sumcheck_product_sumcheck.offset) (ProductSumcheck.Pre C Kc)
      (ProductSumcheck.Post C Kc))
    (hen : LeafBalanceCuts.EntryOk C I X86.Code.F.Leaf_prove_balance.offset K Kc Kg D)
    (htr : LeafBalanceCuts.TreeOk C I X86.Code.F.Leaf_prove_balance.offset K Kc Kg D)
    (hlv : LeafBalanceCuts.LevelOk C I X86.Code.F.Leaf_prove_balance.offset K Kc Kg D)
    (hst : LeafBalanceRoot.StepStore C I X86.Code.F.Leaf_prove_balance.offset K Kc Kg D)
    (hrd : LeafBalanceCuts.RoundOk C I X86.Code.F.Leaf_prove_balance.offset K Kc Kg D)
    (hbd : LeafBalanceCuts.BoundaryOk C I X86.Code.F.Leaf_prove_balance.offset K Kc Kg D) :
    Spec (Host.addrOf X86.Code.F.Leaf_prove_balance.offset) (LeafBalanceDefs.Pre C I K) (LeafBalanceDefs.Post C I K) :=
  leafProveBalanceL h hlibc hK hd hgf het hes hpsc hen htr hlv
    (LeafBalanceRoot.rootOk (LeafBalanceRoot.stepPop (by omega)) (LeafBalanceRoot.stepProd (by omega))
      (LeafBalanceRoot.stepPush (by omega)) hst) hrd hbd

end

end X86.Pilot
