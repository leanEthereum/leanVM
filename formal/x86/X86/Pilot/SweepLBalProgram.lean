module

public import X86.Pilot.Program
public import X86.Pilot.GrowNNProgram
public import X86.Pilot.SweepVProgram
public import X86.Pilot.SampleVecProgram
public import X86.Pilot.SweepGProgram
public import X86.Pilot.SweepNProgram
public import X86.Pilot.SweepRPProgram
public import X86.Pilot.SweepNProgram
public import X86.Pilot.GrindNStore
public import X86.Pilot.SweepGF2Program
public import X86.Pilot.SweepPSumProgram
public import X86.Pilot.SweepEQProgram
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
public import X86.Pilot.LeafBalanceTail2
public import X86.Pilot.LeafBalanceR872
public import X86.Pilot.LeafBalanceSpLoop
public import X86.Pilot.LeafBalancePass952
public import X86.Pilot.LeafBalancePass979S
public import X86.Pilot.LeafBalanceDisp1095
public import X86.Pilot.LeafBalanceDispSep2
public import X86.Pilot.LeafBalancePassOut
public import X86.Pilot.LeafBalancePassPre
public import X86.Pilot.LeafBalanceAfter1096
public import X86.Pilot.LeafBalanceRed
public import X86.Pilot.EqSumsAdPost
public import X86.Code.Placed

/-!
# Sweep LBal in the program

`leaf::prove_balance` (`Leaf_prove_balance`) by `LeafBalanceCuts.spec`: its proved callees discharged by their program
theorems, libc's allocator succeeding; left as hypotheses: `dispatch`'s contract (the pool), the label bound
`proverGrindN'` takes, `eq_sums`' allocating `dispatch` and the binary's layout (`EqSumsAd.Consts`, `eq_sums` at
`D + 944` bytes of stack), and the function's steps (`LeafBalanceCuts.Steps`, the interface's seven parts).
-/

namespace X86.Pilot

open X86.Pilot.LeafBalanceCallees

@[expose] public section

/-- `prove_balance`'s callees' contracts in the program, given the unproved ones and `dispatch`'s. -/
theorem lbalCalls [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    {C : LeafBalanceModel.Callees} {Kg D : Nat} (hd : DispatchKit.DispatchSpec D)
    (hz : (Labels.label FoldReduceWalks.taskL).toBitVec.toNat < 2 ^ 32) (hKg : D + 3696 ≤ Kg)
    (hda : DispatchAlloc.ADispatchSpec D) (hc : EqSumsAd.Consts)
 :
    LeafBalanceCuts.Calls C (D + 944) Kg D where
  tm := Spec.at_entry (X86.Code.F.Try_map.placed h) X86.Code.F.Try_map.entry_at (blocksMapLayout h hlibc)
  g0 := Spec.at_entry (X86.Code.F.Grind.placed h) X86.Code.F.Grind.entry_at (proverGrind0 h)
  gN := Spec.at_entry (X86.Code.F.Grind.placed h) X86.Code.F.Grind.entry_at (proverGrindN' h hlibc hd hz)
  kG := hKg
  sv := Spec.at_entry (X86.Code.F.Sample_vec.placed h) X86.Code.F.Sample_vec.entry_at (sampleVec h hlibc)
  sm := Spec.at_entry (X86.Code.F.Sample.placed h) X86.Code.F.Sample.entry_at (sample h)
  fe := Spec.at_entry (X86.Code.F.From_elem_2.placed h) X86.Code.F.From_elem_2.entry_at (fromElemF128 h hlibc)
  cl := Spec.at_entry (X86.Code.F.Clone.placed h) X86.Code.F.Clone.entry_at (vecClone h hlibc)
  ra := Spec.at_entry (X86.Code.F.Rustc_rust_alloc.placed h) X86.Code.F.Rustc_rust_alloc.entry_at
    (rustAllocNN h hlibc)
  g12 := Spec.at_entry (X86.Code.F.Grow_one_12.placed h) X86.Code.F.Grow_one_12.entry_at (GrowNN.growOne_12 h hlibc)
  g13 := Spec.at_entry (X86.Code.F.Grow_one_13.placed h) X86.Code.F.Grow_one_13.entry_at (GrowNN.growOne_13 h hlibc)
  g14 := Spec.at_entry (X86.Code.F.Grow_one_14.placed h) X86.Code.F.Grow_one_14.entry_at (GrowNN.growOne_14 h hlibc)
  fn b := Spec.at_entry (X86.Code.F.New.placed h) X86.Code.F.New.entry_at (formulaNew' h hlibc (D + 944) b)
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
  et := Spec.at_entry (X86.Code.F.Multilinear_eq_table.placed h) X86.Code.F.Multilinear_eq_table.entry_at
    (eqTable h hlibc hd)
  es := Spec.at_entry (X86.Code.F.Multilinear_eq_sums.placed h) X86.Code.F.Multilinear_eq_sums.entry_at
    (EqSumsAd.eqSumsW h hlibc hd hda hc)
  dot := Spec.at_entry (X86.Code.F.Field_dot.placed h) X86.Code.F.Field_dot.entry_at (fieldDot h)
  se2 := Spec.at_entry (X86.Code.F.Spec_extend_2.placed h) X86.Code.F.Spec_extend_2.entry_at (specExtend2 h hlibc)
  psc := Spec.at_entry (X86.Code.F.Sumcheck_product_sumcheck.placed h)
    X86.Code.F.Sumcheck_product_sumcheck.entry_at
    (proverProductSumcheck h hlibc)
  mal := hlibc.mallocOk
  fr := hlibc.free

/-- `stable_lean_vm_core::leaf::prove_balance`: its contract at its address in the program, for any input `I` and
`product_sumcheck`'s moves `C`, its proved callees discharged, libc's allocator succeeding; given `dispatch`'s
contract, the label bound `proverGrindN'` takes, `eq_sums`' allocating `dispatch` and layout facts and the interface's
steps (`LeafBalanceCuts.Steps`). -/
theorem leafProveBalance [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    {C : LeafBalanceModel.Callees} {I : LeafBalanceModel.In} {K Kg D : Nat} (hd : DispatchKit.DispatchSpec D)
    (hz : (Labels.label FoldReduceWalks.taskL).toBitVec.toNat < 2 ^ 32) (hKg : D + 3696 ≤ Kg)
    (hda : DispatchAlloc.ADispatchSpec D) (hc : EqSumsAd.Consts)
    (hs : LeafBalanceCuts.Steps C I X86.Code.F.Leaf_prove_balance.offset K (D + 944) Kg D) :
    Spec (Host.addrOf X86.Code.F.Leaf_prove_balance.offset) (LeafBalanceDefs.Pre C I K) (LeafBalanceDefs.Post C I K) :=
  LeafBalanceCuts.spec (X86.Code.F.Leaf_prove_balance.placed h) (lbalCalls h hlibc hd hz hKg hda hc) hs

/-- `leaf::prove_balance` with a layer's start proved (`LeafBalanceLayer.layerOkOf`, for `656 ≤ K`): as
`leafProveBalance`, the steps left the other six. -/
theorem leafProveBalanceL [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    {C : LeafBalanceModel.Callees} {I : LeafBalanceModel.In} {K Kg D : Nat} (hK : 656 ≤ K)
    (hd : DispatchKit.DispatchSpec D)
    (hz : (Labels.label FoldReduceWalks.taskL).toBitVec.toNat < 2 ^ 32) (hKg : D + 3696 ≤ Kg)
    (hda : DispatchAlloc.ADispatchSpec D) (hc : EqSumsAd.Consts)
    (hen : LeafBalanceCuts.EntryOk C I X86.Code.F.Leaf_prove_balance.offset K (D + 944) Kg D)
    (htr : LeafBalanceCuts.TreeOk C I X86.Code.F.Leaf_prove_balance.offset K (D + 944) Kg D)
    (hlv : LeafBalanceCuts.LevelOk C I X86.Code.F.Leaf_prove_balance.offset K (D + 944) Kg D)
    (hro : LeafBalanceCuts.RootOk C I X86.Code.F.Leaf_prove_balance.offset K (D + 944) Kg D)
    (hrd : LeafBalanceCuts.RoundOk C I X86.Code.F.Leaf_prove_balance.offset K (D + 944) Kg D)
    (hbd : LeafBalanceCuts.BoundaryOk C I X86.Code.F.Leaf_prove_balance.offset K (D + 944) Kg D) :
    Spec (Host.addrOf X86.Code.F.Leaf_prove_balance.offset) (LeafBalanceDefs.Pre C I K) (LeafBalanceDefs.Post C I K) :=
  leafProveBalance h hlibc hd hz hKg hda hc ⟨hen, htr, hlv, hro, LeafBalanceLayer.layerOkOf hK, hrd, hbd⟩


/-- `leaf::prove_balance` with a tree's root proved (`LeafBalanceRoot.stepPop`, `stepProd`, `stepPush`,
`LeafBalanceTail.stepStore`: the roots' check and sends, then the first layer or the levels' drop): as
`leafProveBalanceL`, `RootOk` discharged. -/
theorem leafProveBalanceR [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    {C : LeafBalanceModel.Callees} {I : LeafBalanceModel.In} {K Kg D : Nat} (hK : 656 ≤ K)
    (hd : DispatchKit.DispatchSpec D)
    (hz : (Labels.label FoldReduceWalks.taskL).toBitVec.toNat < 2 ^ 32) (hKg : D + 3696 ≤ Kg)
    (hda : DispatchAlloc.ADispatchSpec D) (hc : EqSumsAd.Consts)
    (hen : LeafBalanceCuts.EntryOk C I X86.Code.F.Leaf_prove_balance.offset K (D + 944) Kg D)
    (htr : LeafBalanceCuts.TreeOk C I X86.Code.F.Leaf_prove_balance.offset K (D + 944) Kg D)
    (hlv : LeafBalanceCuts.LevelOk C I X86.Code.F.Leaf_prove_balance.offset K (D + 944) Kg D)
    (hrd : LeafBalanceCuts.RoundOk C I X86.Code.F.Leaf_prove_balance.offset K (D + 944) Kg D)
    (hbd : LeafBalanceCuts.BoundaryOk C I X86.Code.F.Leaf_prove_balance.offset K (D + 944) Kg D) :
    Spec (Host.addrOf X86.Code.F.Leaf_prove_balance.offset) (LeafBalanceDefs.Pre C I K) (LeafBalanceDefs.Post C I K) :=
  leafProveBalanceL h hlibc hK hd hz hKg hda hc hen htr hlv
    (LeafBalanceRoot.rootOk (LeafBalanceRoot.stepPop (by omega)) (LeafBalanceRoot.stepProd (by omega))
      (LeafBalanceRoot.stepPush (by omega)) (LeafBalanceTail.stepStore (by omega))) hrd hbd

/-- `leaf::prove_balance` with a round's `SplitEq::new` and its spare buffers' loop proved (`LeafBalanceRound.r872`,
`LeafBalanceRound.spareLoop`, for `D + 640 ≤ K`): as `leafProveBalanceR`, `RoundOk` from the rest of a round after
the loop (`LeafBalanceRound.R952`). -/
theorem leafProveBalanceRd [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    {C : LeafBalanceModel.Callees} {I : LeafBalanceModel.In} {K Kg D : Nat} (hK : 656 ≤ K) (hKe : D + 640 ≤ K)
    (hd : DispatchKit.DispatchSpec D)
    (hz : (Labels.label FoldReduceWalks.taskL).toBitVec.toNat < 2 ^ 32) (hKg : D + 3696 ≤ Kg)
    (hda : DispatchAlloc.ADispatchSpec D) (hc : EqSumsAd.Consts)
    (hen : LeafBalanceCuts.EntryOk C I X86.Code.F.Leaf_prove_balance.offset K (D + 944) Kg D)
    (htr : LeafBalanceCuts.TreeOk C I X86.Code.F.Leaf_prove_balance.offset K (D + 944) Kg D)
    (hlv : LeafBalanceCuts.LevelOk C I X86.Code.F.Leaf_prove_balance.offset K (D + 944) Kg D)
    (hr952 : LeafBalanceRound.R952 C I X86.Code.F.Leaf_prove_balance.offset K (D + 944) Kg D)
    (hbd : LeafBalanceCuts.BoundaryOk C I X86.Code.F.Leaf_prove_balance.offset K (D + 944) Kg D) :
    Spec (Host.addrOf X86.Code.F.Leaf_prove_balance.offset) (LeafBalanceDefs.Pre C I K) (LeafBalanceDefs.Post C I K) :=
  leafProveBalanceR h hlibc hK hd hz hKg hda hc hen htr hlv
    (LeafBalanceRound.roundOk (LeafBalanceRound.r872 hKe) (LeafBalanceRound.rrest hKe hr952)) hbd

/-- `leaf::prove_balance` with a pass's chunk and `r`'s splat proved (`LeafBalanceRound.step952`): as
`leafProveBalanceRd`, `R952` from the setup's rest to the pass's `dispatch` (`LeafBalanceRound.S979`) and the round's
rest from there (`LeafBalanceRound.R1095`). -/
theorem leafProveBalanceS [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    {C : LeafBalanceModel.Callees} {I : LeafBalanceModel.In} {K Kg D : Nat} (hK : 656 ≤ K) (hKe : D + 640 ≤ K)
    (hd : DispatchKit.DispatchSpec D)
    (hz : (Labels.label FoldReduceWalks.taskL).toBitVec.toNat < 2 ^ 32) (hKg : D + 3696 ≤ Kg)
    (hda : DispatchAlloc.ADispatchSpec D) (hc : EqSumsAd.Consts)
    (hen : LeafBalanceCuts.EntryOk C I X86.Code.F.Leaf_prove_balance.offset K (D + 944) Kg D)
    (htr : LeafBalanceCuts.TreeOk C I X86.Code.F.Leaf_prove_balance.offset K (D + 944) Kg D)
    (hlv : LeafBalanceCuts.LevelOk C I X86.Code.F.Leaf_prove_balance.offset K (D + 944) Kg D)
    (hs979 : LeafBalanceRound.S979 C I X86.Code.F.Leaf_prove_balance.offset K (D + 944) Kg D)
    (hr1095 : LeafBalanceRound.R1095 C I X86.Code.F.Leaf_prove_balance.offset K (D + 944) Kg D)
    (hbd : LeafBalanceCuts.BoundaryOk C I X86.Code.F.Leaf_prove_balance.offset K (D + 944) Kg D) :
    Spec (Host.addrOf X86.Code.F.Leaf_prove_balance.offset) (LeafBalanceDefs.Pre C I K) (LeafBalanceDefs.Post C I K) :=
  leafProveBalanceRd h hlibc hK hKe hd hz hKg hda hc hen htr hlv (LeafBalanceRound.r952 (by omega) hs979 hr1095) hbd

/-- `leafProveBalanceS` with the pass's setup (979 to 1095) discharged. -/
theorem leafProveBalanceP [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    {C : LeafBalanceModel.Callees} {I : LeafBalanceModel.In} {K Kg D : Nat} (hK : 656 ≤ K) (hKe : D + 640 ≤ K)
    (hd : DispatchKit.DispatchSpec D)
    (hz : (Labels.label FoldReduceWalks.taskL).toBitVec.toNat < 2 ^ 32) (hKg : D + 3696 ≤ Kg)
    (hda : DispatchAlloc.ADispatchSpec D) (hc : EqSumsAd.Consts)
    (hen : LeafBalanceCuts.EntryOk C I X86.Code.F.Leaf_prove_balance.offset K (D + 944) Kg D)
    (htr : LeafBalanceCuts.TreeOk C I X86.Code.F.Leaf_prove_balance.offset K (D + 944) Kg D)
    (hlv : LeafBalanceCuts.LevelOk C I X86.Code.F.Leaf_prove_balance.offset K (D + 944) Kg D)
    (hr1095 : LeafBalanceRound.R1095 C I X86.Code.F.Leaf_prove_balance.offset K (D + 944) Kg D)
    (hbd : LeafBalanceCuts.BoundaryOk C I X86.Code.F.Leaf_prove_balance.offset K (D + 944) Kg D) :
    Spec (Host.addrOf X86.Code.F.Leaf_prove_balance.offset) (LeafBalanceDefs.Pre C I K) (LeafBalanceDefs.Post C I K) :=
  leafProveBalanceS h hlibc hK hKe hd hz hKg hda hc hen htr hlv (LeafBalanceRound.s979 (by omega)) hr1095 hbd

/-- `leafProveBalanceP` with the round's rest after the pass's setup split at the pass's `dispatch` and after it
(`R1096`); the call proved but for the window's and outputs' separation (`PassSep`) and the tasks' contracts
(`PassTasks`), with `D + 8200 ≤ K` for the tasks' stack. -/
theorem leafProveBalanceQ [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    {C : LeafBalanceModel.Callees} {I : LeafBalanceModel.In} {K Kg D : Nat} (hK : 656 ≤ K) (hKe : D + 640 ≤ K)
    (hd : DispatchKit.DispatchSpec D)
    (hz : (Labels.label FoldReduceWalks.taskL).toBitVec.toNat < 2 ^ 32) (hKg : D + 3696 ≤ Kg)
    (hda : DispatchAlloc.ADispatchSpec D) (hc : EqSumsAd.Consts)
    (hen : LeafBalanceCuts.EntryOk C I X86.Code.F.Leaf_prove_balance.offset K (D + 944) Kg D)
    (htr : LeafBalanceCuts.TreeOk C I X86.Code.F.Leaf_prove_balance.offset K (D + 944) Kg D)
    (hlv : LeafBalanceCuts.LevelOk C I X86.Code.F.Leaf_prove_balance.offset K (D + 944) Kg D)
    (hKp : D + 8200 ≤ K) (hsep : LeafBalanceRound.PassSep C I X86.Code.F.Leaf_prove_balance.offset K D)
    (htk : LeafBalanceRound.PassTasks C I X86.Code.F.Leaf_prove_balance.offset K (D + 944) Kg D)
    (hr1096 : LeafBalanceRound.R1096 C I X86.Code.F.Leaf_prove_balance.offset K (D + 944) Kg D)
    (hbd : LeafBalanceCuts.BoundaryOk C I X86.Code.F.Leaf_prove_balance.offset K (D + 944) Kg D) :
    Spec (Host.addrOf X86.Code.F.Leaf_prove_balance.offset) (LeafBalanceDefs.Pre C I K) (LeafBalanceDefs.Post C I K) :=
  leafProveBalanceP h hlibc hK hKe hd hz hKg hda hc hen htr hlv (LeafBalanceRound.r1095 _ _ _ _ _ _ _
    (LeafBalanceRound.d1095 hKp hsep htk) hr1096) hbd

/-- `leafProveBalanceQ` with the pass's window and outputs apart (`passSep`). -/
theorem leafProveBalanceT [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    {C : LeafBalanceModel.Callees} {I : LeafBalanceModel.In} {K Kg D : Nat} (hK : 656 ≤ K) (hKe : D + 640 ≤ K)
    (hd : DispatchKit.DispatchSpec D)
    (hz : (Labels.label FoldReduceWalks.taskL).toBitVec.toNat < 2 ^ 32) (hKg : D + 3696 ≤ Kg)
    (hda : DispatchAlloc.ADispatchSpec D) (hc : EqSumsAd.Consts)
    (hen : LeafBalanceCuts.EntryOk C I X86.Code.F.Leaf_prove_balance.offset K (D + 944) Kg D)
    (htr : LeafBalanceCuts.TreeOk C I X86.Code.F.Leaf_prove_balance.offset K (D + 944) Kg D)
    (hlv : LeafBalanceCuts.LevelOk C I X86.Code.F.Leaf_prove_balance.offset K (D + 944) Kg D)
    (hKp : D + 8200 ≤ K) (htk : LeafBalanceRound.PassTasks C I X86.Code.F.Leaf_prove_balance.offset K (D + 944) Kg D)
    (hr1096 : LeafBalanceRound.R1096 C I X86.Code.F.Leaf_prove_balance.offset K (D + 944) Kg D)
    (hbd : LeafBalanceCuts.BoundaryOk C I X86.Code.F.Leaf_prove_balance.offset K (D + 944) Kg D) :
    Spec (Host.addrOf X86.Code.F.Leaf_prove_balance.offset) (LeafBalanceDefs.Pre C I K) (LeafBalanceDefs.Post C I K) :=
  leafProveBalanceQ h hlibc hK hKe hd hz hKg hda hc hen htr hlv hKp (LeafBalanceRound.passSep hKp) htk hr1096 hbd

/-- `leafProveBalanceT` with the tasks' contracts from `New_call_13`'s (`layerPassTask`), given its precondition at
each range's entry (`PassPre`). -/
theorem leafProveBalanceU [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    {C : LeafBalanceModel.Callees} {I : LeafBalanceModel.In} {K Kg D : Nat} (hK : 656 ≤ K) (hKe : D + 640 ≤ K)
    (hd : DispatchKit.DispatchSpec D)
    (hz : (Labels.label FoldReduceWalks.taskL).toBitVec.toNat < 2 ^ 32) (hKg : D + 3696 ≤ Kg)
    (hda : DispatchAlloc.ADispatchSpec D) (hc : EqSumsAd.Consts)
    (hen : LeafBalanceCuts.EntryOk C I X86.Code.F.Leaf_prove_balance.offset K (D + 944) Kg D)
    (htr : LeafBalanceCuts.TreeOk C I X86.Code.F.Leaf_prove_balance.offset K (D + 944) Kg D)
    (hlv : LeafBalanceCuts.LevelOk C I X86.Code.F.Leaf_prove_balance.offset K (D + 944) Kg D)
    (hKp : D + 8200 ≤ K) (hpp : LeafBalanceRound.PassPre C I X86.Code.F.Leaf_prove_balance.offset K (D + 944) Kg D)
    (hr1096 : LeafBalanceRound.R1096 C I X86.Code.F.Leaf_prove_balance.offset K (D + 944) Kg D)
    (hbd : LeafBalanceCuts.BoundaryOk C I X86.Code.F.Leaf_prove_balance.offset K (D + 944) Kg D) :
    Spec (Host.addrOf X86.Code.F.Leaf_prove_balance.offset) (LeafBalanceDefs.Pre C I K) (LeafBalanceDefs.Post C I K) :=
  leafProveBalanceT h hlibc hK hKe hd hz hKg hda hc hen htr hlv hKp (LeafBalanceRound.passTasks hpp) hr1096 hbd

/-- `leafProveBalanceU` with `New_call_13`'s precondition at each range's entry (`passPre`). -/
theorem leafProveBalanceV [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    {C : LeafBalanceModel.Callees} {I : LeafBalanceModel.In} {K Kg D : Nat} (hK : 656 ≤ K) (hKe : D + 640 ≤ K)
    (hd : DispatchKit.DispatchSpec D)
    (hz : (Labels.label FoldReduceWalks.taskL).toBitVec.toNat < 2 ^ 32) (hKg : D + 3696 ≤ Kg)
    (hda : DispatchAlloc.ADispatchSpec D) (hc : EqSumsAd.Consts)
    (hen : LeafBalanceCuts.EntryOk C I X86.Code.F.Leaf_prove_balance.offset K (D + 944) Kg D)
    (htr : LeafBalanceCuts.TreeOk C I X86.Code.F.Leaf_prove_balance.offset K (D + 944) Kg D)
    (hlv : LeafBalanceCuts.LevelOk C I X86.Code.F.Leaf_prove_balance.offset K (D + 944) Kg D) (hKp : D + 8200 ≤ K)
    (hr1096 : LeafBalanceRound.R1096 C I X86.Code.F.Leaf_prove_balance.offset K (D + 944) Kg D)
    (hbd : LeafBalanceCuts.BoundaryOk C I X86.Code.F.Leaf_prove_balance.offset K (D + 944) Kg D) :
    Spec (Host.addrOf X86.Code.F.Leaf_prove_balance.offset) (LeafBalanceDefs.Pre C I K) (LeafBalanceDefs.Post C I K) :=
  leafProveBalanceU h hlibc hK hKe hd hz hKg hda hc hen htr hlv hKp (LeafBalanceRound.passPre (by omega)) hr1096 hbd

/-- `leafProveBalanceV` with the round's rest from the cut past the pass's `dispatch` (`R1096Q`, `r1096`). -/
theorem leafProveBalanceW [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    {C : LeafBalanceModel.Callees} {I : LeafBalanceModel.In} {K Kg D : Nat} (hK : 656 ≤ K) (hKe : D + 640 ≤ K)
    (hd : DispatchKit.DispatchSpec D)
    (hz : (Labels.label FoldReduceWalks.taskL).toBitVec.toNat < 2 ^ 32) (hKg : D + 3696 ≤ Kg)
    (hda : DispatchAlloc.ADispatchSpec D) (hc : EqSumsAd.Consts)
    (hen : LeafBalanceCuts.EntryOk C I X86.Code.F.Leaf_prove_balance.offset K (D + 944) Kg D)
    (htr : LeafBalanceCuts.TreeOk C I X86.Code.F.Leaf_prove_balance.offset K (D + 944) Kg D)
    (hlv : LeafBalanceCuts.LevelOk C I X86.Code.F.Leaf_prove_balance.offset K (D + 944) Kg D) (hKp : D + 8200 ≤ K)
    (hrq : LeafBalanceRound.R1096Q C I X86.Code.F.Leaf_prove_balance.offset K (D + 944) Kg D)
    (hbd : LeafBalanceCuts.BoundaryOk C I X86.Code.F.Leaf_prove_balance.offset K (D + 944) Kg D) :
    Spec (Host.addrOf X86.Code.F.Leaf_prove_balance.offset) (LeafBalanceDefs.Pre C I K) (LeafBalanceDefs.Post C I K) :=
  leafProveBalanceV h hlibc hK hKe hd hz hKg hda hc hen htr hlv hKp (LeafBalanceRound.r1096 (by omega) hKp hrq) hbd


/-- `leafProveBalanceW` with the partials' reduce proved (`LeafBalanceRound.r1096q`: the blocks' partials XORed, freed,
copied to 1216), given the pass's values (`PassVals`, the tasks' results as `passAll`'s) and the round's rest past
the messages' copy (`R1146`). -/
theorem leafProveBalanceX [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    {C : LeafBalanceModel.Callees} {I : LeafBalanceModel.In} {K Kg D : Nat} (hK : 656 ≤ K) (hKe : D + 640 ≤ K)
    (hd : DispatchKit.DispatchSpec D)
    (hz : (Labels.label FoldReduceWalks.taskL).toBitVec.toNat < 2 ^ 32) (hKg : D + 3696 ≤ Kg)
    (hda : DispatchAlloc.ADispatchSpec D) (hc : EqSumsAd.Consts)
    (hen : LeafBalanceCuts.EntryOk C I X86.Code.F.Leaf_prove_balance.offset K (D + 944) Kg D)
    (htr : LeafBalanceCuts.TreeOk C I X86.Code.F.Leaf_prove_balance.offset K (D + 944) Kg D)
    (hlv : LeafBalanceCuts.LevelOk C I X86.Code.F.Leaf_prove_balance.offset K (D + 944) Kg D) (hKp : D + 8200 ≤ K)
    (hv : LeafBalanceRound.PassVals C I X86.Code.F.Leaf_prove_balance.offset K D)
    (h1146 : LeafBalanceRound.R1146 C I X86.Code.F.Leaf_prove_balance.offset K (D + 944) Kg D)
    (hbd : LeafBalanceCuts.BoundaryOk C I X86.Code.F.Leaf_prove_balance.offset K (D + 944) Kg D) :
    Spec (Host.addrOf X86.Code.F.Leaf_prove_balance.offset) (LeafBalanceDefs.Pre C I K) (LeafBalanceDefs.Post C I K) :=
  leafProveBalanceW h hlibc hK hKe hd hz hKg hda hc hen htr hlv hKp (LeafBalanceRound.r1096q (by omega) hv h1146)
    hbd

end

end X86.Pilot
