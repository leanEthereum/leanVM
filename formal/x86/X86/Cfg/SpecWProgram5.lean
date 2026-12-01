module

public import X86.Cfg.SpecWProgram4
public import X86.Cfg.SpecWNC33Spec
public import X86.Cfg.SpecWNC4BodyS3
public import X86.Cfg.SpecWCommitStates2
public import X86.Cfg.SpecWDotRows2
public import X86.Cfg.SpecWWrittenTask2
public import X86.Cfg.SpecWFoldState2
public import X86.Cfg.SpecWNC28E
public import X86.Cfg.SpecWExpandC
public import X86.Cfg.SpecWFieldMul

/-!
# Eight more pool tasks, every step's writes confined

`whir_lanes::Lanes::fold`'s pool task with its callees' confined contracts (`row` both, `x_at` both,
`mul_unreduced`, `mul_base_unreduced` with its frame, `reduce`); `skip::sums`' with `Layer::state`'s, `memset`'s,
`embed_run`'s, `block`'s and `memcpy`'s; the pool tasks of `commit_states`, `dot_rows`, the written rows,
`fold_state`, `Dense::table` and the expansion (with `partial::<F64>`); each with the concurrency layer's contract.
-/

namespace X86.Pilot.ProgramW

open X86.Pilot

@[expose] public section

/-- **`Lanes::fold`'s pool task** (`New_call_33`), confined to the task's chunks and its stack, its callees'
confined contracts discharged. -/
theorem foldTaskW [XHostV] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.New_call_e2812849.offset) NC33Model.Pre NC33Model.Wt NC33Model.Post :=
  NC33Model.specW (X86.Code.F.New_call_e2812849.placed h)
    ⟨SpecW.at_entry (X86.Code.F.Whir_lanes_row_5dede984.placed h) X86.Code.F.Whir_lanes_row_5dede984.entry_at (whirRowW h),
      SpecW.at_entry (X86.Code.F.Whir_lanes_row_47b037e3.placed h) X86.Code.F.Whir_lanes_row_47b037e3.entry_at (whirRow8W h),
      SpecW.at_entry (X86.Code.F.Xmul_x_at_5fe99578.placed h) X86.Code.F.Xmul_x_at_5fe99578.entry_at (xmulXAtF128W h),
      SpecW.at_entry (X86.Code.F.Xmul_x_at_940e32ff.placed h) X86.Code.F.Xmul_x_at_940e32ff.entry_at (xmulXAtW h),
      SpecW.at_entry (X86.Code.F.Mul_unreduced_f67eb49f.placed h) X86.Code.F.Mul_unreduced_f67eb49f.entry_at (mulUnreducedW h),
      SpecW.at_entry (X86.Code.F.Mul_base_unreduced_c2f8be89.placed h) X86.Code.F.Mul_base_unreduced_c2f8be89.entry_at
        (mulBaseUnreducedSW h),
      SpecW.at_entry (X86.Code.F.Reduce_52eedc55.placed h) X86.Code.F.Reduce_52eedc55.entry_at (accReduceW h)⟩

theorem foldTaskG [XHostV] (h : Host.prog = X86.Code.prog) :
    Conc.SpecG Conc.Oracle1.none (Host.addrOf X86.Code.F.New_call_e2812849.offset) NC33Model.Pre NC33Model.Wt
      NC33Model.Post :=
  (foldTaskW h).specG

/-- `keccak_gkr::Layer::state`, writing nothing. -/
theorem layerStateW [XHostV] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.State_81c6c04b.offset) LayerState.Pre LayerState.Wt LayerState.Post :=
  LayerState.specW (X86.Code.F.State_81c6c04b.placed h)

/-- `kernels::embed_run`, confined to its output and its stack, `memcpy`'s confined contract discharged. -/
theorem embedRunW [XHostV] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.Kernels_embed_run_82bfd8a1.offset) EmbedRun.Pre EmbedRun.Wt EmbedRun.Post :=
  EmbedRun.specW (X86.Code.F.Kernels_embed_run_82bfd8a1.placed h) (memcpyW h)

/-- **`skip::sums`' pool task** (`New_call_4`), confined to the range's slots and its stack, its callees' confined
contracts discharged. -/
theorem skipSumsTaskW [XHostV] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.New_call_abe710e4.offset) (fun m => NC4Model.Pre m ∧ NC4BodyStage3.BPF m) NC4Model.Wt
      (NC4Model.Post NC4BodyModel6.cF) :=
  NC4BodyStage3.specW (X86.Code.F.New_call_abe710e4.placed h)
    (SpecW.at_entry (X86.Code.F.State_81c6c04b.placed h) X86.Code.F.State_81c6c04b.entry_at (layerStateW h))
    (memsetW h)
    (SpecW.at_entry (X86.Code.F.Kernels_embed_run_82bfd8a1.placed h) X86.Code.F.Kernels_embed_run_82bfd8a1.entry_at (embedRunW h))
    (SpecW.at_entry (X86.Code.F.Stable_parallel_block_433b8b13.placed h) X86.Code.F.Stable_parallel_block_433b8b13.entry_at (blockW h))
    (memcpyW h)

theorem skipSumsTaskG [XHostV] (h : Host.prog = X86.Code.prog) :
    Conc.SpecG Conc.Oracle1.none (Host.addrOf X86.Code.F.New_call_abe710e4.offset)
      (fun m => NC4Model.Pre m ∧ NC4BodyStage3.BPF m) NC4Model.Wt (NC4Model.Post NC4BodyModel6.cF) :=
  (skipSumsTaskW h).specG


/-- **`commit_states`' pool task** (`New_call_8`), confined to the range's columns and its frame. -/
theorem commitStatesTaskW [XHostV] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.New_call_32d0c18a.offset) CommitStatesTask.Pre CommitStatesTask.Wt CommitStatesTask.Post :=
  CommitStatesTask.specW (X86.Code.F.New_call_32d0c18a.placed h) (memcpyW h)

theorem commitStatesTaskG [XHostV] (h : Host.prog = X86.Code.prog) :
    Conc.SpecG Conc.Oracle1.none (Host.addrOf X86.Code.F.New_call_32d0c18a.offset) CommitStatesTask.Pre CommitStatesTask.Wt
      CommitStatesTask.Post :=
  (commitStatesTaskW h).specG

/-- **`dot_rows`' pool task** (`New_call_20`), confined to the range's slots and its frame. -/
theorem dotRowsTaskW [XHostV] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.New_call_69122d05.offset) DotRowsTask.Pre DotRowsTask.Wt DotRowsTask.Post :=
  DotRowsTask.specW (X86.Code.F.New_call_69122d05.placed h)
    (SpecW.at_entry (X86.Code.F.Try_map_d5110cf3.placed h) X86.Code.F.Try_map_d5110cf3.entry_at (reduceMapW h))

theorem dotRowsTaskG [XHostV] (h : Host.prog = X86.Code.prog) :
    Conc.SpecG Conc.Oracle1.none (Host.addrOf X86.Code.F.New_call_69122d05.offset) DotRowsTask.Pre DotRowsTask.Wt
      DotRowsTask.Post :=
  (dotRowsTaskW h).specG

/-- **The written rows' pool task** (`New_call_30`), confined to the range's slots and its frame. -/
theorem writtenTaskW [XHostV] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.New_call_9b5348ec.offset) WrittenTask.Pre WrittenTask.Wt WrittenTask.Post :=
  WrittenTask.specW (X86.Code.F.New_call_9b5348ec.placed h) (memsetW h) (memcpyW h)

theorem writtenTaskG [XHostV] (h : Host.prog = X86.Code.prog) :
    Conc.SpecG Conc.Oracle1.none (Host.addrOf X86.Code.F.New_call_9b5348ec.offset) WrittenTask.Pre WrittenTask.Wt
      WrittenTask.Post :=
  (writtenTaskW h).specG

/-- **`fold_state`'s pool task** (`New_call_12`), confined to the chunks' `lo` elements and its stack. -/
theorem foldStateTaskW [XHostV] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.New_call_f5c4ae36.offset) FoldStateTask.Pre FoldStateTask.WtR FoldStateTask.Post :=
  FoldStateTask.specW (X86.Code.F.New_call_f5c4ae36.placed h)
    (SpecW.at_entry (X86.Code.F.Mul_unreduced_f67eb49f.placed h) X86.Code.F.Mul_unreduced_f67eb49f.entry_at (mulUnreducedW h))
    (SpecW.at_entry (X86.Code.F.Reduce_52eedc55.placed h) X86.Code.F.Reduce_52eedc55.entry_at (accReduceW h))

theorem foldStateTaskG [XHostV] (h : Host.prog = X86.Code.prog) :
    Conc.SpecG Conc.Oracle1.none (Host.addrOf X86.Code.F.New_call_f5c4ae36.offset) FoldStateTask.Pre FoldStateTask.WtR
      FoldStateTask.Post :=
  (foldStateTaskW h).specG


/-- **`Dense::table`'s pool task** (`New_call_28`), confined to the range's slots and its stack, its callees' confined
contracts discharged. -/
theorem denseTableTaskW [XHostV] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.New_call_256db43a.offset) NC28Model.Pre NC28Model.Wt NC28Model.Post :=
  NC28Spec.specW (X86.Code.F.New_call_256db43a.placed h)
    (SpecW.at_entry (X86.Code.F.Stable_parallel_block_433b8b13.placed h) X86.Code.F.Stable_parallel_block_433b8b13.entry_at (blockW h))
    (SpecW.at_entry (X86.Code.F.Whir_lanes_row_5dede984.placed h) X86.Code.F.Whir_lanes_row_5dede984.entry_at (whirRowW h))
    (memsetW h)
    (SpecW.at_entry (X86.Code.F.Xmul_x_at_5fe99578.placed h) X86.Code.F.Xmul_x_at_5fe99578.entry_at (xmulXAtF128W h))
    (SpecW.at_entry (X86.Code.F.Mul_unreduced_f67eb49f.placed h) X86.Code.F.Mul_unreduced_f67eb49f.entry_at (mulUnreducedW h))
    (memcpyW h)

theorem denseTableTaskG [XHostV] (h : Host.prog = X86.Code.prog) :
    Conc.SpecG Conc.Oracle1.none (Host.addrOf X86.Code.F.New_call_256db43a.offset) NC28Model.Pre NC28Model.Wt
      NC28Model.Post :=
  (denseTableTaskW h).specG


/-- `multilinear::partial::<F64>`, confined to its output and its red zone. -/
theorem partialF64W [XHostV] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.Multilinear_partial_6cec9a6e.offset) Partial.Pre Partial.Wt Partial.Post :=
  Partial.specW (X86.Code.F.Multilinear_partial_6cec9a6e.placed h)

/-- **The expansion's pool task** (`New_call_23`), confined to the range's items and its stack, `partial`'s,
`mul_base_unreduced`'s and `reduce`'s confined contracts discharged. -/
theorem expandTaskW [XHostV] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.New_call_50580ca7.offset) ExpandModel.Pre ExpandModel.Wt ExpandModel.Post :=
  ExpandSpec.specW (X86.Code.F.New_call_50580ca7.placed h)
    (SpecW.at_entry (X86.Code.F.Multilinear_partial_6cec9a6e.placed h) X86.Code.F.Multilinear_partial_6cec9a6e.entry_at
      (partialF64W h))
    (SpecW.at_entry (X86.Code.F.Mul_base_unreduced_c2f8be89.placed h) X86.Code.F.Mul_base_unreduced_c2f8be89.entry_at
      (mulBaseUnreducedSW h))
    (SpecW.at_entry (X86.Code.F.Reduce_52eedc55.placed h) X86.Code.F.Reduce_52eedc55.entry_at (accReduceW h))

theorem expandTaskG [XHostV] (h : Host.prog = X86.Code.prog) :
    Conc.SpecG Conc.Oracle1.none (Host.addrOf X86.Code.F.New_call_50580ca7.offset) ExpandModel.Pre ExpandModel.Wt
      ExpandModel.Post :=
  (expandTaskW h).specG


/-- `field::mul`, writing nothing. -/
theorem fieldMulW [XHostV] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.Field_mul_34eb0621.offset) FieldMul.Pre FieldMul.Wt FieldMul.Post :=
  FieldMul.specW (X86.Code.F.Field_mul_34eb0621.placed h) (X86.Code.F.X86_mul_b93ad682.placed h)

/-- `field::axpy`, confined to `y` and its stack, calling `field::mul`. -/
theorem fieldAxpyW [XHostV] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.Field_axpy_9a733bc7.offset) FieldAxpy.Pre FieldAxpy.Wt FieldAxpy.Post :=
  FieldAxpy.specW (X86.Code.F.Field_axpy_9a733bc7.placed h) (X86.Code.F.Field_mul_34eb0621.placed h)
    (X86.Code.F.X86_mul_b93ad682.placed h)

end

end X86.Pilot.ProgramW
