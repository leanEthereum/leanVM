module

public import X86.Cfg.SpecWProgram8
public import X86.Cfg.SpecWProgram
public import X86.Cfg.SpecWNC3BodyKit
public import X86.Cfg.SpecWLayerState
public import X86.Pilot.NC3BodySteps1
public import X86.Pilot.NC3Done
public import X86.Pilot.NC3BodyS93Defs
public import X86.Pilot.NC3BodyKit2
public import X86.Pilot.LayerState
public import X86.Pilot.NC3BodyWalks1
public import X86.Code.F.New_call_b312df2e
public import X86.Sym
public import X86.Sym.Div
public import X86.Pilot.NC3BodyIface
public import X86.Pilot.Block
public import X86.Cfg.SpecWNC3BodyKit2
public import X86.Cfg.SpecWEmbedRun
public import X86.Pilot.NC3BodyS168Defs
public import X86.Pilot.NC3BodyS168Walks
public import X86.Pilot.EmbedRun
public import X86.Pilot.NC3BodyS218T
public import X86.Cfg.SpecWMapSumsKit
public import X86.Cfg.SpecWLeaf
public import X86.Pilot.NC3BodyS298Defs
public import X86.Pilot.NC3BodyS298Walks
public import X86.Pilot.NC3BodyS298Val
public import X86.Pilot.NC3Item
public import X86.Pilot.NC3Zero
public import X86.Pilot.NC3BodyS327Walks
public import X86.Pilot.SweepNC3Program2
public import X86.Cfg.SpecWInduceBasisC
public import X86.Cfg.SpecWLiftSpec
public import X86.Cfg.SpecWLeavesD

/-!
# Pool tasks, every step's writes confined (continued)

`whir_induce::induce_basis`' pool task (`New_call_25`); `field::g_pow` and `leaf::leaves`, the callee of
`build_leaves`' pool task (`New_call_18`).
-/

namespace X86.Pilot.ProgramW

open X86.Pilot

@[expose] public section

/-- **`whir_induce::induce_basis`' pool task** (`New_call_25`), every step's writes confined to the range's chunks and
the stack below the return address (`Post`'s frame); `field::axpy`'s, `mul_base_unreduced`'s and `reduce`'s confined
contracts discharged. -/
theorem induceBasisTaskW [XHostV] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.New_call_def13893.offset) InduceBasisTask.Pre InduceBasisTask.Wt InduceBasisTask.Post :=
  InduceBasisSpec.specW (X86.Code.F.New_call_def13893.placed h)
    (SpecW.at_entry (X86.Code.F.Field_axpy_9a733bc7.placed h) X86.Code.F.Field_axpy_9a733bc7.entry_at (fieldAxpyW h))
    (SpecW.at_entry (X86.Code.F.Mul_base_unreduced_c2f8be89.placed h) X86.Code.F.Mul_base_unreduced_c2f8be89.entry_at
      (mulBaseUnreducedSW h))
    (SpecW.at_entry (X86.Code.F.Reduce_52eedc55.placed h) X86.Code.F.Reduce_52eedc55.entry_at (accReduceW h))

theorem induceBasisTaskG [XHostV] (h : Host.prog = X86.Code.prog) :
    Conc.SpecG Conc.Oracle1.none (Host.addrOf X86.Code.F.New_call_def13893.offset) InduceBasisTask.Pre InduceBasisTask.Wt
      InduceBasisTask.Post :=
  (induceBasisTaskW h).specG

/-- `field::g_pow`, a tail jump to `isa::program::g_pow`: confined to that function's frame. -/
theorem fieldGPowW [XHostV] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.Field_g_pow_4c6df8db.offset) GPow.Pre (fun m => InRange (GPow.F m) 104) GPow.Post := by
  have hk := (X86.Code.F.Field_g_pow_4c6df8db.placed h).1
  rw [show X86.Code.F.Field_g_pow_4c6df8db.code = (.label X86.Code.F.Field_g_pow_4c6df8db.sym : Directive) ::
    Sym.jmpD "_RNvNtCsbGroKH0PH6o_3isa7program5g_pow" :: [] from rfl] at hk
  exact Sym.SpecW.of_tail hk
    (SpecW.at_entry (X86.Code.F.Program_g_pow_e150fc98.placed h) X86.Code.F.Program_g_pow_e150fc98.entry_at (gPowW h))

/-- `stable_lean_vm_core::leaf::leaves`, confined to its output and the stack below the return address (`Post`'s
frame); `partial::<F64>`'s, `mul_base_unreduced`'s, `reduce`'s, `g_pow`'s, `try_map`'s and `memcpy`'s confined
contracts discharged. -/
theorem leavesW [XHostV] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.Leaves_4f5325c5.offset) LeavesModel.Pre LeavesModel.Wt LeavesModel.Post :=
  LeavesSpec.specW (X86.Code.F.Leaves_4f5325c5.placed h)
    (SpecW.at_entry (X86.Code.F.Multilinear_partial_6cec9a6e.placed h) X86.Code.F.Multilinear_partial_6cec9a6e.entry_at
      (partialF64W h))
    (SpecW.at_entry (X86.Code.F.Mul_base_unreduced_c2f8be89.placed h) X86.Code.F.Mul_base_unreduced_c2f8be89.entry_at
      (mulBaseUnreducedSW h))
    (SpecW.at_entry (X86.Code.F.Reduce_52eedc55.placed h) X86.Code.F.Reduce_52eedc55.entry_at (accReduceW h))
    (SpecW.at_entry (X86.Code.F.Field_g_pow_4c6df8db.placed h) X86.Code.F.Field_g_pow_4c6df8db.entry_at (fieldGPowW h))
    (SpecW.at_entry (X86.Code.F.Try_map_d5110cf3.placed h) X86.Code.F.Try_map_d5110cf3.entry_at (reduceMapW h))
    (memcpyW h)

end

end X86.Pilot.ProgramW
