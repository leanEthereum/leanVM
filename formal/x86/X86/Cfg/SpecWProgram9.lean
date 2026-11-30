module

public import X86.Cfg.SpecWProgram8
public import X86.Cfg.SpecWProgram
public import X86.Cfg.SpecWNC3BodyB
public import X86.Cfg.SpecWNC3BodyC
public import X86.Cfg.SpecWNC3BodyD
public import X86.Cfg.SpecWNC3BodyE
public import X86.Pilot.SweepNC3Program2
public import X86.Cfg.SpecWInduceBasisC
public import X86.Cfg.SpecWLiftSpec
public import X86.Cfg.SpecWLeavesD

/-!
# Pool tasks, every step's writes confined (continued)

`product::polynomial`'s pool task (`New_call_3`) with its fold's body confined: no body hypothesis.
`whir_induce::induce_basis`' pool task (`New_call_25`); `Terms::lift`'s (`New_call_31`); `field::g_pow` and
`leaf::leaves`, the callee of `build_leaves`' pool task (`New_call_18`).
-/

namespace X86.Pilot.ProgramW

open X86.Pilot

@[expose] public section

section
variable [AllocModel] [XHost]

/-- **`product::polynomial`'s fold body's steps**, every step's writes confined, in the program: `calloc`, `memset`,
`Layer::state`, `embed_run`, `map_sums` and `mul_unreduced` confined. -/
theorem nc3StepsW (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    NC3BodyIface.StepsW X86.Code.F.New_call_3.offset NC3BP := by
  have hp := X86.Code.F.New_call_3.placed h
  exact ⟨NC3BodySteps3.s67W hp hlibc.callocWX, NC3BodySteps1.s87W hp (memsetW h).toX,
    NC3BodyS93.s93W hp (SpecW.at_entry (X86.Code.F.State.placed h) X86.Code.F.State.entry_at (layerStateW h)).toX
      fun _ hb => hb.1,
    NC3BodySteps2.s127W hp (memsetW h).toX, NC3BodySteps4.s145W hp, NC3BodyS152.s152W hp,
    NC3BodyS168.s168W hp (SpecW.at_entry (X86.Code.F.Kernels_embed_run.placed h)
      X86.Code.F.Kernels_embed_run.entry_at (embedRunW h)).toX fun _ hb => hb.2.1,
    NC3BodyS186.s186W hp, NC3BodyS218.s218W hp fun _ hb => hb.2.2.2,
    NC3BodyS298.s298W hp (SpecW.at_entry (X86.Code.F.Kernels_map_sums.placed h) X86.Code.F.Kernels_map_sums.entry_at
      (mapSumsW h)).toX fun _ hb => hb.2.2.1,
    NC3BodyS327.s327W hp (SpecW.at_entry (X86.Code.F.Mul_unreduced.placed h) X86.Code.F.Mul_unreduced.entry_at
      (mulUnreducedW h)).toX⟩

/-- **`product::polynomial`'s pool task** (`New_call_3`), every step's writes, the allocator's included, confined to
the range's slots, its stack, the registry and the bytes not data memory at the entry, each task's contribution the
Rust's (`NC3BodyModel.cF`), under the item loop's precondition and the body's (`NC3BP`); every callee's confined
contract discharged, libc's allocator succeeding. -/
theorem polynomialTaskWX' (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    SpecWX Alloc.Reg (Host.addrOf X86.Code.F.New_call_3.offset) (fun m => NC3Model.Pre m ∧ NC3BP m) NC3Model.Wt
      (NC3Model.Post NC3BodyModel.cF) :=
  polynomialTaskWX h hlibc (NC3BodyIface.bodyW (nc3StepsW h hlibc))

end

/-- **`whir_induce::induce_basis`' pool task** (`New_call_25`), every step's writes confined to the range's chunks and
the stack below the return address (`Post`'s frame); `field::axpy`'s, `mul_base_unreduced`'s and `reduce`'s confined
contracts discharged. -/
theorem induceBasisTaskW [XHost] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.New_call_25.offset) InduceBasisTask.Pre InduceBasisTask.Wt InduceBasisTask.Post :=
  InduceBasisSpec.specW (X86.Code.F.New_call_25.placed h)
    (SpecW.at_entry (X86.Code.F.Field_axpy.placed h) X86.Code.F.Field_axpy.entry_at (fieldAxpyW h))
    (SpecW.at_entry (X86.Code.F.Mul_base_unreduced.placed h) X86.Code.F.Mul_base_unreduced.entry_at
      (mulBaseUnreducedSW h))
    (SpecW.at_entry (X86.Code.F.Reduce.placed h) X86.Code.F.Reduce.entry_at (accReduceW h))

theorem induceBasisTaskG [XHost] (h : Host.prog = X86.Code.prog) :
    Conc.SpecG Conc.Oracle1.none (Host.addrOf X86.Code.F.New_call_25.offset) InduceBasisTask.Pre InduceBasisTask.Wt
      InduceBasisTask.Post :=
  (induceBasisTaskW h).specG

/-- **`stack_open::basis::Terms::lift`'s pool task** (`New_call_31`), every step's writes confined to the range's output
blocks and the stack below the return address (`Post`'s frame); `memset`'s, `memcpy`'s, `field::mul`'s,
`mul_unreduced`'s and `reduce`'s confined contracts discharged. -/
theorem liftTaskW [XHost] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.New_call_31.offset) LiftModel.Pre LiftModel.Wt LiftModel.Post :=
  LiftSpec.specW (X86.Code.F.New_call_31.placed h) (memsetW h) (memcpyW h)
    (SpecW.at_entry (X86.Code.F.Field_mul.placed h) X86.Code.F.Field_mul.entry_at (fieldMulW h))
    (SpecW.at_entry (X86.Code.F.Mul_unreduced.placed h) X86.Code.F.Mul_unreduced.entry_at (mulUnreducedW h))
    (SpecW.at_entry (X86.Code.F.Reduce.placed h) X86.Code.F.Reduce.entry_at (accReduceW h))

theorem liftTaskG [XHost] (h : Host.prog = X86.Code.prog) :
    Conc.SpecG Conc.Oracle1.none (Host.addrOf X86.Code.F.New_call_31.offset) LiftModel.Pre LiftModel.Wt
      LiftModel.Post :=
  (liftTaskW h).specG

/-- `field::g_pow`, a tail jump to `isa::program::g_pow`: confined to that function's frame. -/
theorem fieldGPowW [XHost] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.Field_g_pow.offset) GPow.Pre (fun m => InRange (GPow.F m) 104) GPow.Post := by
  have hk := (X86.Code.F.Field_g_pow.placed h).1
  rw [show X86.Code.F.Field_g_pow.code = (.label X86.Code.F.Field_g_pow.sym : Directive) ::
    Sym.jmpD "_RNvNtCsaLbVFTWdKgj_3isa7program5g_pow" :: [] from rfl] at hk
  exact Sym.SpecW.of_tail hk
    (SpecW.at_entry (X86.Code.F.Program_g_pow.placed h) X86.Code.F.Program_g_pow.entry_at (gPowW h))

/-- `stable_lean_vm_core::leaf::leaves`, confined to its output and the stack below the return address (`Post`'s
frame); `partial::<F64>`'s, `mul_base_unreduced`'s, `reduce`'s, `g_pow`'s, `try_map`'s and `memcpy`'s confined
contracts discharged. -/
theorem leavesW [XHost] (h : Host.prog = X86.Code.prog) :
    SpecW (Host.addrOf X86.Code.F.Leaves.offset) LeavesModel.Pre LeavesModel.Wt LeavesModel.Post :=
  LeavesSpec.specW (X86.Code.F.Leaves.placed h)
    (SpecW.at_entry (X86.Code.F.Multilinear_partial.placed h) X86.Code.F.Multilinear_partial.entry_at
      (partialF64W h))
    (SpecW.at_entry (X86.Code.F.Mul_base_unreduced.placed h) X86.Code.F.Mul_base_unreduced.entry_at
      (mulBaseUnreducedSW h))
    (SpecW.at_entry (X86.Code.F.Reduce.placed h) X86.Code.F.Reduce.entry_at (accReduceW h))
    (SpecW.at_entry (X86.Code.F.Field_g_pow.placed h) X86.Code.F.Field_g_pow.entry_at (fieldGPowW h))
    (SpecW.at_entry (X86.Code.F.Try_map_2.placed h) X86.Code.F.Try_map_2.entry_at (reduceMapW h))
    (memcpyW h)

end

end X86.Pilot.ProgramW
