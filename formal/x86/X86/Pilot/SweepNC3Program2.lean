module

public import X86.Pilot.SweepNC3Program
public import X86.Pilot.SweepOProgram
public import X86.Code.F.State
public import X86.Code.F.Kernels_embed_run
public import X86.Code.F.Mul_unreduced
public import X86.Pilot.NC3BodySteps1
public import X86.Pilot.NC3BodySteps2
public import X86.Pilot.NC3BodySteps3
public import X86.Pilot.NC3BodySteps4
public import X86.Pilot.NC3BodyS93
public import X86.Pilot.NC3BodyS152
public import X86.Pilot.NC3BodyS168
public import X86.Pilot.NC3BodyS186
public import X86.Pilot.NC3BodyS218
public import X86.Pilot.NC3BodyS298
public import X86.Pilot.NC3BodyS327

/-!
# `product::polynomial`'s pool task in the program, its fold's body proved

The body's steps (`NC3BodyIface.Steps`) from the step theorems, the callees (`Layer::state`, `embed_run`, `map_sums`,
`mul_unreduced`, `memset`, `calloc`) discharged; `polynomialTask'` is `polynomialTask` at `NC3BodyModel.cF` with no
body hypothesis, under the body's precondition `NC3BP`.
-/

namespace X86.Pilot

@[expose] public section

section
variable [AllocModel] [XHost]

/-- The fold's body's precondition: the closure, the layer, its witness and the maps' vector read through it, each
task's `Layer::state` segment and block (`B93`); `embed_run`'s tables, the run loop's constants and each task's block
(`B168`); the tasks, the maps and `transpose_bytes`' tables (`BPS298`); `transpose_bits`' tables' words (`Tab`). -/
def NC3BP (m : MachineData) : Prop :=
  NC3BodyS93Defs.B93 m ∧ NC3BodyS168Defs.B168 m ∧ NC3BodyS298Defs.BPS298 m ∧ NC3BodyS218Ln.Tab m

/-- **The fold's body's steps** in the program. -/
theorem nc3Steps (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    NC3BodyIface.Steps X86.Code.F.New_call_3.offset NC3BP := by
  have hp := X86.Code.F.New_call_3.placed h
  exact ⟨NC3BodySteps3.s67 hp hlibc.callocOk, NC3BodySteps1.s87 hp (memset h),
    NC3BodyS93.s93 hp (Spec.at_entry (X86.Code.F.State.placed h) X86.Code.F.State.entry_at (layerState h))
      fun _ hb => hb.1,
    NC3BodySteps2.s127 hp (memset h), NC3BodySteps4.s145 hp, NC3BodyS152.s152 hp,
    NC3BodyS168.s168 hp (Spec.at_entry (X86.Code.F.Kernels_embed_run.placed h) X86.Code.F.Kernels_embed_run.entry_at
      (embedRun h)) fun _ hb => hb.2.1,
    NC3BodyS186.s186 hp, NC3BodyS218.s218 hp fun _ hb => hb.2.2.2,
    NC3BodyS298.s298 hp (Spec.at_entry (X86.Code.F.Kernels_map_sums.placed h) X86.Code.F.Kernels_map_sums.entry_at
      (mapSums h)) fun _ hb => hb.2.2.1,
    NC3BodyS327.s327 hp (Spec.at_entry (X86.Code.F.Mul_unreduced.placed h) X86.Code.F.Mul_unreduced.entry_at
      (mulUnreduced h))⟩

/-- The pool task of `stable_keccak_gkr::product::polynomial`: its contract at its address in the program, each task's
contribution the Rust's (`NC3BodyModel.cF`), under the item loop's precondition and the body's (`NC3BP`), the callees'
contracts discharged, libc's allocator succeeding. -/
theorem polynomialTask' (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.New_call_3.offset) (fun m => NC3Model.Pre m ∧ NC3BP m)
      (NC3Model.Post NC3BodyModel.cF) :=
  polynomialTask h hlibc (NC3BodyIface.body (nc3Steps h hlibc))

end

end

end X86.Pilot
