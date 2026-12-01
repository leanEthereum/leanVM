module

public import X86.Pilot.SweepNC3Program
public import X86.Pilot.SweepOProgram
public import X86.Code.F.State_81c6c04b
public import X86.Code.F.Kernels_embed_run_82bfd8a1
public import X86.Code.F.Mul_unreduced_f67eb49f
public import X86.Pilot.NC3BodySteps1
public import X86.Pilot.NC3BodySteps2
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
public import X86.Pilot.NC3BodyS168Defs
public import X86.Pilot.NC3BodyS168Walks
public import X86.Pilot.EmbedRun
public import X86.Pilot.NC3BodyS218T
public import X86.Pilot.NC3BodyS298Defs
public import X86.Pilot.NC3BodyS298Walks
public import X86.Pilot.NC3BodyS298Val
public import X86.Pilot.NC3Item
public import X86.Pilot.NC3Zero
public import X86.Pilot.NC3BodyS327Walks
public import X86.Pilot.NC3BodySteps4
public import X86.Pilot.NC3BodyS152
public import X86.Pilot.NC3BodyS186

/-!
# `product::polynomial`'s pool task in the program, its fold's body proved

The body's steps (`NC3BodyIface.Steps`) from the step theorems, the callees (`Layer::state`, `embed_run`, `map_sums`,
`mul_unreduced`, `memset`, `calloc`) discharged; `polynomialTask'` is `polynomialTask` at `NC3BodyModel.cF` with no
body hypothesis, under the body's precondition `NC3BP`.
-/

namespace X86.Pilot

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- The fold's body's precondition: the closure, the layer, its witness and the maps' vector read through it, each
task's `Layer::state` segment and block (`B93`); `embed_run`'s tables, the run loop's constants and each task's block
(`B168`); the tasks, the maps and `transpose_bytes`' tables (`BPS298`); `transpose_bits`' tables' words (`Tab`). -/
def NC3BP (m : MachineData) : Prop :=
  NC3BodyS93Defs.B93 m ∧ NC3BodyS168Defs.B168 m ∧ NC3BodyS298Defs.BPS298 m ∧ NC3BodyS218Ln.Tab m

end

end

end X86.Pilot
