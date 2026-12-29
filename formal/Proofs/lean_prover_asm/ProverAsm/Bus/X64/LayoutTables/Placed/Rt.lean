module

public import ProverAsm.Bus.X64.LayoutTables.Placed.Run
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Spec
public import ProverAsm.Bus.X64.LayoutTables.FormAdd.Spec
public import ProverAsm.Bus.X64.LayoutTables.EMul.Exit
public import ProverAsm.Bus.X64.LayoutTables.Clmul.Exit
public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Spec
public import ProverAsm.Heavy

/-!
# `placed` meets its contract with the runtime's contracts only

`keccakPlaced_spec_rt` is `keccakPlaced_spec` with the contracts of `<Form as Add>::add` and `Form::add_scaled`
built from their code placed (`formAdd_spec`, `add_scaled_spec`), and those of their callees `dying_next`,
`<E as Mul>::mul` and `clmul` built the same way. The hypotheses that stay are the runtime's contracts (`malloc`,
`free`, `memcpy` and `memmove`) and the code of each function placed.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Placed

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverX64V3Clmul.Verifier.FlushesKeccakClosure8

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {Sr : Nat}

/-- **`placed` meets its contract**, for a stack of `Sr + 496` bytes for its callees (`formAddStack Sr`, the
largest), given the code of `placed`, `add`, `add_scaled`, `dying_next`, `<E as Mul>::mul` and `clmul` placed and the
runtime's contracts for stacks within `Sr ≥ 176` (`clmul`'s 48 bytes below `mul`'s 128). -/
theorem keccakPlaced_spec_rt (hp : Placed code k) {ks kfa kdn ke kcm : Nat}
    (hps : Placed ProverX64V3Clmul.Verifier.FormAddScaled.code ks)
    (hpfa : Placed ProverX64V3Clmul.Verifier.AddAdd.code kfa)
    (hpdn : Placed ProverX64V3Clmul.Verifier.FieldEDyingNext.code kdn)
    (hpe : Placed ProverX64V3Clmul.Verifier.MulMul.code ke)
    (hpcm : Placed ProverX64V3Clmul.Verifier.FieldClmul.code kcm)
    (hmal : MallocSpec rt Sr) (hfree : FreeSpec rt Sr) (hcpy : MemcpySpec Sr) (hmm : MemmoveSpec Sr)
    (hR : 176 ≤ Sr) : KeccakPlacedSpec rt (Sr + 496) := by
  have hmul : EMulSpec Sr :=
    EMul.emul_spec hpe (Clmul.clmul_spec hpcm (show 48 ≤ Sr - 128 by omega)) (show Sr - 128 + 128 ≤ Sr by omega)
  have hads : AddScaledSpec rt Sr := AddScaled.add_scaled_spec hps hmal hcpy hmm hfree hmul
  have hadd : FormAddSpec rt Sr :=
    FormAdd.formAdd_spec hpfa hads (LayoutOf.DyingNext.dyingNext_spec hpdn hfree le_rfl) hfree
  exact keccakPlaced_spec hp hmal (by omega) hfree (by omega) hadd (by unfold formAddStack; omega) hads
    (by unfold addScaledStack; omega)

end

#guard_axioms keccakPlaced_spec_rt

end

end ProverAsm.Bus.X64.LayoutTables.Placed
