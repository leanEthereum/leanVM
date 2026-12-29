module

public import ProverAsm.Bus.X64.LayoutTables.Limb.Spec
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Spec
public import ProverAsm.Bus.X64.LayoutTables.FormAdd.Spec
public import ProverAsm.Bus.X64.LayoutTables.EMul.Exit
public import ProverAsm.Bus.X64.LayoutTables.Clmul.Exit
public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Spec
public import ProverAsm.Bus.X64.LayoutTables.VC.Spec
public import ProverAsm.Bus.X64.LayoutTables.LL.Spec
public import ProverAsm.Bus.X64.LayoutTables.IterDrop.Spec
public import ProverAsm.Heavy

/-!
# `limb` meets its contract with the runtime's contracts only

`keccakLimb_spec_rt` is `keccakLimb_spec` with the contract of `<Form as Add>::add` built from its code placed
(`formAdd_spec`), those of its callees `add_scaled`, `dying_next`, `<E as Mul>::mul` and `clmul` built the same way,
`layout_limb`'s from its code placed (`layoutLimb_spec`, with the drop glue of an emptied `array::IntoIter`,
`intoIterDropEmpty_spec`), and `value_column`'s from its code (`valueColumn_spec`). The hypotheses that stay are the
runtime's contracts (`malloc`, `free`, `memcpy` and `memmove`) and the code of each function placed. The jump table of
`value_column` is in the precondition as the image has it (`VcJtAt`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Limb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverX64V3Clmul.Verifier.FlushesKeccakClosure6

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {Sr So : Nat}

/-- **`limb` meets its contract** for `So`, given the code of `limb`, `add`, `add_scaled`, `dying_next`,
`<E as Mul>::mul`, `clmul`, `value_column`, `layout_limb` and the drop glue of `array::IntoIter<Option<Form>, 3>`
placed, the runtime's contracts for stacks within `Sr ≥ 176` (`add`'s stack for `Sr` within `So`) and
`value_column`'s jump table's ELF facts. -/
theorem keccakLimb_spec_rt (hp : Placed code k) {ks kfa kdn ke kcm : Nat}
    (hps : Placed ProverX64V3Clmul.Verifier.FormAddScaled.code ks)
    (hpfa : Placed ProverX64V3Clmul.Verifier.AddAdd.code kfa)
    (hpdn : Placed ProverX64V3Clmul.Verifier.FieldEDyingNext.code kdn)
    (hpe : Placed ProverX64V3Clmul.Verifier.MulMul.code ke)
    (hpcm : Placed ProverX64V3Clmul.Verifier.FieldClmul.code kcm)
    {kv : Nat} (hpv : Placed ProverX64V3Clmul.Verifier.LayoutValueColumn.code kv)
    {kll kid : Nat} (hpll : Placed ProverX64V3Clmul.Verifier.LayoutLayoutLimb.code kll)
    (hpid : Placed ProverX64V3Clmul.Verifier.LayoutFormIntoIter2.code kid)
    (hmal : MallocSpec rt Sr) (hfree : FreeSpec rt Sr) (hcpy : MemcpySpec Sr) (hmm : MemmoveSpec Sr)
    (hR : 176 ≤ Sr) (hSr : formAddStack Sr ≤ So) : KeccakLimbSpec rt So := by
  unfold formAddStack at hSr
  have hmul : EMulSpec Sr :=
    EMul.emul_spec hpe (Clmul.clmul_spec hpcm (show 48 ≤ Sr - 128 by omega)) (show Sr - 128 + 128 ≤ Sr by omega)
  have hads : AddScaledSpec rt Sr := AddScaled.add_scaled_spec hps hmal hcpy hmm hfree hmul
  have hdn : LayoutOf.DyingNext.DyingNextSpec rt (Sr + 64) := LayoutOf.DyingNext.dyingNext_spec hpdn hfree le_rfl
  have hadd : FormAddSpec rt Sr := FormAdd.formAdd_spec hpfa hads hdn hfree
  have hll : LayoutLimbSpec rt So :=
    LL.layoutLimb_spec hpll hmal (by omega) hdn (by omega) hadd (by unfold formAddStack; omega)
      (IterDrop.intoIterDropEmpty_spec (S := 72) hpid) (by omega) le_rfl
  exact keccakLimb_spec hp (VC.valueColumn_spec (S := So + 560) hpv) le_rfl hmal (by omega) hll hadd (by omega)

end

#guard_axioms keccakLimb_spec_rt

end

end ProverAsm.Bus.X64.LayoutTables.Limb
