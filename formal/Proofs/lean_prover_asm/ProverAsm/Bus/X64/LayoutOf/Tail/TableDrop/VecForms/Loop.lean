module

public import ProverAsm.Bus.X64.LayoutOf.Tail.TableDrop.VecForms.Forms
public import ProverAsm.Bus.X64.LayoutOf.Tail.TableDrop.VecForms.Fo
public import ProverAsm.Bus.X64.LayoutOf.Tail.TableDrop.VecForms.Root
public import ProverAsm.Bus.X64.LayoutOf.Tail.TableDrop.VecForms.ZRoot
public import ProverAsm.Bus.X64.LayoutOf.Tail.TableDrop.VecForms.Leaf
public import ProverAsm.Bus.X64.LayoutOf.Tail.TableDrop.VecForms.Climb
public import ProverAsm.Bus.X64.LayoutOf.Tail.TableDrop.VecForms.Down
public import ProverAsm.Bus.X64.LayoutOf.Tail.TableDrop.VecForms.End
public import ProverAsm.Heavy

/-!
# `drop_glue::<Vec<Form>>`: its loop

`cut_step` takes each cut of the table to the loop's end or to a cut of smaller measure; `loop_done` is the whole loop,
from its head at the first form.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.VecForms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame
open ProverAsm.Bus.X64.LayoutOf.DropForms (treeBlocks dRel fact μ fact_past PF)
open ProverAsm.Model.Layout.Verifier (FormRs)
open ProverX64V3Clmul.Verifier.LayoutFormVec4

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {fs : List FormRs}
  {ns : List (Option Node)} {m0 : MachineData}

/-- **Each cut of the table** reaches the return or a cut of smaller measure. -/
theorem cut_step (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 80 ≤ S)
    (hpre : DropFormsPre rt S σ0 fs ns m0) (j : Nat) (g : Nat → BitVec 64) (st : MachineState)
    (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) (node j) (fact rt σ0 m0 fs ns j) g st (dRel σ0 ns)) :
    Next k rt S σ0 fs ns m0 j g st := by
  have hS : 80 ≤ S := by omega
  match j, hA with
  | 0, hA => exact f_step hp hpre hS hA
  | 1, hA => exact fo_step hp hpre hS hA
  | 2, hA => exact zc_step hp hfree hSr hpre hA
  | 3, hA => exact zr_step hp hpre hS hA
  | 4, hA => exact kl_step hp hpre hS hA
  | 5, hA => exact kn_step hp hpre hS hA
  | 6, hA => exact kf_step hp hfree hSr hpre hA
  | 7, hA => exact ka_step hp hpre hS hA
  | 8, hA => exact rd_step hp hpre hS hA
  | 9, hA => exact rx0_step hp hpre hS hA
  | 10, hA => exact rx1_step hp hpre hS hA
  | 11, hA => exact rx2_step hp hpre hS hA
  | 12, hA => exact rx3_step hp hpre hS hA
  | 13, hA => exact rx4_step hp hpre hS hA
  | 14, hA => exact rx5_step hp hpre hS hA
  | 15, hA => exact rx6_step hp hpre hS hA
  | 16, hA => exact rx7_step hp hpre hS hA
  | 17, hA => exact rt_step hp hpre hS hA
  | 18, hA => exact cl_step hp hpre hS hA
  | 19, hA => exact cc_step hp hfree hSr hpre hA
  | 20, hA => exact ca_step hp hpre hS hA
  | 21, hA => exact nr_step hp hpre hS hA
  | 22, hA => exact nx0_step hp hpre hS hA
  | 23, hA => exact nx1_step hp hpre hS hA
  | 24, hA => exact nx2_step hp hpre hS hA
  | 25, hA => exact nx3_step hp hpre hS hA
  | 26, hA => exact nx4_step hp hpre hS hA
  | 27, hA => exact nx5_step hp hpre hS hA
  | 28, hA => exact nx6_step hp hpre hS hA
  | 29, hA => exact nx7_step hp hpre hS hA
  | 30, hA => exact zd_step hp hpre hS hA
  | 31, hA => exact zx0_step hp hpre hS hA
  | 32, hA => exact zx1_step hp hpre hS hA
  | 33, hA => exact zx2_step hp hpre hS hA
  | 34, hA => exact zx3_step hp hpre hS hA
  | 35, hA => exact zx4_step hp hpre hS hA
  | 36, hA => exact zx5_step hp hpre hS hA
  | 37, hA => exact zx6_step hp hpre hS hA
  | 38, hA => exact zx7_step hp hpre hS hA
  | 39, hA => exact z_step hp hpre hS hA
  | 40, hA => exact zl_step hp hfree hSr hpre hA
  | 41, hA => exact za_step hp hpre hS hA
  | j + 42, hA => exact absurd hA.p (fact_past rt σ0 m0 fs ns (by omega) g st.data)

/-- **The loop**, from its head at the first form: every form's tree is freed. -/
theorem loop_done (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 80 ≤ S)
    (hpre : DropFormsPre rt S σ0 fs ns m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) f (PF rt σ0 m0 fs ns) g st (dRel σ0 ns)) :
    Eventually (step1 Host.exe) (Done k rt S σ0 ns m0) st :=
  Cfg.spec2 node (fun _ => Hp σ0 m0) (fact rt σ0 m0 fs ns) (μ ns)
    (fun j g st hA => cut_step hp hfree hSr hpre j g st hA) (j := 0) (g := g) hA

end

end

#guard_axioms loop_done

end ProverAsm.Bus.X64.LayoutOf.Tail.VecForms
