module

public import ProverAsm.Bus.X64.LayoutOf.DropForms.Forms
public import ProverAsm.Bus.X64.LayoutOf.DropForms.Fo
public import ProverAsm.Bus.X64.LayoutOf.DropForms.Root
public import ProverAsm.Bus.X64.LayoutOf.DropForms.ZRoot
public import ProverAsm.Bus.X64.LayoutOf.DropForms.Leaf
public import ProverAsm.Bus.X64.LayoutOf.DropForms.Climb
public import ProverAsm.Bus.X64.LayoutOf.DropForms.Down
public import ProverAsm.Bus.X64.LayoutOf.DropForms.End
public import ProverAsm.Heavy

/-!
# `drop_glue::<[Form]>`: the contract

`cut_step` takes each cut of the table (`node`, `fact`) to the return or a cut of smaller measure
`μ`; `dropForms_spec` puts it after `entry_step` and closes the loop with `Cfg.spec2`.
-/

namespace ProverAsm.Bus.X64.LayoutOf.DropForms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame
open ProverAsm.Model.Layout.Verifier (FormRs)
open ProverX64V3Clmul.Verifier.LayoutFormForm2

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

/-- **`drop_glue::<[Form]>`'s contract**, with `free`'s. -/
theorem dropForms_spec (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 80 ≤ S) :
    DropFormsSpec rt S := by
  intro σ0 fs ns m0 hpre
  have hS : 80 ≤ S := by omega
  have hl : Kraken.label! dropFormsLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  refine Eventually.bind (entry_step hp hpre hS) fun st h => ?_
  rcases h with hD | ⟨j, g, hA⟩
  · exact .done _ hD
  · exact Cfg.spec2 node (fun _ => Hp σ0 m0) (fact rt σ0 m0 fs ns) (μ ns)
      (fun j g st hA => cut_step hp hfree hSr hpre j g st hA) hA

end

end

#guard_axioms dropForms_spec

end ProverAsm.Bus.X64.LayoutOf.DropForms
