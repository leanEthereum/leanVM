module

public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Start
public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Leaf
public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Climb
public import ProverAsm.Bus.X64.LayoutOf.DyingNext.End
public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Zf

/-!
# `dying_next`: the contract

`cut_step` takes each cut of the table (`node`, `fact`) to the return or a cut of smaller measure
`μ`; `dyingNext_spec` puts it after `entry_step` and closes the loop with `Cfg.spec2`.

No `#print axioms` guard here: the walks' checks are `heavy_decide`, so the default build adds a
`native_decide` axiom per check. Under `lake-build.py --kernel-checks` the theorem depends on
`propext`, `Classical.choice` and `Quot.sound` only.
-/

namespace ProverAsm.Bus.X64.LayoutOf.DyingNext

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Verifier.FieldEDyingNext

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {fr : Front} {m0 : MachineData}

/-- **Each cut of the table** reaches the return or a cut of smaller measure. -/
theorem cut_step (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 64 ≤ S)
    (hpre : DyingNextPre rt S σ0 fr m0) (j : Nat) (g : Nat → BitVec 64) (st : MachineState)
    (hA : At2 k m0 64 (Out σ0 S m0 fr.blocks) Hn (node j) (fact rt σ0 m0 fr j) g st) :
    Next k rt S σ0 fr m0 j g st := by
  have hS : 64 ≤ S := by omega
  match j, hA with
  | 0, hA => exact ed_step hp hpre hS hA
  | 1, hA => exact rt_step hp hpre hS hA
  | 2, hA => exact rd_step hp hpre hS hA
  | 3, hA => exact rx0_step hp hpre hS hA
  | 4, hA => exact rx1_step hp hpre hS hA
  | 5, hA => exact rx2_step hp hpre hS hA
  | 6, hA => exact rx3_step hp hpre hS hA
  | 7, hA => exact rx4_step hp hpre hS hA
  | 8, hA => exact rx5_step hp hpre hS hA
  | 9, hA => exact rx6_step hp hpre hS hA
  | 10, hA => exact rx7_step hp hpre hS hA
  | 11, hA => exact cl_step hp hpre hS hA
  | 12, hA => exact cc_step hp hfree hSr hpre hA
  | 13, hA => exact ca_step hp hpre hS hA
  | 14, hA => exact nr_step hp hpre hS hA
  | 15, hA => exact nx0_step hp hpre hS hA
  | 16, hA => exact nx1_step hp hpre hS hA
  | 17, hA => exact nx2_step hp hpre hS hA
  | 18, hA => exact nx3_step hp hpre hS hA
  | 19, hA => exact nx4_step hp hpre hS hA
  | 20, hA => exact nx5_step hp hpre hS hA
  | 21, hA => exact nx6_step hp hpre hS hA
  | 22, hA => exact nx7_step hp hpre hS hA
  | 23, hA => exact z_step hp hpre hS hA
  | 24, hA => exact zl_step hp hfree hSr hpre hA
  | 25, hA => exact za_step hp hpre hS hA
  | 26, hA => exact zc_step hp hfree hSr hpre hA
  | 27, hA => exact Eventually.mono (zf_step hp hpre hS hA) fun _ h => .inl h
  | 28, hA => exact zd_step hp hpre hS hA
  | 29, hA => exact zx0_step hp hpre hS hA
  | 30, hA => exact zx1_step hp hpre hS hA
  | 31, hA => exact zx2_step hp hpre hS hA
  | 32, hA => exact zx3_step hp hpre hS hA
  | 33, hA => exact zx4_step hp hpre hS hA
  | 34, hA => exact zx5_step hp hpre hS hA
  | 35, hA => exact zx6_step hp hpre hS hA
  | 36, hA => exact zx7_step hp hpre hS hA
  | j + 37, hA => exact absurd hA.p (fact_past rt σ0 m0 fr (by omega) g st.data)

/-- **`dying_next`'s contract**, with `free`'s. -/
theorem dyingNext_spec (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 64 ≤ S) :
    DyingNextSpec rt S := by
  intro σ0 fr m0 hpre
  have hS : 64 ≤ S := by omega
  have hl : Kraken.label! dyingNextLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  refine Eventually.bind (entry_step hp hpre hS) fun st h => ?_
  rcases h with hD | ⟨j, g, hA⟩
  · exact .done _ hD
  · exact Cfg.spec2 node (fun _ => Hn) (fact rt σ0 m0 fr) (μ fr)
      (fun j g st hA => cut_step hp hfree hSr hpre j g st hA) hA

end

end

end ProverAsm.Bus.X64.LayoutOf.DyingNext
