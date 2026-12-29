module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Table
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Climb
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.ClimbU
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Clone
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Copy
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Desc
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Front
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Hit
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.KeysSteps
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Kv
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.LeafFit
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.LeafHalf
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.LeafMove
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.LeafSplit
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.LeafUp
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.LeafVac
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.LeafWrite
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Mul
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.NewRoot
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.ParentCopy
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.ParentEdges
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.ParentFit
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.ParentKey
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.ParentLoop
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.ParentMid
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.ParentQuad
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.ParentRem
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.ParentSplit
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.ParentHalfLoop
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Root
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.RootSplit
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.RootWrite
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Search
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Start
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Update

/-!
# `Form::add_scaled`: the contract

`cut_step` takes each cut of the table (`node`, `fact`) to the end (`Done`) or a cut of smaller measure
`μT`; `add_scaled_spec` puts it after `entry_step` and closes the loop with `Cfg.spec2`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.AddScaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.FormAddScaled

set_option Elab.async false

/-- Takes a step's end, `Done`, a stop entry, or cuts of smaller measure joined by `∨` and `∃`, to `Next`'s. -/
syntax "next_cut" : tactic

macro_rules
  | `(tactic| next_cut) => `(tactic| first
    | exact fun h => Or.inl h
    | exact fun h => Or.inl (Or.inr h)
    | exact fun h => to_next h.2 (by decide +kernel) (by decide +kernel) rfl
        (fun hp => by first | exact hp | exact ⟨_, hp⟩) h.1
    | (refine or_imp_of ?_ ?_ <;> next_cut)
    | (refine exists_imp_of fun _ => ?_; next_cut))

@[expose] public section

/-- The table's length. -/
theorem posL_length : posL.length = 119 := rfl

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData}

/-- **The cuts at places 0 to 29**, as `cut_step`. -/
theorem cut_step_a (hp : Placed code k) (hmal : MallocSpec rt Sr) (hcpy : MemcpySpec Sr)
    (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : addScaledStack Sr ≤ S)
    (j : Nat) (hj : 0 ≤ j ∧ j < 30) (g' : Nat → BitVec 64) (st : MachineState)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (node j) (fact rt S σ0 m0 f g tf tg j) g' st
        (rtRel σ0.own)) :
    Next k rt S σ0 f g tf tg m0 j g' st := by
  have hS3 : 368 ≤ S := by unfold addScaledStack at hS; omega
  unfold Next
  match j, hj, hA with
  | 0, _, hA =>
    have hA := at_pos (q := .o0) (by decide +kernel) (by decide +kernel) hA
    exact (o0_step hp hpre hS hA).mono fun _ => by next_cut
  | 1, _, hA =>
    have hA := at_pos (q := .o1) (by decide +kernel) (by decide +kernel) hA
    exact (o1_step hp hpre hS hA).mono fun _ => by next_cut
  | 2, _, hA =>
    have hA := at_pos (q := .ld) (by decide +kernel) (by decide +kernel) hA
    exact (ld_step hp hpre hS hA).mono fun _ => by next_cut
  | 3, _, hA =>
    have hA := at_pos (q := (.lx 0)) (by decide +kernel) (by decide +kernel) hA
    exact (lx0_step hp hpre hS hA).mono fun _ => by next_cut
  | 4, _, hA =>
    have hA := at_pos (q := (.lx 1)) (by decide +kernel) (by decide +kernel) hA
    exact (lx1_step hp hpre hS hA).mono fun _ => by next_cut
  | 5, _, hA =>
    have hA := at_pos (q := (.lx 2)) (by decide +kernel) (by decide +kernel) hA
    exact (lx2_step hp hpre hS hA).mono fun _ => by next_cut
  | 6, _, hA =>
    have hA := at_pos (q := (.lx 3)) (by decide +kernel) (by decide +kernel) hA
    exact (lx3_step hp hpre hS hA).mono fun _ => by next_cut
  | 7, _, hA =>
    have hA := at_pos (q := (.lx 4)) (by decide +kernel) (by decide +kernel) hA
    exact (lx4_step hp hpre hS hA).mono fun _ => by next_cut
  | 8, _, hA =>
    have hA := at_pos (q := (.lx 5)) (by decide +kernel) (by decide +kernel) hA
    exact (lx5_step hp hpre hS hA).mono fun _ => by next_cut
  | 9, _, hA =>
    have hA := at_pos (q := (.lx 6)) (by decide +kernel) (by decide +kernel) hA
    exact (lx6_step hp hpre hS hA).mono fun _ => by next_cut
  | 10, _, hA =>
    have hA := at_pos (q := (.lx 7)) (by decide +kernel) (by decide +kernel) hA
    exact (lx7_step hp hpre hS hA).mono fun _ => by next_cut
  | 11, _, hA =>
    have hA := at_pos (q := .lt) (by decide +kernel) (by decide +kernel) hA
    exact (lt_step hp hpre hS hA).mono fun _ => by next_cut
  | 12, _, hA =>
    have hA := at_pos (q := .ac) (by decide +kernel) (by decide +kernel) hA
    exact (ac_step hp hpre hS hA).mono fun _ => by next_cut
  | 13, _, hA =>
    have hA := at_pos (q := .ed) (by decide +kernel) (by decide +kernel) hA
    exact (ed_step hp hpre hS hA).mono fun _ => by next_cut
  | 14, _, hA =>
    have hA := at_pos (q := (.ex 0)) (by decide +kernel) (by decide +kernel) hA
    exact (ex0_step hp hpre hS hA).mono fun _ => by next_cut
  | 15, _, hA =>
    have hA := at_pos (q := (.ex 1)) (by decide +kernel) (by decide +kernel) hA
    exact (ex1_step hp hpre hS hA).mono fun _ => by next_cut
  | 16, _, hA =>
    have hA := at_pos (q := (.ex 2)) (by decide +kernel) (by decide +kernel) hA
    exact (ex2_step hp hpre hS hA).mono fun _ => by next_cut
  | 17, _, hA =>
    have hA := at_pos (q := (.ex 3)) (by decide +kernel) (by decide +kernel) hA
    exact (ex3_step hp hpre hS hA).mono fun _ => by next_cut
  | 18, _, hA =>
    have hA := at_pos (q := (.ex 4)) (by decide +kernel) (by decide +kernel) hA
    exact (ex4_step hp hpre hS hA).mono fun _ => by next_cut
  | 19, _, hA =>
    have hA := at_pos (q := (.ex 5)) (by decide +kernel) (by decide +kernel) hA
    exact (ex5_step hp hpre hS hA).mono fun _ => by next_cut
  | 20, _, hA =>
    have hA := at_pos (q := (.ex 6)) (by decide +kernel) (by decide +kernel) hA
    exact (ex6_step hp hpre hS hA).mono fun _ => by next_cut
  | 21, _, hA =>
    have hA := at_pos (q := (.ex 7)) (by decide +kernel) (by decide +kernel) hA
    exact (ex7_step hp hpre hS hA).mono fun _ => by next_cut
  | 22, _, hA =>
    have hA := at_pos (q := .kv) (by decide +kernel) (by decide +kernel) hA
    exact (kv_step hp hmal hS hpre hA).mono fun _ => by next_cut
  | 23, _, hA =>
    have hA := at_pos (q := .kc1) (by decide +kernel) (by decide +kernel) hA
    exact (kc1_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 24, _, hA =>
    have hA := at_pos (q := .kc2) (by decide +kernel) (by decide +kernel) hA
    exact (kc2_step hp hcpy hS hpre hA).mono fun _ => by next_cut
  | 25, _, hA =>
    have hA := at_pos (q := .kc3) (by decide +kernel) (by decide +kernel) hA
    exact (kc3_step hp hmal hS hpre hA).mono fun _ => by next_cut
  | 26, _, hA =>
    have hA := at_pos (q := .k0) (by decide +kernel) (by decide +kernel) hA
    exact (k0_step hp hmal hS hpre hA).mono fun _ => by next_cut
  | 27, _, hA =>
    have hA := at_pos (q := .er) (by decide +kernel) (by decide +kernel) hA
    exact (er_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 28, _, hA =>
    have hA := at_pos (q := .er2) (by decide +kernel) (by decide +kernel) hA
    exact (er2_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 29, _, hA =>
    have hA := at_pos (q := .sn) (by decide +kernel) (by decide +kernel) hA
    exact (sn_step hp hA).mono fun _ => by next_cut
  | j + 30, hj, _ => exact absurd hj.2 (by omega)

/-- **The cuts at places 30 to 59**, as `cut_step`. -/
theorem cut_step_b (hp : Placed code k) (hmm : MemmoveSpec Sr) (hfree : FreeSpec rt Sr)
    (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : addScaledStack Sr ≤ S)
    (j : Nat) (hj : 30 ≤ j ∧ j < 60) (g' : Nat → BitVec 64) (st : MachineState)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (node j) (fact rt S σ0 m0 f g tf tg j) g' st
        (rtRel σ0.own)) :
    Next k rt S σ0 f g tf tg m0 j g' st := by
  have hS3 : 368 ≤ S := by unfold addScaledStack at hS; omega
  unfold Next
  obtain ⟨i, rfl⟩ : ∃ i, j = 30 + i := ⟨j - 30, by omega⟩
  match i, hj, hA with
  | 0, _, hA =>
    have hA := at_pos (q := (.sk 0)) (by decide +kernel) (by decide +kernel) hA
    exact (sk0_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 1, _, hA =>
    have hA := at_pos (q := (.sk 1)) (by decide +kernel) (by decide +kernel) hA
    exact (sk1_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 2, _, hA =>
    have hA := at_pos (q := (.sk 2)) (by decide +kernel) (by decide +kernel) hA
    exact (sk2_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 3, _, hA =>
    have hA := at_pos (q := (.sk 3)) (by decide +kernel) (by decide +kernel) hA
    exact (sk3_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 4, _, hA =>
    have hA := at_pos (q := (.sk 4)) (by decide +kernel) (by decide +kernel) hA
    exact (sk4_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 5, _, hA =>
    have hA := at_pos (q := (.sk 5)) (by decide +kernel) (by decide +kernel) hA
    exact (sk5_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 6, _, hA =>
    have hA := at_pos (q := (.sk 6)) (by decide +kernel) (by decide +kernel) hA
    exact (sk6_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 7, _, hA =>
    have hA := at_pos (q := (.sk 7)) (by decide +kernel) (by decide +kernel) hA
    exact (sk7_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 8, _, hA =>
    have hA := at_pos (q := (.sk 8)) (by decide +kernel) (by decide +kernel) hA
    exact (sk8_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 9, _, hA =>
    have hA := at_pos (q := (.sk 9)) (by decide +kernel) (by decide +kernel) hA
    exact (sk9_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 10, _, hA =>
    have hA := at_pos (q := (.sk 10)) (by decide +kernel) (by decide +kernel) hA
    exact (sk10_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 11, _, hA =>
    have hA := at_pos (q := (.sk 11)) (by decide +kernel) (by decide +kernel) hA
    exact (sk11_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 12, _, hA =>
    have hA := at_pos (q := (.sk 12)) (by decide +kernel) (by decide +kernel) hA
    exact absurd (show PSk rt σ0 m0 f g tf tg 12 g' st.data from hA.p) no_sk12
  | 13, _, hA =>
    have hA := at_pos (q := (.sw 0)) (by decide +kernel) (by decide +kernel) hA
    exact (sw0_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 14, _, hA =>
    have hA := at_pos (q := (.sw 1)) (by decide +kernel) (by decide +kernel) hA
    exact (sw1_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 15, _, hA =>
    have hA := at_pos (q := (.sw 2)) (by decide +kernel) (by decide +kernel) hA
    exact (sw2_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 16, _, hA =>
    have hA := at_pos (q := (.sw 3)) (by decide +kernel) (by decide +kernel) hA
    exact (sw3_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 17, _, hA =>
    have hA := at_pos (q := (.sw 4)) (by decide +kernel) (by decide +kernel) hA
    exact (sw4_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 18, _, hA =>
    have hA := at_pos (q := (.sw 5)) (by decide +kernel) (by decide +kernel) hA
    exact (sw5_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 19, _, hA =>
    have hA := at_pos (q := (.sw 6)) (by decide +kernel) (by decide +kernel) hA
    exact (sw6_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 20, _, hA =>
    have hA := at_pos (q := (.sw 7)) (by decide +kernel) (by decide +kernel) hA
    exact (sw7_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 21, _, hA =>
    have hA := at_pos (q := (.sw 8)) (by decide +kernel) (by decide +kernel) hA
    exact (sw8_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 22, _, hA =>
    have hA := at_pos (q := (.sw 9)) (by decide +kernel) (by decide +kernel) hA
    exact (sw9_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 23, _, hA =>
    have hA := at_pos (q := (.sw 10)) (by decide +kernel) (by decide +kernel) hA
    exact (sw10_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 24, _, hA =>
    have hA := at_pos (q := (.sw 11)) (by decide +kernel) (by decide +kernel) hA
    exact absurd (show PSw rt σ0 m0 f g tf tg 11 g' st.data from hA.p) no_sw11
  | 25, _, hA =>
    have hA := at_pos (q := .sd) (by decide +kernel) (by decide +kernel) hA
    exact (sd_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 26, _, hA =>
    have hA := at_pos (q := .fd) (by decide +kernel) (by decide +kernel) hA
    exact (fd_step hp hfree hS hpre hA).mono fun _ => by next_cut
  | 27, _, hA =>
    have hA := at_pos (q := .ff) (by decide +kernel) (by decide +kernel) hA
    exact (ff_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 28, _, hA =>
    have hA := at_pos (q := .vac) (by decide +kernel) (by decide +kernel) hA
    exact (vac_step hp hmm hS hpre hA).mono fun _ => by next_cut
  | 29, _, hA =>
    have hA := at_pos (q := .lf1) (by decide +kernel) (by decide +kernel) hA
    exact (lf1_step hp hmm hS hpre hA).mono fun _ => by next_cut
  | i + 30, hj, _ => exact absurd hj.2 (by omega)

/-- **The cuts at places 60 to 89**, as `cut_step`. -/
theorem cut_step_c (hp : Placed code k) (hmal : MallocSpec rt Sr) (hcpy : MemcpySpec Sr) (hmm : MemmoveSpec Sr)
    (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : addScaledStack Sr ≤ S)
    (j : Nat) (hj : 60 ≤ j ∧ j < 90) (g' : Nat → BitVec 64) (st : MachineState)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (node j) (fact rt S σ0 m0 f g tf tg j) g' st
        (rtRel σ0.own)) :
    Next k rt S σ0 f g tf tg m0 j g' st := by
  have hS3 : 368 ≤ S := by unfold addScaledStack at hS; omega
  unfold Next
  obtain ⟨i, rfl⟩ : ∃ i, j = 60 + i := ⟨j - 60, by omega⟩
  match i, hj, hA with
  | 0, _, hA =>
    have hA := at_pos (q := .lf2) (by decide +kernel) (by decide +kernel) hA
    exact (lf2_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 1, _, hA =>
    have hA := at_pos (q := .lw) (by decide +kernel) (by decide +kernel) hA
    exact (lw_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 2, _, hA =>
    have hA := at_pos (q := (.ls 0)) (by decide +kernel) (by decide +kernel) hA
    exact (ls0_step hp hmal hS hpre hA).mono fun _ => by next_cut
  | 3, _, hA =>
    have hA := at_pos (q := (.ls 1)) (by decide +kernel) (by decide +kernel) hA
    exact (ls1_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 4, _, hA =>
    have hA := at_pos (q := (.ls 2)) (by decide +kernel) (by decide +kernel) hA
    exact (ls2_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 5, _, hA =>
    have hA := at_pos (q := (.ls 3)) (by decide +kernel) (by decide +kernel) hA
    exact (ls3_step hp hcpy hS hpre hA).mono fun _ => by next_cut
  | 6, _, hA =>
    have hA := at_pos (q := (.ls 4)) (by decide +kernel) (by decide +kernel) hA
    exact (ls4_step hp hcpy hS hpre hA).mono fun _ => by next_cut
  | 7, _, hA =>
    have hA := at_pos (q := (.ls 5)) (by decide +kernel) (by decide +kernel) hA
    exact (ls5_step hp hmm hS hpre hA).mono fun _ => by next_cut
  | 8, _, hA =>
    have hA := at_pos (q := (.ls 6)) (by decide +kernel) (by decide +kernel) hA
    exact (ls6_step hp hmm hS hpre hA).mono fun _ => by next_cut
  | 9, _, hA =>
    have hA := at_pos (q := (.ls 7)) (by decide +kernel) (by decide +kernel) hA
    exact (ls7_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 10, _, hA =>
    have hA := at_pos (q := (.ls 8)) (by decide +kernel) (by decide +kernel) hA
    exact (ls8_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 11, _, hA =>
    have hA := at_pos (q := .u) (by decide +kernel) (by decide +kernel) hA
    exact (u_step hp hmal hS hpre hA).mono fun _ => by next_cut
  | 12, _, hA =>
    have hA := at_pos (q := (.uf 0)) (by decide +kernel) (by decide +kernel) hA
    exact (uf0_step hp hmm hS hpre hA).mono fun _ => by next_cut
  | 13, _, hA =>
    have hA := at_pos (q := (.uf 1)) (by decide +kernel) (by decide +kernel) hA
    exact (uf1_step hp hmm hS hpre hA).mono fun _ => by next_cut
  | 14, _, hA =>
    have hA := at_pos (q := (.uf 2)) (by decide +kernel) (by decide +kernel) hA
    exact (uf2_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 15, _, hA =>
    have hA := at_pos (q := (.uf 3)) (by decide +kernel) (by decide +kernel) hA
    exact (uf3_step hp hmm hS hpre hA).mono fun _ => by next_cut
  | 16, _, hA =>
    have hA := at_pos (q := (.uf 4)) (by decide +kernel) (by decide +kernel) hA
    exact (uf4_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 17, _, hA =>
    have hA := at_pos (q := (.uf 5)) (by decide +kernel) (by decide +kernel) hA
    exact (uf5_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 18, _, hA =>
    have hA := at_pos (q := .uh0) (by decide +kernel) (by decide +kernel) hA
    exact (uh0_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 19, _, hA =>
    have hA := at_pos (q := .uh1) (by decide +kernel) (by decide +kernel) hA
    exact (uh1_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 20, _, hA =>
    have hA := at_pos (q := .uq0) (by decide +kernel) (by decide +kernel) hA
    exact (uq0_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 21, _, hA =>
    have hA := at_pos (q := (.uq 0)) (by decide +kernel) (by decide +kernel) hA
    exact (uq0'_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 22, _, hA =>
    have hA := at_pos (q := (.uq 1)) (by decide +kernel) (by decide +kernel) hA
    exact (uq1_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 23, _, hA =>
    have hA := at_pos (q := (.uq 2)) (by decide +kernel) (by decide +kernel) hA
    exact (uq2_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 24, _, hA =>
    have hA := at_pos (q := .uq4) (by decide +kernel) (by decide +kernel) hA
    exact (uq4_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 25, _, hA =>
    have hA := at_pos (q := (.us 1)) (by decide +kernel) (by decide +kernel) hA
    exact (us1_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 26, _, hA =>
    have hA := at_pos (q := (.us 2)) (by decide +kernel) (by decide +kernel) hA
    exact (us2_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 27, _, hA =>
    have hA := at_pos (q := (.us 3)) (by decide +kernel) (by decide +kernel) hA
    exact (us3_step hp hcpy hS hpre hA).mono fun _ => by next_cut
  | 28, _, hA =>
    have hA := at_pos (q := (.us 4)) (by decide +kernel) (by decide +kernel) hA
    exact (us4_step hp hcpy hS hpre hA).mono fun _ => by next_cut
  | 29, _, hA =>
    have hA := at_pos (q := (.us 5)) (by decide +kernel) (by decide +kernel) hA
    exact (us5_step hp hpre hS3 hA).mono fun _ => by next_cut
  | i + 30, hj, _ => exact absurd hj.2 (by omega)

/-- **The cuts at places 90 to 118**, as `cut_step`. -/
theorem cut_step_d (hp : Placed code k) (hmal : MallocSpec rt Sr) (hcpy : MemcpySpec Sr) (hmm : MemmoveSpec Sr)
    (hmul : EMulSpec Sr) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : addScaledStack Sr ≤ S)
    (j : Nat) (hj : 90 ≤ j ∧ j < 119) (g' : Nat → BitVec 64) (st : MachineState)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (node j) (fact rt S σ0 m0 f g tf tg j) g' st
        (rtRel σ0.own)) :
    Next k rt S σ0 f g tf tg m0 j g' st := by
  have hS3 : 368 ≤ S := by unfold addScaledStack at hS; omega
  unfold Next
  obtain ⟨i, rfl⟩ : ∃ i, j = 90 + i := ⟨j - 90, by omega⟩
  match i, hj, hA with
  | 0, _, hA =>
    have hA := at_pos (q := (.us 6)) (by decide +kernel) (by decide +kernel) hA
    exact (us6_step hp hA).mono fun _ => by next_cut
  | 1, _, hA =>
    have hA := at_pos (q := (.us 7)) (by decide +kernel) (by decide +kernel) hA
    exact (us7_step hp hcpy hS hpre hA).mono fun _ => by next_cut
  | 2, _, hA =>
    have hA := at_pos (q := (.us 8)) (by decide +kernel) (by decide +kernel) hA
    exact (us8_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 3, _, hA =>
    have hA := at_pos (q := .un0) (by decide +kernel) (by decide +kernel) hA
    exact (un0_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 4, _, hA =>
    have hA := at_pos (q := (.un 0)) (by decide +kernel) (by decide +kernel) hA
    exact (unj0_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 5, _, hA =>
    have hA := at_pos (q := (.un 1)) (by decide +kernel) (by decide +kernel) hA
    exact (unj1_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 6, _, hA =>
    have hA := at_pos (q := (.un 2)) (by decide +kernel) (by decide +kernel) hA
    exact (unj2_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 7, _, hA =>
    have hA := at_pos (q := .un4) (by decide +kernel) (by decide +kernel) hA
    exact (un4_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 8, _, hA =>
    have hA := at_pos (q := .un5) (by decide +kernel) (by decide +kernel) hA
    obtain ⟨J, hJ⟩ := hA.p
    exact (un5_step hp hpre hS3 (J := J) (at_facts hA hJ)).mono fun _ => by next_cut
  | 9, _, hA =>
    have hA := at_pos (q := .un6) (by decide +kernel) (by decide +kernel) hA
    obtain ⟨J, hJ⟩ := hA.p
    exact (un6_step hp hmm hS hpre (J := J) (at_facts hA hJ)).mono fun _ => by next_cut
  | 10, _, hA =>
    have hA := at_pos (q := (.ui 0)) (by decide +kernel) (by decide +kernel) hA
    exact (ui0_step hp hmm hS hpre hA).mono fun _ => by next_cut
  | 11, _, hA =>
    have hA := at_pos (q := (.ui 1)) (by decide +kernel) (by decide +kernel) hA
    exact (ui1_step hp hmm hS hpre hA).mono fun _ => by next_cut
  | 12, _, hA =>
    have hA := at_pos (q := (.ui 2)) (by decide +kernel) (by decide +kernel) hA
    exact (ui2_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 13, _, hA =>
    have hA := at_pos (q := (.ui 3)) (by decide +kernel) (by decide +kernel) hA
    exact (ui3_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 14, _, hA =>
    have hA := at_pos (q := (.ui 4)) (by decide +kernel) (by decide +kernel) hA
    exact (ui4_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 15, _, hA =>
    have hA := at_pos (q := .uj0) (by decide +kernel) (by decide +kernel) hA
    exact (uj0_step hp hpre hS3
      (at_facts (P' := PSp rt S σ0 m0 f g tf tg true (CHLink ((g' 150).toNat + (g' 121).toNat) EJ0)) hA hA.p)).mono
      fun _ => by next_cut
  | 16, _, hA =>
    have hA := at_pos (q := .uj1) (by decide +kernel) (by decide +kernel) hA
    exact (uj1_step hp hpre hS3
      (at_facts (P' := PSp rt S σ0 m0 f g tf tg true (CHLink ((g' 150).toNat + (g' 121).toNat) EJ1)) hA hA.p)).mono
      fun _ => by next_cut
  | 17, _, hA =>
    have hA := at_pos (q := .uk0) (by decide +kernel) (by decide +kernel) hA
    exact (uk0_step hp hpre hS3
      (at_facts (P' := PSp rt S σ0 m0 f g tf tg true (CHLink (g' 150).toNat EQd)) hA hA.p)).mono
      fun _ => by next_cut
  | 18, _, hA =>
    have hA := at_pos (q := (.uk 0)) (by decide +kernel) (by decide +kernel) hA
    exact (uk0'_step hp hpre hS3
      (at_facts (P' := PSp rt S σ0 m0 f g tf tg true (CHLink ((g' 150).toNat + 0) (EQm 0))) hA hA.p)).mono
      fun _ => by next_cut
  | 19, _, hA =>
    have hA := at_pos (q := (.uk 1)) (by decide +kernel) (by decide +kernel) hA
    exact (uk1_step hp hpre hS3
      (at_facts (P' := PSp rt S σ0 m0 f g tf tg true (CHLink ((g' 150).toNat + 1) (EQm 1))) hA hA.p)).mono
      fun _ => by next_cut
  | 20, _, hA =>
    have hA := at_pos (q := (.uk 2)) (by decide +kernel) (by decide +kernel) hA
    exact (uk2_step hp hpre hS3
      (at_facts (P' := PSp rt S σ0 m0 f g tf tg true (CHLink ((g' 150).toNat + 2) (EQm 2))) hA hA.p)).mono
      fun _ => by next_cut
  | 21, _, hA =>
    have hA := at_pos (q := .uk4) (by decide +kernel) (by decide +kernel) hA
    exact (uk4_step hp hpre hS3
      (at_facts (P' := PSp rt S σ0 m0 f g tf tg true (CHLink ((g' 150).toNat + 3) (EQm 3))) hA hA.p)).mono
      fun _ => by next_cut
  | 22, _, hA =>
    have hA := at_pos (q := (.rp 0)) (by decide +kernel) (by decide +kernel) hA
    exact (rp0_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 23, _, hA =>
    have hA := at_pos (q := (.rp 1)) (by decide +kernel) (by decide +kernel) hA
    exact (rp1_step hp hmal hS hpre hA).mono fun _ => by next_cut
  | 24, _, hA =>
    have hA := at_pos (q := (.rp 2)) (by decide +kernel) (by decide +kernel) hA
    exact (rp2_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 25, _, hA =>
    have hA := at_pos (q := (.rp 3)) (by decide +kernel) (by decide +kernel) hA
    exact (rp3_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 26, _, hA =>
    have hA := at_pos (q := (.rp 4)) (by decide +kernel) (by decide +kernel) hA
    exact (rp4_step hp hpre hS3 hA).mono fun _ => by next_cut
  | 27, _, hA =>
    have hA := at_pos (q := .v) (by decide +kernel) (by decide +kernel) hA
    exact (v_step hp hmul hS hpre hA).mono fun _ => by next_cut
  | 28, _, hA =>
    have hA := at_pos (q := .v2) (by decide +kernel) (by decide +kernel) hA
    exact (v2_step hp hpre hS hA).mono fun _ => by next_cut
  | i + 29, hj, _ => exact absurd hj.2 (by omega)

/-- **Each cut of the table** reaches the end or a cut of smaller measure. -/
theorem cut_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hcpy : MemcpySpec Sr) (hmm : MemmoveSpec Sr)
    (hfree : FreeSpec rt Sr) (hmul : EMulSpec Sr) (hpre : AddScaledPre rt S σ0 f g tf tg m0)
    (hS : addScaledStack Sr ≤ S)
    (j : Nat) (g' : Nat → BitVec 64) (st : MachineState)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) (node j) (fact rt S σ0 m0 f g tf tg j) g' st
        (rtRel σ0.own)) :
    Next k rt S σ0 f g tf tg m0 j g' st := by
  by_cases h1 : j < 30
  · exact cut_step_a hp hmal hcpy hpre hS j ⟨Nat.zero_le _, h1⟩ g' st hA
  by_cases h2 : j < 60
  · exact cut_step_b hp hmm hfree hpre hS j ⟨by omega, h2⟩ g' st hA
  by_cases h3 : j < 90
  · exact cut_step_c hp hmal hcpy hmm hpre hS j ⟨by omega, h3⟩ g' st hA
  by_cases h4 : j < 119
  · exact cut_step_d hp hmal hcpy hmm hmul hpre hS j ⟨by omega, h4⟩ g' st hA
  exact absurd hA.p (fact_past rt S σ0 m0 f g tf tg (by rw [posL_length]; omega) g' st.data)

/-- **`Form::add_scaled`'s contract**, with `malloc`'s, `memcpy`'s, `memmove`'s, `free`'s and `E`'s product's. -/
theorem add_scaled_spec (hp : Placed code k) (hmal : MallocSpec rt Sr) (hcpy : MemcpySpec Sr)
    (hmm : MemmoveSpec Sr) (hfree : FreeSpec rt Sr) (hmul : EMulSpec Sr) : AddScaledSpec rt Sr := by
  intro S σ0 f g tf tg hS m0 hpre
  have hl : Kraken.label! addScaledLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  refine Eventually.bind (entry_step hp hpre hS) fun st h => ?_
  rcases h with hD | ⟨g', hA⟩
  · exact .done _ hD
  · exact Cfg.spec2 node (fun _ => Hp σ0 m0) (fact rt S σ0 m0 f g tf tg) μT
      (fun j g' st hA => cut_step hp hmal hcpy hmm hfree hmul hpre hS j g' st hA) (j := 0) hA

end

end

#guard_axioms add_scaled_spec

end ProverAsm.Bus.X64.LayoutTables.AddScaled
