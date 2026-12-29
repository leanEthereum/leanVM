module

public import ProverAsm.Bus.X64.LayoutOf.Tail.TableDrop.VecForms.Cuts
public import ProverAsm.Bus.X64.LayoutOf.DropForms.Table

/-!
# `drop_glue::<Vec<Form>>`: the cuts of its loop as a table

`node j` is the cut `j`. Its facts `fact j` and the measure `μ` are those of `DropForms/Table.lean`.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.VecForms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame
open ProverAsm.Bus.X64.LayoutOf.DropForms (treeBlocks dRel MemL fact μ)
open ProverAsm.Model.Layout.Verifier (FormRs)

set_option Elab.async false

@[expose] public section

/-- The cuts of the loop. -/
def node (j : Nat) : Cut2 :=
  if j < 8 then [f, fo, zc, zr, kl, kn, kf, ka].getD j f
  else if j = 8 then rd
  else if j < 17 then rx (j - 9)
  else if j < 22 then [rt, cl, cc, ca, nr].getD (j - 17) rt
  else if j < 30 then nx (j - 22)
  else if j = 30 then zd
  else if j < 39 then zx (j - 31)
  else [z, zl, za].getD (j - 39) z

theorem node_f : node 0 = f := rfl
theorem node_fo : node 1 = fo := rfl
theorem node_zc : node 2 = zc := rfl
theorem node_zr : node 3 = zr := rfl
theorem node_kl : node 4 = kl := rfl
theorem node_kn : node 5 = kn := rfl
theorem node_kf : node 6 = kf := rfl
theorem node_ka : node 7 = ka := rfl
theorem node_rd : node 8 = rd := rfl
theorem node_rt : node 17 = rt := rfl
theorem node_cl : node 18 = cl := rfl
theorem node_cc : node 19 = cc := rfl
theorem node_ca : node 20 = ca := rfl
theorem node_nr : node 21 = nr := rfl
theorem node_zd : node 30 = zd := rfl
theorem node_z : node 39 = z := rfl
theorem node_zl : node 40 = zl := rfl
theorem node_za : node 41 = za := rfl

theorem node_rx {j : Nat} (hj : j < 8) : node (9 + j) = rx j := by
  unfold node
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem node_nx {j : Nat} (hj : j < 8) : node (22 + j) = nx j := by
  unfold node
  repeat rw [ite_eq_right (by omega)]
  rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem node_zx {j : Nat} (hj : j < 8) : node (31 + j) = zx j := by
  unfold node
  repeat rw [ite_eq_right (by omega)]
  rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]

section
variable [Host] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (fs : List FormRs) (ns : List (Option Node))

/-- **A cut of the table**, by its node and facts. -/
theorem at_node {k : Nat} {S : Nat} {j : Nat} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hn : node j = c) (hf : fact rt σ0 m0 fs ns j = P)
    (h : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) c P g st (dRel σ0 ns)) :
    At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) (node j) (fact rt σ0 m0 fs ns j) g st (dRel σ0 ns) := by
  rw [hn, hf]; exact h

end

/-- **The end of the loop**: every tree block is freed. -/
def Done [Host] (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (ns : List (Option Node)) (m0 : MachineData)
    (st : MachineState) : Prop :=
  ∃ g, At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) en (fun _ d ↦ MemL rt σ0 m0 ns [] d) g st (dRel σ0 ns)

/-- **From cut `j`**, the run gets to the loop's end or reaches a cut of smaller measure. -/
def Next [Host] (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (fs : List FormRs)
    (ns : List (Option Node)) (m0 : MachineData) (j : Nat) (g : Nat → BitVec 64) (st : MachineState) :
    Prop :=
  Eventually (step1 Host.exe) (fun st' => Done k rt S σ0 ns m0 st' ∨ ∃ j' g',
    At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) (node j') (fact rt σ0 m0 fs ns j') g' st' (dRel σ0 ns) ∧
      μ ns j' g' st'.data < μ ns j g st.data) st

end

end ProverAsm.Bus.X64.LayoutOf.Tail.VecForms
