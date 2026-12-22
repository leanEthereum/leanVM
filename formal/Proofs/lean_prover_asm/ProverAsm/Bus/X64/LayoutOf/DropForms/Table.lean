module

public import ProverAsm.Bus.X64.LayoutOf.DropForms.Inv

/-!
# `drop_glue::<[Form]>`'s cuts as a table

`node j` the cut, `fact j` its facts, `μ` the measure each step decreases. A block per form, the
forms left (`len - i`, ghosts 4 and 20); in it, a block per entry the code has still to hand out
(ghost 23) and, below them all, the drop's end; in an entry's block the phases in the order the run
takes them (the lazy root's descent, the first leaf, the climb, the descent to the next leaf edge,
the key, its `free`), and in a phase the steps left: a descent's height left (`desc`), a climb's
height (`2^64` minus it), a path node's place on the path (`2^64` minus it).

`Next j g st`: from cut `j`, the run returns (`Done`) or reaches a cut of smaller measure.
-/

namespace ProverAsm.Bus.X64.LayoutOf.DropForms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame
open ProverAsm.Bus.X64.LayoutOf.DyingNext
open ProverAsm.Model.Layout.Verifier (FormRs)

set_option Elab.async false

@[expose] public section

/-- The cuts after the entry. -/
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
theorem node_zr : node 3 = zr := rfl

/-- The form `i`'s tree (a leaf with no keys if none). -/
def treeOf (ns : List (Option Node)) (i : Nat) : Node := ((ns[i]?).bind id).getD (.mk 0 [] [])

/-- A node's place on the path at the drop's end of the form `i`'s tree. -/
def endIdx (ns : List (Option Node)) (i : Nat) (a : BitVec 64) : Nat :=
  ((path (treeOf ns i) (count (treeOf ns i))).map Step.addr).idxOf a

/-- A descent's measure: `16` per step left, then the place in the loop by 8. -/
def desc (left ph : Nat) : Nat := 16 * left + ph

/-- A phase's block. -/
def phB : Nat := 2 ^ 70

/-- An entry's block. -/
def entB : Nat := 2 ^ 80

/-- A form's block. -/
def formB : Nat := 2 ^ 150

/-- A tree cut's measure: the form `i` (20), the entries left `e`, the phase. -/
def inTree (g : Nat → BitVec 64) (e ph : Nat) : Nat :=
  ((g 4).toNat - (g 20).toNat) * formB + e * entB + ph

/-- **The measure.** -/
def μ (ns : List (Option Node)) (j : Nat) (g : Nat → BitVec 64) (_ : MachineData) : Nat :=
  let e := (g 23).toNat + 1
  if j = 0 then ((g 4).toNat - (g 20).toNat) * formB + (formB - 1)
  else if j = 1 then ((g 4).toNat - (g 20).toNat) * formB + (formB - 2)
  else if j = 2 then inTree g 0 (phB + 1)
  else if j = 3 then ((g 4).toNat - (g 20).toNat) * formB + 0
  else if j = 4 ∨ j = 5 then inTree g e (2 * phB + 2)
  else if j = 6 then inTree g e (2 * phB + 1)
  else if j = 7 then inTree g e (2 * phB)
  else if j = 8 then inTree g e (7 * phB + desc ((g 22).toNat - (g 27).toNat) 9)
  else if j < 17 then inTree g e (7 * phB + desc ((g 29).toNat - (j - 9)) (8 - (j - 9)))
  else if j = 17 then inTree g e (6 * phB)
  else if j = 18 then inTree g e (4 * phB + 4 * (2 ^ 64 - (g 22).toNat))
  else if j = 19 then inTree g e (4 * phB + 4 * (2 ^ 64 - (g 22).toNat) + 2)
  else if j = 20 then inTree g e (4 * phB + 4 * (2 ^ 64 - (g 22).toNat) + 1)
  else if j = 21 then inTree g e (3 * phB + desc ((g 22).toNat - (g 27).toNat) 9)
  else if j < 30 then inTree g e (3 * phB + desc ((g 29).toNat - (j - 22)) (8 - (j - 22)))
  else if j = 30 then inTree g 0 (3 * phB + desc ((g 22).toNat - (g 27).toNat) 9)
  else if j < 39 then inTree g 0 (3 * phB + desc ((g 29).toNat - (j - 31)) (8 - (j - 31)))
  else if j = 39 then inTree g 0 (2 * phB + 4 * (2 ^ 64 - endIdx ns (g 20).toNat (g 19)) + 3)
  else if j = 40 then inTree g 0 (2 * phB + 4 * (2 ^ 64 - endIdx ns (g 20).toNat (g 19)) + 2)
  else inTree g 0 (2 * phB + 4 * (2 ^ 64 - endIdx ns (g 20).toNat (g 25)) + 3)

section
variable [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (fs : List FormRs)
  (ns : List (Option Node))

/-- The cuts' facts. -/
def fact (j : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  if j < 8 then
    [PF rt σ0 m0 fs ns, PFo rt σ0 m0 fs ns, PZc rt σ0 m0 fs ns, PZr rt σ0 m0 fs ns,
      PKey rt σ0 m0 fs ns true, PKey rt σ0 m0 fs ns false, PKf rt σ0 m0 fs ns,
      PKa rt σ0 m0 fs ns].getD j (PF rt σ0 m0 fs ns)
  else if j = 8 then PRd rt σ0 m0 fs ns
  else if j < 17 then PRx rt σ0 m0 fs ns (j - 9)
  else if j < 22 then
    [PRt rt σ0 m0 fs ns, PCl rt σ0 m0 fs ns, PCc rt σ0 m0 fs ns, PCa rt σ0 m0 fs ns,
      PNr rt σ0 m0 fs ns].getD (j - 17) (PRt rt σ0 m0 fs ns)
  else if j < 30 then PNx rt σ0 m0 fs ns (j - 22)
  else if j = 30 then PZd rt σ0 m0 fs ns
  else if j < 39 then PZx rt σ0 m0 fs ns (j - 31)
  else if j < 42 then
    [PZ rt σ0 m0 fs ns, PZl rt σ0 m0 fs ns, PZa rt σ0 m0 fs ns].getD (j - 39) (PZ rt σ0 m0 fs ns)
  else fun _ _ => False

/-- **A cut of the table**, by its node and facts. -/
theorem at_node [Host] {k : Nat} {S : Nat} {j : Nat} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hn : node j = c) (hf : fact rt σ0 m0 fs ns j = P)
    (h : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) c P g st) :
    At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) (node j) (fact rt σ0 m0 fs ns j) g st := by
  rw [hn, hf]; exact h

theorem fact_f : fact rt σ0 m0 fs ns 0 = PF rt σ0 m0 fs ns := rfl
theorem fact_fo : fact rt σ0 m0 fs ns 1 = PFo rt σ0 m0 fs ns := rfl
theorem fact_zr : fact rt σ0 m0 fs ns 3 = PZr rt σ0 m0 fs ns := rfl

/-- Past the table, no cut holds. -/
theorem fact_past {j : Nat} (hj : 42 ≤ j) (g : Nat → BitVec 64) (d : MachineData) :
    ¬fact rt σ0 m0 fs ns j g d := by
  unfold fact
  repeat rw [ite_eq_right (by omega)]
  exact id

end

/-- Where a run ends: the return with `DropFormsPost`. -/
def Done [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (ns : List (Option Node)) (m0 : MachineData)
    (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ DropFormsPost rt S σ0 ns m0 st.data

/-- **From cut `j`**, the run returns or reaches a cut of smaller measure. -/
def Next [Host] (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (fs : List FormRs)
    (ns : List (Option Node)) (m0 : MachineData) (j : Nat) (g : Nat → BitVec 64) (st : MachineState) :
    Prop :=
  Eventually (step1 Host.exe) (fun st' => Done rt S σ0 ns m0 st' ∨ ∃ j' g',
    At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) (node j') (fact rt σ0 m0 fs ns j') g' st' ∧
      μ ns j' g' st'.data < μ ns j g st.data) st

end

end ProverAsm.Bus.X64.LayoutOf.DropForms
