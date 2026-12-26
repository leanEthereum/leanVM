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

/-- The blocks of the measure fit: `2^64` entries' blocks and a phase below a form's. -/
theorem blocks_ok : 2 ^ 64 * entB + 8 * phB + 2 ≤ formB := by unfold entB phB formB; decide

/-- A phase is within an entry's block. -/
theorem phase_ok : 8 * phB ≤ entB := by unfold entB phB; decide

/-- A descent's measure is within a phase. -/
theorem desc_lt {x ph : Nat} (hx : x ≤ 2 ^ 64) (hph : ph ≤ 9) : desc x ph < phB := by
  have : desc x ph ≤ 16 * 2 ^ 64 + 9 := by unfold desc; omega
  exact Nat.lt_of_le_of_lt this (by unfold phB; decide)

/-- A climb's measure is within a phase. -/
theorem climb_lt (p : Nat) {q : Nat} (hq : q ≤ 3) : 4 * (2 ^ 64 - p) + q < phB := by
  have : 4 * (2 ^ 64 - p) + q ≤ 4 * 2 ^ 64 + 3 := by omega
  exact Nat.lt_of_le_of_lt this (by unfold phB; decide)

/-- A later phase of the same tree, form and entries left, is below. -/
theorem inTree_lt {g g' : Nat → BitVec 64} (h4 : g' 4 = g 4) (h20 : g' 20 = g 20) {e ph ph' : Nat}
    (hph : ph' < ph) : inTree g' e ph' < inTree g e ph := by
  unfold inTree; rw [h4, h20]; omega

/-- Fewer entries left in the same tree, the form the same, is below. -/
theorem inTree_lt_e {g g' : Nat → BitVec 64} (h4 : g' 4 = g 4) (h20 : g' 20 = g 20) {e e' ph ph' : Nat}
    (he : e' < e) (hph : ph' < entB) : inTree g' e' ph' < inTree g e ph := by
  have : e' * entB + entB ≤ e * entB := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ he
  unfold inTree
  rw [h4, h20]
  omega

/-- A phase `a` of the eight, its steps below `phB`, is within an entry's block. -/
theorem phase_lt {a q : Nat} (ha : a < 8) (hq : q < phB) : a * phB + q < entB := by
  have h1 := phase_ok
  have h2 : a * phB + phB ≤ 8 * phB := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ ha
  omega

/-- A climb's phase `a` is within an entry's block. -/
theorem climbs_lt {a p q : Nat} (ha : a < 8) (hq : q ≤ 3) : a * phB + 4 * (2 ^ 64 - p) + q < entB := by
  have := phase_lt ha (climb_lt p hq)
  omega

/-- **A tree cut's measure is below its form's root** (`fo`), at most `2^64` entries left. -/
theorem tree_lt_fo {g g' : Nat → BitVec 64} (h4 : g' 4 = g 4) (h20 : g' 20 = g 20) {e ph : Nat}
    (he : e ≤ 2 ^ 64) (hph : ph < 8 * phB) :
    inTree g' e ph < ((g 4).toNat - (g 20).toNat) * formB + (formB - 2) := by
  have h1 := Nat.mul_le_mul_right entB he
  have h2 := blocks_ok
  unfold inTree
  rw [h4, h20]
  omega

section
variable {ns : List (Option Node)} {g : Nat → BitVec 64} {d : MachineData}

theorem μ_zr : μ ns 3 g d = ((g 4).toNat - (g 20).toNat) * formB + 0 := by simp [μ]
theorem μ_fo : μ ns 1 g d = ((g 4).toNat - (g 20).toNat) * formB + (formB - 2) := by simp [μ]
theorem μ_zc : μ ns 2 g d = inTree g 0 (phB + 1) := by simp [μ]
theorem μ_kl : μ ns 4 g d = inTree g ((g 23).toNat + 1) (2 * phB + 2) := by simp [μ]
theorem μ_kn : μ ns 5 g d = inTree g ((g 23).toNat + 1) (2 * phB + 2) := by simp [μ]
theorem μ_kf : μ ns 6 g d = inTree g ((g 23).toNat + 1) (2 * phB + 1) := by simp [μ]
theorem μ_ka : μ ns 7 g d = inTree g ((g 23).toNat + 1) (2 * phB) := by simp [μ]
theorem μ_rd : μ ns 8 g d = inTree g ((g 23).toNat + 1) (7 * phB + desc ((g 22).toNat - (g 27).toNat) 9) := by
  simp [μ]
theorem μ_rt : μ ns 17 g d = inTree g ((g 23).toNat + 1) (6 * phB) := by simp [μ]
theorem μ_cl : μ ns 18 g d = inTree g ((g 23).toNat + 1) (4 * phB + 4 * (2 ^ 64 - (g 22).toNat)) := by
  simp [μ]
theorem μ_cc : μ ns 19 g d = inTree g ((g 23).toNat + 1) (4 * phB + 4 * (2 ^ 64 - (g 22).toNat) + 2) := by
  simp [μ]
theorem μ_ca : μ ns 20 g d = inTree g ((g 23).toNat + 1) (4 * phB + 4 * (2 ^ 64 - (g 22).toNat) + 1) := by
  simp [μ]
theorem μ_nr : μ ns 21 g d = inTree g ((g 23).toNat + 1) (3 * phB + desc ((g 22).toNat - (g 27).toNat) 9) := by
  simp [μ]
theorem μ_zd : μ ns 30 g d = inTree g 0 (3 * phB + desc ((g 22).toNat - (g 27).toNat) 9) := by simp [μ]
theorem μ_z : μ ns 39 g d = inTree g 0 (2 * phB + 4 * (2 ^ 64 - endIdx ns (g 20).toNat (g 19)) + 3) := by
  simp [μ]
theorem μ_zl : μ ns 40 g d = inTree g 0 (2 * phB + 4 * (2 ^ 64 - endIdx ns (g 20).toNat (g 19)) + 2) := by
  simp [μ]
theorem μ_za : μ ns 41 g d = inTree g 0 (2 * phB + 4 * (2 ^ 64 - endIdx ns (g 20).toNat (g 25)) + 3) := by
  simp [μ]

theorem μ_rx {j : Nat} (hj : j < 8) :
    μ ns (9 + j) g d = inTree g ((g 23).toNat + 1) (7 * phB + desc ((g 29).toNat - j) (8 - j)) := by
  unfold μ
  repeat rw [ite_eq_right (by omega)]
  rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem μ_nx {j : Nat} (hj : j < 8) :
    μ ns (22 + j) g d = inTree g ((g 23).toNat + 1) (3 * phB + desc ((g 29).toNat - j) (8 - j)) := by
  unfold μ
  repeat rw [ite_eq_right (by omega)]
  rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem μ_zx {j : Nat} (hj : j < 8) :
    μ ns (31 + j) g d = inTree g 0 (3 * phB + desc ((g 29).toNat - j) (8 - j)) := by
  unfold μ
  repeat rw [ite_eq_right (by omega)]
  rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]

end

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
    (h : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) c P g st (dRel σ0 ns)) :
    At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) (node j) (fact rt σ0 m0 fs ns j) g st (dRel σ0 ns) := by
  rw [hn, hf]; exact h

theorem fact_f : fact rt σ0 m0 fs ns 0 = PF rt σ0 m0 fs ns := rfl
theorem fact_fo : fact rt σ0 m0 fs ns 1 = PFo rt σ0 m0 fs ns := rfl
theorem fact_zc : fact rt σ0 m0 fs ns 2 = PZc rt σ0 m0 fs ns := rfl
theorem fact_zr : fact rt σ0 m0 fs ns 3 = PZr rt σ0 m0 fs ns := rfl
theorem fact_kl : fact rt σ0 m0 fs ns 4 = PKey rt σ0 m0 fs ns true := rfl
theorem fact_kn : fact rt σ0 m0 fs ns 5 = PKey rt σ0 m0 fs ns false := rfl
theorem fact_kf : fact rt σ0 m0 fs ns 6 = PKf rt σ0 m0 fs ns := rfl
theorem fact_ka : fact rt σ0 m0 fs ns 7 = PKa rt σ0 m0 fs ns := rfl
theorem fact_rd : fact rt σ0 m0 fs ns 8 = PRd rt σ0 m0 fs ns := rfl
theorem fact_rt : fact rt σ0 m0 fs ns 17 = PRt rt σ0 m0 fs ns := rfl
theorem fact_cl : fact rt σ0 m0 fs ns 18 = PCl rt σ0 m0 fs ns := rfl
theorem fact_cc : fact rt σ0 m0 fs ns 19 = PCc rt σ0 m0 fs ns := rfl
theorem fact_ca : fact rt σ0 m0 fs ns 20 = PCa rt σ0 m0 fs ns := rfl
theorem fact_nr : fact rt σ0 m0 fs ns 21 = PNr rt σ0 m0 fs ns := rfl
theorem fact_zd : fact rt σ0 m0 fs ns 30 = PZd rt σ0 m0 fs ns := rfl
theorem fact_z : fact rt σ0 m0 fs ns 39 = PZ rt σ0 m0 fs ns := rfl
theorem fact_zl : fact rt σ0 m0 fs ns 40 = PZl rt σ0 m0 fs ns := rfl
theorem fact_za : fact rt σ0 m0 fs ns 41 = PZa rt σ0 m0 fs ns := rfl

theorem fact_rx {j : Nat} (hj : j < 8) : fact rt σ0 m0 fs ns (9 + j) = PRx rt σ0 m0 fs ns j := by
  unfold fact
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem fact_nx {j : Nat} (hj : j < 8) : fact rt σ0 m0 fs ns (22 + j) = PNx rt σ0 m0 fs ns j := by
  unfold fact
  repeat rw [ite_eq_right (by omega)]
  rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem fact_zx {j : Nat} (hj : j < 8) : fact rt σ0 m0 fs ns (31 + j) = PZx rt σ0 m0 fs ns j := by
  unfold fact
  repeat rw [ite_eq_right (by omega)]
  rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]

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
    At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) (node j') (fact rt σ0 m0 fs ns j') g' st' (dRel σ0 ns) ∧
      μ ns j' g' st'.data < μ ns j g st.data) st

end

end ProverAsm.Bus.X64.LayoutOf.DropForms
