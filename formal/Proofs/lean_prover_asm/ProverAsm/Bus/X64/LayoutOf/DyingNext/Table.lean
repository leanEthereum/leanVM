module

public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Ret

/-!
# `dying_next`'s cuts as a table

`node j` the cut, `fact j` its facts, `μ` the measure each step decreases: a block per phase, in
the order the run takes them (the lazy root's descent, the front edge, the climb, the descent to the
next leaf edge; at the end the lazy root's descent, the climb that frees the path, the result), and
within a block the steps left: a descent's height left (`desc`), a climb's node's place on the path
(`2^64` minus it).

`Next j g st`: from cut `j`, the run returns (`Done`) or reaches a cut of smaller measure.
-/

@[expose] public section

namespace ProverAsm.Bus.X64.LayoutOf.DyingNext

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables (Node)

/-- The tree, its height and the entries consumed, of a front that is not taken. -/
def treeOf : Front → Node × Nat × Nat
  | .taken => (.mk 0 [] [], 0, 0)
  | .root n h => (n, h, 0)
  | .edge n h k => (n, h, k)

theorem treeOf_sit {fr : Front} {n : Node} {h k : Nat} (hs : Sit fr n h k) : treeOf fr = (n, h, k) := by
  rcases hs with rfl | ⟨rfl, rfl⟩ <;> rfl

/-- A node's place on the front's path. -/
def pathIdx (fr : Front) (a : BitVec 64) : Nat :=
  ((path (treeOf fr).1 (treeOf fr).2.2).map Step.addr).idxOf a

/-- The cuts after the entry. -/
def node (j : Nat) : Cut2 :=
  if j < 3 then [ed, rt, rd].getD j ed
  else if j < 11 then rx (j - 3)
  else if j < 15 then [cl, cc, ca, nr].getD (j - 11) cl
  else if j < 23 then nx (j - 15)
  else if j < 29 then [z, zl, za, zc, zf, zd].getD (j - 23) z
  else if j < 37 then zx (j - 29)
  else zf

/-- A descent's measure: `16` per step left, then the place in the loop by 8. -/
def desc (left ph : Nat) : Nat := 16 * left + ph

/-- One block of the measure. -/
def blk : Nat := 2 ^ 200

theorem blk_pos : 0 < blk := by unfold blk; decide

/-- A later block is below an earlier one. -/
theorem block_lt {a b x y : Nat} (hab : a < b) (hx : x < blk) : a * blk + x < b * blk + y := by
  have : (a + 1) * blk ≤ b * blk := Nat.mul_le_mul_right _ hab
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

/-- **The measure.** -/
def μ (fr : Front) (j : Nat) (g : Nat → BitVec 64) (_ : MachineData) : Nat :=
  if j = 0 then 6 * blk
  else if j = 1 then 5 * blk
  else if j = 2 then 7 * blk + desc ((g 24).toNat - (g 21).toNat) 9
  else if j < 11 then 7 * blk + desc ((g 22).toNat - (j - 3)) (8 - (j - 3))
  else if j = 11 then 4 * blk + 4 * (2 ^ 64 - (g 21).toNat)
  else if j = 12 then 4 * blk + 4 * (2 ^ 64 - (g 21).toNat) + 2
  else if j = 13 then 4 * blk + 4 * (2 ^ 64 - (g 21).toNat) + 1
  else if j = 14 then 3 * blk + desc ((g 21).toNat - (g 27).toNat) 9
  else if j < 23 then 3 * blk + desc ((g 29).toNat - (j - 15)) (8 - (j - 15))
  else if j = 23 then blk + 4 * (2 ^ 64 - pathIdx fr (g 19)) + 3
  else if j = 24 then blk + 4 * (2 ^ 64 - pathIdx fr (g 19)) + 2
  else if j = 25 then blk + 4 * (2 ^ 64 - pathIdx fr (g 25)) + 3
  else if j = 26 then blk + 4 * (2 ^ 64 - pathIdx fr (g 19)) + 1
  else if j = 27 then 0
  else if j = 28 then 2 * blk + desc ((g 24).toNat - (g 21).toNat) 9
  else 2 * blk + desc ((g 22).toNat - (j - 29)) (8 - (j - 29))

theorem μ_rt {fr : Front} (g : Nat → BitVec 64) (d : MachineData) : μ fr 1 g d = 5 * blk + 0 := by
  simp [μ]

theorem μ_rd {fr : Front} (g : Nat → BitVec 64) (d : MachineData) :
    μ fr 2 g d = 7 * blk + desc ((g 24).toNat - (g 21).toNat) 9 := by
  simp [μ]

theorem μ_zd {fr : Front} (g : Nat → BitVec 64) (d : MachineData) :
    μ fr 28 g d = 2 * blk + desc ((g 24).toNat - (g 21).toNat) 9 := by
  simp [μ]

theorem μ_z {fr : Front} (g : Nat → BitVec 64) (d : MachineData) :
    μ fr 23 g d = 1 * blk + (4 * (2 ^ 64 - pathIdx fr (g 19)) + 3) := by
  simp [μ]; omega

theorem μ_zl {fr : Front} (g : Nat → BitVec 64) (d : MachineData) :
    μ fr 24 g d = 1 * blk + (4 * (2 ^ 64 - pathIdx fr (g 19)) + 2) := by
  simp [μ]; omega

theorem μ_za {fr : Front} (g : Nat → BitVec 64) (d : MachineData) :
    μ fr 25 g d = 1 * blk + (4 * (2 ^ 64 - pathIdx fr (g 25)) + 3) := by
  simp [μ]; omega

theorem μ_zc {fr : Front} (g : Nat → BitVec 64) (d : MachineData) :
    μ fr 26 g d = 1 * blk + (4 * (2 ^ 64 - pathIdx fr (g 19)) + 1) := by
  simp [μ]; omega

theorem μ_zf {fr : Front} (g : Nat → BitVec 64) (d : MachineData) : μ fr 27 g d = 0 := by
  simp [μ]

theorem μ_ed {fr : Front} (g : Nat → BitVec 64) (d : MachineData) : μ fr 0 g d = 6 * blk + 0 := by
  simp [μ]

theorem μ_cl {fr : Front} (g : Nat → BitVec 64) (d : MachineData) :
    μ fr 11 g d = 4 * blk + (4 * (2 ^ 64 - (g 21).toNat) + 0) := by
  simp [μ]

theorem μ_cc {fr : Front} (g : Nat → BitVec 64) (d : MachineData) :
    μ fr 12 g d = 4 * blk + (4 * (2 ^ 64 - (g 21).toNat) + 2) := by
  simp [μ]; omega

theorem μ_ca {fr : Front} (g : Nat → BitVec 64) (d : MachineData) :
    μ fr 13 g d = 4 * blk + (4 * (2 ^ 64 - (g 21).toNat) + 1) := by
  simp [μ]; omega

theorem μ_nr {fr : Front} (g : Nat → BitVec 64) (d : MachineData) :
    μ fr 14 g d = 3 * blk + desc ((g 21).toNat - (g 27).toNat) 9 := by
  simp [μ]

/-- A descent's measure is within its block. -/
theorem desc_lt {x ph : Nat} (hx : x ≤ 2 ^ 64) (hph : ph ≤ 9) : desc x ph < blk := by
  have : desc x ph ≤ 16 * 2 ^ 64 + 9 := by unfold desc; omega
  exact Nat.lt_of_le_of_lt this (by unfold blk; decide)

/-- A climb's measure is within its block. -/
theorem climb_lt (p : Nat) {q : Nat} (hq : q ≤ 3) : 4 * (2 ^ 64 - p) + q < blk := by
  have : 4 * (2 ^ 64 - p) + q ≤ 4 * 2 ^ 64 + 3 := by omega
  exact Nat.lt_of_le_of_lt this (by unfold blk; decide)

theorem μ_rx {fr : Front} {j : Nat} (hj : j < 8) (g : Nat → BitVec 64) (d : MachineData) :
    μ fr (3 + j) g d = 7 * blk + desc ((g 22).toNat - j) (8 - j) := by
  unfold μ
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem μ_nx {fr : Front} {j : Nat} (hj : j < 8) (g : Nat → BitVec 64) (d : MachineData) :
    μ fr (15 + j) g d = 3 * blk + desc ((g 29).toNat - j) (8 - j) := by
  unfold μ
  repeat rw [ite_eq_right (by omega)]
  rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem μ_zx {fr : Front} {j : Nat} (g : Nat → BitVec 64) (d : MachineData) :
    μ fr (29 + j) g d = 2 * blk + desc ((g 22).toNat - j) (8 - j) := by
  unfold μ
  repeat rw [ite_eq_right (by omega)]
  rw [Nat.add_sub_cancel_left]

theorem node_rx {j : Nat} (hj : j < 8) : node (3 + j) = rx j := by
  unfold node; rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem node_nx {j : Nat} (hj : j < 8) : node (15 + j) = nx j := by
  unfold node; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    Nat.add_sub_cancel_left]

theorem node_zx {j : Nat} (hj : j < 8) : node (29 + j) = zx j := by
  unfold node; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

section
variable [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (fr : Front)

/-- The cuts' facts. -/
def fact (j : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  if j < 3 then [PEd rt σ0 m0 fr, PRt rt σ0 m0 fr, PRd rt σ0 m0 fr].getD j (PEd rt σ0 m0 fr)
  else if j < 11 then PRx rt σ0 m0 fr (j - 3)
  else if j < 15 then
    [PCl rt σ0 m0 fr, PCc rt σ0 m0 fr, PCa rt σ0 m0 fr, PNr rt σ0 m0 fr].getD (j - 11) (PCl rt σ0 m0 fr)
  else if j < 23 then PNx rt σ0 m0 fr (j - 15)
  else if j < 29 then
    [PZ rt σ0 m0 fr, PZl rt σ0 m0 fr, PZa rt σ0 m0 fr, PZc rt σ0 m0 fr, PZf rt σ0 m0 fr,
      PZd rt σ0 m0 fr].getD (j - 23) (PZ rt σ0 m0 fr)
  else if j < 37 then PZx rt σ0 m0 fr (j - 29)
  else fun _ _ => False

theorem fact_rx {j : Nat} (hj : j < 8) : fact rt σ0 m0 fr (3 + j) = PRx rt σ0 m0 fr j := by
  unfold fact; rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem fact_nx {j : Nat} (hj : j < 8) : fact rt σ0 m0 fr (15 + j) = PNx rt σ0 m0 fr j := by
  unfold fact; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    Nat.add_sub_cancel_left]

theorem fact_zx {j : Nat} (hj : j < 8) : fact rt σ0 m0 fr (29 + j) = PZx rt σ0 m0 fr j := by
  unfold fact; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

/-- Past the table, no cut holds. -/
theorem fact_past {j : Nat} (hj : 37 ≤ j) (g : Nat → BitVec 64) (d : MachineData) :
    ¬fact rt σ0 m0 fr j g d := by
  unfold fact; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega)]
  exact id

end

/-- **From cut `j`**, the run returns or reaches a cut of smaller measure. -/
def Next [Host] (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (fr : Front) (m0 : MachineData)
    (j : Nat) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  Eventually (step1 Host.exe) (fun st' => Done rt S σ0 fr m0 st' ∨ ∃ j' g',
    At2 k m0 64 (Out σ0 S m0 fr.blocks) Hn (node j') (fact rt σ0 m0 fr j') g' st' (Rl σ0 fr) ∧
      μ fr j' g' st'.data < μ fr j g st.data) st

end ProverAsm.Bus.X64.LayoutOf.DyingNext

end
